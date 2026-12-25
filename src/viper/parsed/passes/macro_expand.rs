use crate::dhash::HashMap;
use crate::position::Position;
use std::fmt;

use lasso::Spur;

use crate::viper::{
    Annotations, AssignLhs, AssignRhs, Block, Declaration, Define, Exp, ExpKind, ExpOrBlock, Ident,
    IdnDecl, Program, Statement, StatementKind, StmtBlock, interner::Interner,
    units::unit_name_interned, visit::AstVisitorMut,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MacroResolutionError {
    CyclicMacroExpansion(String),
    ArityMismatch {
        name: String,
        expected: usize,
        found: usize,
    },
    WithoutArguments(String),
    StatementsInExpression(String),
    ArgumentDoesNotFit {
        parameter: String,
        name: String,
    },
}

impl fmt::Display for MacroResolutionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MacroResolutionError::CyclicMacroExpansion(name) => {
                write!(f, "cyclic macro expansion detected for `{name}`")
            }
            MacroResolutionError::ArityMismatch {
                name,
                expected,
                found,
            } => {
                write!(
                    f,
                    "macro `{name}` expected {expected} argument(s), found {found}"
                )
            }
            MacroResolutionError::WithoutArguments(name) => {
                write!(f, "macro `{name}` is used without its arguments")
            }
            MacroResolutionError::StatementsInExpression(name) => {
                write!(f, "`{name}` stands for statements, not for an expression")
            }
            MacroResolutionError::ArgumentDoesNotFit { parameter, name } => {
                write!(
                    f,
                    "the argument for `{parameter}` does not fit where macro `{name}` uses it"
                )
            }
        }
    }
}

impl std::error::Error for MacroResolutionError {}

/// Replaces every use of a macro by the macro's body and drops the definitions.
/// This comes before the names are resolved, so an argument can be the name of
/// anything. The first error of each declaration comes with its name.
pub fn inline_macros(
    program: &mut Program,
    interner: &Interner,
) -> Result<(), Vec<(String, MacroResolutionError)>> {
    let mut macros = HashMap::default();
    program.0.retain(|decl| {
        let Declaration::Define(define) = decl else {
            return true;
        };
        macros.insert(define.name.0.id(), define.clone());
        false
    });

    let mut expander = MacroExpander {
        interner,
        macros: &macros,
        stack: Vec::new(),
        error: None,
    };
    let mut errors = Vec::new();
    for decl in &mut program.0 {
        expander.visit(decl);
        if let Some(error) = expander.error.take() {
            errors.push((unit_name_interned(decl, interner), error));
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

/// Walks a declaration, and the body of each macro it uses. What it puts in, an
/// argument or a body, is expanded already and is not walked again.
struct MacroExpander<'m> {
    interner: &'m Interner,
    macros: &'m HashMap<Spur, Define>,
    /// The macros whose bodies are walked. The parameters in scope are those of the
    /// last.
    stack: Vec<Use>,
    /// The first error in the declaration. Nothing is expanded after it.
    error: Option<MacroResolutionError>,
}

/// A use of a macro.
struct Use {
    name: Spur,
    /// By parameter. Wherever the name of a parameter stands it is the parameter,
    /// never something else of that name.
    arguments: HashMap<Spur, ExpOrBlock>,
    /// The arguments that are macros, `None` for every other argument. What the body
    /// expands to depends only on the macro and on these. So a use inside one with the
    /// same two would never end, and any other expansion does.
    macro_arguments: Vec<Option<Spur>>,
    /// Where it is used. Everything in the body is reported there, except for the
    /// arguments, which keep their own positions.
    pos: Position,
}

impl MacroExpander<'_> {
    fn error(&mut self, error: MacroResolutionError) {
        self.error.get_or_insert(error);
    }

    fn text(&self, name: Spur) -> String {
        self.interner.resolve(&name).to_string()
    }

    /// The argument for `name`, if it is a parameter of the macro at hand.
    fn argument(&self, name: Spur) -> Option<ExpOrBlock> {
        self.stack.last()?.arguments.get(&name).cloned()
    }

    /// Puts the argument for the parameter `name` in a place for a name that is no
    /// expression: only another name can stand there.
    fn put_name(&mut self, name: &mut Ident) {
        let Some(argument) = self.argument(name.id()) else {
            return self.visit(&mut name.pos);
        };
        if let ExpOrBlock::Exp(by) = argument
            && by.annotations.is_empty()
            && let ExpKind::Ident(by) = *by.kind
        {
            *name = by;
            return;
        }
        let used = self.stack.last().expect("it has the parameter");
        self.error(MacroResolutionError::ArgumentDoesNotFit {
            parameter: self.text(name.id()),
            name: self.text(used.name),
        });
    }

    /// Expands `exp`, or returns the statements that it stands for. The bare name
    /// of a macro with parentheses stays: it can be the argument of a macro that
    /// calls it.
    fn expand(&mut self, exp: &mut Exp) -> Option<StmtBlock> {
        if self.error.is_some() {
            return None;
        }
        self.visit(&mut exp.annotations);
        self.visit(&mut exp.pos);
        let (name, args) = match &mut *exp.kind {
            ExpKind::Ident(ident) => {
                let name = ident.id();
                if let Some(argument) = self.argument(name) {
                    return replace(exp, argument);
                }
                self.visit(&mut ident.pos);
                (name, None)
            }
            ExpKind::Call(call) => {
                self.visit(&mut call.name);
                (call.name.id(), Some(&mut call.args))
            }
            kind => {
                // The variables of a quantifier hide parameters, as in Viper. That
                // of `let` does not.
                let mut hidden = Vec::new();
                if let ExpKind::Quantifier(_, variables, ..) | ExpKind::ForPerm(variables, ..) =
                    kind
                    && let Some(used) = self.stack.last_mut()
                {
                    let names = variables.iter().map(|v| v.idn.0.id());
                    hidden.extend(names.filter_map(|name| used.arguments.remove_entry(&name)));
                }
                self.visit_inner(kind);
                if let Some(used) = self.stack.last_mut() {
                    used.arguments.extend(hidden);
                }
                return None;
            }
        };
        let Some(define) = self.macros.get(&name) else {
            for arg in args.into_iter().flatten() {
                self.visit(arg);
            }
            return None;
        };
        if args.is_none() && define.args.is_some() {
            return None;
        }
        let args = args.map(std::mem::take).unwrap_or_default();
        let parameters = define.args.as_deref().unwrap_or_default();
        if parameters.len() != args.len() {
            self.error(MacroResolutionError::ArityMismatch {
                name: self.text(name),
                expected: parameters.len(),
                found: args.len(),
            });
            return None;
        }

        let args: Vec<_> = args.into_iter().map(|arg| self.value(arg)).collect();
        let is_macro = |name: &Spur| self.macros.contains_key(name);
        let macro_arguments = args.iter().map(|arg| match arg {
            ExpOrBlock::Exp(arg) => named(arg).filter(is_macro),
            ExpOrBlock::Block(_) => None,
        });
        let used = Use {
            name,
            macro_arguments: macro_arguments.collect(),
            pos: exp.pos,
            arguments: parameters.iter().map(|p| p.0.id()).zip(args).collect(),
        };
        let inside =
            |outer: &Use| outer.name == name && outer.macro_arguments == used.macro_arguments;
        if self.stack.iter().any(inside) {
            self.error(MacroResolutionError::CyclicMacroExpansion(self.text(name)));
            return None;
        }
        self.stack.push(used);
        let body = match define.body.clone() {
            ExpOrBlock::Exp(body) => self.value(body),
            ExpOrBlock::Block(mut body) => {
                self.visit(&mut body);
                ExpOrBlock::Block(body)
            }
        };
        self.stack.pop();
        replace(exp, body)
    }

    /// What `exp` stands for, expanded.
    fn value(&mut self, mut exp: Exp) -> ExpOrBlock {
        match self.expand(&mut exp) {
            Some(block) => ExpOrBlock::Block(block),
            None => ExpOrBlock::Exp(exp),
        }
    }

    /// Expands the statements of `block`. The statements of a macro become
    /// statements of the block that uses it, so what they declare is in scope
    /// after it.
    fn statements(&mut self, block: &mut StmtBlock) {
        for mut stmt in std::mem::take(&mut block.body) {
            if let StatementKind::Assign(targets, AssignRhs::Exp(exp)) = &mut stmt.kind
                && targets.is_empty()
            {
                // The parser puts the annotations before an expression that is a
                // whole statement on the statement.
                self.visit(&mut stmt.pos);
                let annotations = std::mem::take(&mut stmt.annotations.0);
                exp.annotations.0.splice(0..0, annotations);
                if let Some(body) = self.expand(exp) {
                    block.body.extend(body.body);
                    continue;
                }
                self.check_use(exp);
                stmt.annotations = std::mem::take(&mut exp.annotations);
            } else {
                self.visit(&mut stmt);
            }
            block.body.push(stmt);
        }
    }

    /// An error if `exp`, which is expanded, is the bare name of a macro.
    fn check_use(&mut self, exp: &Exp) {
        if let Some(name) = named(exp)
            && self.macros.contains_key(&name)
        {
            self.error(MacroResolutionError::WithoutArguments(self.text(name)));
        }
    }
}

/// Put `by` where `exp` is. The annotations written on `exp` are on what takes its
/// place, before its own. Statements cannot stand there and are returned.
fn replace(exp: &mut Exp, by: ExpOrBlock) -> Option<StmtBlock> {
    match by {
        ExpOrBlock::Exp(by) => {
            exp.kind = by.kind;
            exp.pos = by.pos;
            let annotations = std::mem::replace(&mut exp.annotations, by.annotations);
            exp.annotate(annotations);
            None
        }
        ExpOrBlock::Block(mut block) => {
            if block.body.is_empty() && !exp.annotations.is_empty() {
                // Something for them to be on.
                let nothing = Block {
                    pos: exp.pos,
                    body: Vec::new(),
                };
                block.body.push(Statement {
                    annotations: Annotations::default(),
                    pos: exp.pos,
                    kind: StatementKind::Block(nothing),
                });
            }
            for stmt in &mut block.body {
                let annotations = exp.annotations.0.iter().cloned();
                stmt.annotations.0.splice(0..0, annotations);
            }
            Some(block)
        }
    }
}

/// The name that `exp` is.
fn named(exp: &Exp) -> Option<Spur> {
    match &*exp.kind {
        ExpKind::Ident(name) => Some(name.id()),
        _ => None,
    }
}

impl AstVisitorMut for MacroExpander<'_> {
    /// The body of a macro stands where the macro is used.
    fn visit_position(&mut self, pos: &mut Position) {
        if let Some(used) = self.stack.last() {
            *pos = used.pos;
        }
    }

    fn visit_stmt_block(&mut self, block: &mut StmtBlock) {
        self.visit(&mut block.pos);
        self.statements(block);
    }

    fn visit_exp(&mut self, exp: &mut Exp) {
        let name = match &*exp.kind {
            ExpKind::Call(call) => Some(call.name.id()),
            _ => named(exp),
        };
        if self.expand(exp).is_some() {
            let name = name.expect("only a name stands for statements");
            self.error(MacroResolutionError::StatementsInExpression(
                self.text(name),
            ));
        }
        self.check_use(exp);
    }

    fn visit_assign_lhs(&mut self, lhs: &mut AssignLhs) {
        let AssignLhs::Ident(name) = lhs else {
            return self.visit_inner(lhs);
        };
        if let Some(ExpOrBlock::Exp(argument)) = self.argument(name.id())
            && let ExpKind::Field(receiver, field) = *argument.kind
            && argument.annotations.is_empty()
        {
            *lhs = AssignLhs::Field(receiver, field);
        } else {
            self.put_name(name);
        }
    }

    fn visit_ident(&mut self, name: &mut Ident) {
        self.put_name(name);
    }

    /// The name of a parameter is no parameter in a declaration.
    fn visit_idn_decl(&mut self, decl: &mut IdnDecl) {
        self.visit(&mut decl.0.pos);
    }

    /// The name of a label is the exception: a parameter can give it. Both are
    /// Viper's rules.
    fn visit_statement_kind(&mut self, stmt: &mut StatementKind) {
        if let StatementKind::Label(name, invariants) = stmt {
            self.put_name(&mut name.0);
            self.visit(invariants);
        } else {
            self.visit_inner(stmt);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::viper::visit::AstVisitor;
    use crate::viper::{Declaration, GlobalsCollector, IdentCollector, disambiguate, viper_parser};

    /// An annotation before a macro's parameter, or before a use of the macro,
    /// is on what takes its place, ahead of that one's own.
    #[test]
    fn expansion_keeps_annotations() {
        let mut program = viper_parser::vpr_program(
            r#"
define positive(a) (@inner("i") a > 0)
method m(y: Int) { assert @outer("o") positive(@arg("x") y) }
"#,
        )
        .unwrap();
        let mut idents = IdentCollector::default();
        idents.visit(&mut program);
        let interner = idents.finalize();
        let mut globals = GlobalsCollector::new(&interner);
        globals.visit(&program);
        let globals = globals.finalize().unwrap();
        inline_macros(&mut program, &interner).unwrap();
        disambiguate(&mut program, &interner, &globals).unwrap();

        let body = program.0.iter().find_map(|d| match d {
            Declaration::Method(m) => m.body.as_ref(),
            _ => None,
        });
        let StatementKind::Assert(condition) = &body.unwrap().body[0].kind else {
            panic!("expected an assertion");
        };
        let keys =
            |e: &Exp| -> Vec<String> { e.annotations.0.iter().map(|a| a.key.clone()).collect() };
        assert_eq!(keys(condition), ["outer"]);
        let ExpKind::BinOp(_, y, _) = &*condition.kind else {
            panic!("expected a comparison");
        };
        assert_eq!(keys(y), ["inner", "arg"]);
    }
}
