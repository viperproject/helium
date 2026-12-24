//! SMT-LIB terms.

use super::{Sort, Symbol, write_list, write_spaced};
use num::{BigInt, BigRational, One, Signed};
use std::fmt;
use std::rc::Rc;

/// A `term`. Cloning is cheap: subterms are shared.
///
/// A backend translates a subterm once per occurrence, so a term used several
/// times in a large one belongs in a [`Term::Let`], which is translated once.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    Literal(Literal),
    /// `(f args)`; without arguments, the constant or bound variable `f`.
    App(Function, Rc<[Term]>),
    /// `(let ((x t) ...) body)`. The bindings are parallel: no `t` sees an `x`.
    Let(Rc<[(Symbol, Term)]>, Rc<Term>),
    Quantifier(Rc<Quantifier>),
}

/// A constant of a theory. Unlike SMT-LIB's numerals these can be negative
/// (printed as `(- 1)`), and a real is any rational (`(/ 1.0 3.0)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Literal {
    Bool(bool),
    Int(BigInt),
    Real(BigRational),
}

/// The head of an application.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Function {
    /// A function of the theories `Core` and `Reals_Ints`.
    Theory(Op),
    /// A declared function, constructor or selector, or a bound variable,
    /// which hides a function of its name.
    Symbol(Symbol),
    /// `(_ is c)`: whether a datatype value was built by constructor `c`.
    Tester(Symbol),
}

/// The theory functions. The arithmetic ones that `Int` and `Real` share are
/// overloaded as in SMT-LIB; both operands have the same sort ([`Op::ToReal`]
/// converts).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Not,
    And,
    Or,
    Xor,
    Implies,
    Eq,
    Distinct,
    Ite,
    Neg,
    Add,
    Sub,
    Mul,
    /// `div` on `Int`: rounds so that the remainder is not negative.
    Div,
    /// `mod` on `Int`: never negative.
    Mod,
    /// `/` on `Real`.
    RealDiv,
    Le,
    Lt,
    Ge,
    Gt,
    ToReal,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Binder {
    Forall,
    Exists,
}

/// `(x sort)`: a variable bound by a quantifier.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SortedVar {
    pub name: Symbol,
    pub sort: Sort,
}

/// `(forall (vars) (! body :pattern (t ...) ... :weight w :qid q))`.
///
/// SMT-LIB attaches the attributes to the body. They are part of the
/// quantifier here, as no other term can carry them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Quantifier {
    pub(super) binder: Binder,
    pub(super) vars: Vec<SortedVar>,
    pub(super) body: Term,
    pub(super) patterns: Vec<Vec<Term>>,
    pub(super) weight: u32,
    pub(super) qid: Option<Symbol>,
}

impl Quantifier {
    /// Panics if `vars` is empty, which SMT-LIB does not allow.
    pub fn new<S: Into<Symbol>>(
        binder: Binder,
        vars: impl IntoIterator<Item = (S, Sort)>,
        body: Term,
    ) -> Self {
        let vars: Vec<_> = vars
            .into_iter()
            .map(|(name, sort)| SortedVar {
                name: name.into(),
                sort,
            })
            .collect();
        assert!(!vars.is_empty(), "a quantifier binds at least one variable");
        Self {
            binder,
            vars,
            body,
            patterns: vec![],
            weight: 0,
            qid: None,
        }
    }

    /// Add a `:pattern`, one multi-pattern: all of `terms` have to match.
    /// Several patterns are alternatives.
    pub fn pattern(mut self, terms: impl Into<Vec<Term>>) -> Self {
        let terms = terms.into();
        assert!(!terms.is_empty(), "a pattern has at least one term");
        self.patterns.push(terms);
        self
    }

    /// Set the `:weight`, 0 unless set: how much an instance costs. A Z3
    /// attribute, which other solvers are free to ignore.
    pub fn weight(mut self, weight: u32) -> Self {
        self.weight = weight;
        self
    }

    /// The patterns, each one multi-pattern.
    pub fn patterns(&self) -> &[Vec<Term>] {
        &self.patterns
    }

    /// Set the `:qid`, the quantifier's name in a solver's profile.
    pub fn qid(mut self, qid: impl Into<Symbol>) -> Self {
        self.qid = Some(qid.into());
        self
    }
}

impl From<Quantifier> for Term {
    fn from(quantifier: Quantifier) -> Self {
        Term::Quantifier(Rc::new(quantifier))
    }
}

impl Op {
    pub fn name(self) -> &'static str {
        match self {
            Op::Not => "not",
            Op::And => "and",
            Op::Or => "or",
            Op::Xor => "xor",
            Op::Implies => "=>",
            Op::Eq => "=",
            Op::Distinct => "distinct",
            Op::Ite => "ite",
            Op::Neg | Op::Sub => "-",
            Op::Add => "+",
            Op::Mul => "*",
            Op::Div => "div",
            Op::Mod => "mod",
            Op::RealDiv => "/",
            Op::Le => "<=",
            Op::Lt => "<",
            Op::Ge => ">=",
            Op::Gt => ">",
            Op::ToReal => "to_real",
        }
    }

    fn takes(self, args: usize) -> bool {
        match self {
            Op::Not | Op::Neg | Op::ToReal => args == 1,
            Op::And | Op::Or | Op::Distinct | Op::Add | Op::Mul => args >= 2,
            Op::Ite => args == 3,
            Op::Xor
            | Op::Implies
            | Op::Eq
            | Op::Sub
            | Op::Div
            | Op::Mod
            | Op::RealDiv
            | Op::Le
            | Op::Lt
            | Op::Ge
            | Op::Gt => args == 2,
        }
    }
}

impl Term {
    pub fn bool(value: bool) -> Self {
        Term::Literal(Literal::Bool(value))
    }

    pub fn int(value: impl Into<BigInt>) -> Self {
        Term::Literal(Literal::Int(value.into()))
    }

    pub fn real(value: BigRational) -> Self {
        Term::Literal(Literal::Real(value))
    }

    /// A declared constant or a bound variable.
    pub fn symbol(name: impl Into<Symbol>) -> Self {
        Term::app(name, [])
    }

    /// A declared function, constructor or selector applied to `args`.
    pub fn app(f: impl Into<Symbol>, args: impl Into<Rc<[Term]>>) -> Self {
        Term::App(Function::Symbol(f.into()), args.into())
    }

    /// `((_ is constructor) arg)`.
    pub fn is(constructor: impl Into<Symbol>, arg: Term) -> Self {
        Term::App(Function::Tester(constructor.into()), [arg].into())
    }

    /// Panics if `op` does not take that many arguments.
    pub fn op(op: Op, args: impl Into<Rc<[Term]>>) -> Self {
        let args = args.into();
        assert!(
            op.takes(args.len()),
            "{op:?} does not take {} arguments",
            args.len()
        );
        Term::App(Function::Theory(op), args)
    }

    /// The conjunction of any number of terms: `true` for none.
    pub fn and(terms: impl Into<Vec<Term>>) -> Self {
        Self::nary(Op::And, true, terms.into())
    }

    /// The disjunction of any number of terms: `false` for none.
    pub fn or(terms: impl Into<Vec<Term>>) -> Self {
        Self::nary(Op::Or, false, terms.into())
    }

    fn nary(op: Op, unit: bool, mut terms: Vec<Term>) -> Self {
        match terms.len() {
            0 => Term::bool(unit),
            1 => terms.remove(0),
            _ => Term::op(op, terms),
        }
    }

    pub fn let_in<S: Into<Symbol>>(
        bindings: impl IntoIterator<Item = (S, Term)>,
        body: Term,
    ) -> Self {
        let bindings = bindings.into_iter().map(|(x, t)| (x.into(), t)).collect();
        Term::Let(bindings, Rc::new(body))
    }

    /// Visit the declared function of every application with arguments in the term, also in
    /// the bodies and patterns of its quantifiers. Operations of the theories and testers are
    /// not visited.
    pub fn for_each_applied(&self, visit: &mut impl FnMut(&Symbol)) {
        match self {
            Term::Literal(_) => {}
            Term::App(head, args) => {
                if let Function::Symbol(f) = head
                    && !args.is_empty()
                {
                    visit(f);
                }
                args.iter().for_each(|arg| arg.for_each_applied(visit));
            }
            Term::Let(bindings, body) => {
                bindings.iter().for_each(|(_, t)| t.for_each_applied(visit));
                body.for_each_applied(visit);
            }
            Term::Quantifier(quantifier) => {
                quantifier.body.for_each_applied(visit);
                for term in quantifier.patterns.iter().flatten() {
                    term.for_each_applied(visit);
                }
            }
        }
    }

    /// Visit every quantifier in the term that is in no other one.
    pub fn for_each_outer_quantifier(&self, visit: &mut impl FnMut(&Quantifier)) {
        match self {
            Term::Literal(_) => {}
            Term::App(_, args) => args.iter().for_each(|a| a.for_each_outer_quantifier(visit)),
            Term::Let(bindings, body) => {
                for (_, term) in bindings.iter() {
                    term.for_each_outer_quantifier(visit);
                }
                body.for_each_outer_quantifier(visit);
            }
            Term::Quantifier(quantifier) => visit(quantifier),
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Term::Literal(literal) => literal.fmt(f),
            Term::App(head, args) if args.is_empty() => head.fmt(f),
            Term::App(head, args) => {
                write!(f, "({head}")?;
                write_spaced(f, args.iter())?;
                f.write_str(")")
            }
            Term::Let(bindings, body) => {
                f.write_str("(let ")?;
                write_list(f, bindings.iter().map(|(x, t)| format!("({x} {t})")))?;
                write!(f, " {body})")
            }
            Term::Quantifier(quantifier) => quantifier.fmt(f),
        }
    }
}

impl fmt::Display for Literal {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Literal::Bool(value) => value.fmt(f),
            Literal::Int(value) if value.is_negative() => write!(f, "(- {})", value.abs()),
            Literal::Int(value) => value.fmt(f),
            Literal::Real(value) if value.is_negative() => {
                write!(f, "(- {})", Literal::Real(value.abs()))
            }
            Literal::Real(value) if value.denom().is_one() => write!(f, "{}.0", value.numer()),
            Literal::Real(value) => write!(f, "(/ {}.0 {}.0)", value.numer(), value.denom()),
        }
    }
}

impl fmt::Display for Function {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Function::Theory(op) => f.write_str(op.name()),
            Function::Symbol(name) => name.fmt(f),
            Function::Tester(constructor) => write!(f, "(_ is {constructor})"),
        }
    }
}

impl fmt::Display for SortedVar {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "({} {})", self.name, self.sort)
    }
}

impl fmt::Display for Quantifier {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self.binder {
            Binder::Forall => "(forall ",
            Binder::Exists => "(exists ",
        })?;
        write_list(f, &self.vars)?;
        write!(f, " (! {}", self.body)?;
        for pattern in &self.patterns {
            f.write_str(" :pattern ")?;
            write_list(f, pattern)?;
        }
        write!(f, " :weight {}", self.weight)?;
        if let Some(qid) = &self.qid {
            write!(f, " :qid {qid}")?;
        }
        f.write_str("))")
    }
}
