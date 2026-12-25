use std::collections::BTreeSet;

use peg::error::ParseError;
use peg::str::LineCol;

use crate::message::Message;
use crate::position::Position;
use crate::viper::parsed::ast::*;

peg::parser! {
    pub grammar viper_parser() for str {
        rule _ = quiet! { ___ __ ** ___ ___ }

        rule white_space() = quiet! { " " / "\t" / "\n" / "\r\n" } / expected!("whitespace")
        rule ___ = white_space()*

        rule __ = "//" (! "\n" [_])* / "/*" (! "*/" [_])* "*/"

        rule start_char() -> &'input str
            = $(['A'..='Z' | 'a'..='z'| '$' | '_' ])

        rule char() -> &'input str
            = $(['A'..='Z' | 'a'..='z'| '$' | '_' | '\'' | '0'..='9' ])

        /// A whole word (an identifier-shaped token) that is one of
        /// `RESERVED`. Matching the whole word, rather than a keyword prefix,
        /// keeps `inhaled` or `elseif` from being cut short at `in` / `else`.
        rule reserved()
            = w:$(start_char() char()*) {? if RESERVED.contains(&w) { Ok(()) } else { Err("reserved word") } }

        /// A node of the tree, with the position of its text. `r` ends with the last token of
        /// the node: what is optional at the end takes the space before it, as in `opt`.
        rule node<T, F: FnOnce(Position) -> T>(r: rule<F>) -> T
            = start:position!() make:r() end:position!() { make(Position::of(start..end)) }

        /// A node with annotations before it. They are not part of its text.
        rule annotated<T, F: FnOnce(Annotations, Position) -> T>(r: rule<F>) -> T
            = annotations:annotations() start:position!() make:r() end:position!()
                { make(annotations, Position::of(start..end)) }

        /// Something that can be missing, with the space before it.
        rule opt<T>(r: rule<T>) -> Option<T> = (_ t:r() { t })?

        rule word() -> String = n:$(!reserved() start_char() char()*) { n.to_string() }

        rule ident() -> Ident
            = quiet! { node(<name:word() { move |pos| Ident { pos, name: Name::Raw(name) } }>) }
            / expected!("identifier")

        rule idndecl() -> IdnDecl = n:ident() { IdnDecl(n) }

        /// A keyword. Every keyword in the grammar goes through `kw`, so that a
        /// keyword is never matched as the prefix of a longer identifier
        /// (`Integer`, `whileCount`, `letter`, `newer`, ...).
        rule kw<R>(r: rule<R>) -> () = r() !char()

        rule integer() -> num::BigInt = s:$("-"? ['0'..='9']+) {? s.parse().or(Err("invalid integer")) }

        rule comma() = _ "," _

        /// `@key("value", ..)`, Viper's syntax: the key directly follows the `@`
        /// and may contain `.`; the values are strings without escapes, non-empty
        /// after the whitespace Viper skips after the opening quote.
        rule annotation() -> Annotation
            = node(<"@" key:$(annotation_ident()) _ "(" _ values:(annotation_value() ** comma()) _ ")"
                { move |pos| Annotation { pos, key: key.to_string(), values } }>)

        /// An annotation name is not an identifier, so it may be, or contain,
        /// reserved words (`@old("..")`).
        rule annotation_ident()
            = quiet! { ['A'..='Z' | 'a'..='z' | '$' | '_'] ['0'..='9' | 'A'..='Z' | 'a'..='z' | '$' | '_' | '.']* }
            / expected!("the name of an annotation")

        rule annotation_value() -> String = "\"" _ s:$((!"\"" [_])+) "\"" { s.to_string() }

        /// The annotations before a member or a statement, possibly none.
        rule annotations() -> Annotations = anns:(a:annotation() _ { a })* { Annotations(anns) }

        /// The annotations before an expression atom.
        rule atom_annotations() -> Annotations = anns:(a:annotation() _ { a })+ { Annotations(anns) }

        /// Types

        pub(super) rule type_() -> Type = node(<kind:type_kind() { move |pos| Type { pos, kind } }>)

        rule type_kind() -> TypeKind
            =
              kw(<"Int">) { TypeKind::Int }
            / kw(<"Bool">) { TypeKind::Bool }
            / kw(<"Perm">) { TypeKind::Real }
            / kw(<"Ref">) { TypeKind::Ref }
            / kw(<"Rational">)   { TypeKind::Real }
            / kw(<"Seq">) _ "[" _ ty:type_() _ "]" { TypeKind::Seq(Box::new(ty)) }
            / kw(<"Set">) _ "[" _ ty:type_() _ "]" { TypeKind::Set(Box::new(ty)) }
            / map_type()
            / kw(<"Multiset">) _ "[" _ ty:type_() _ "]" { TypeKind::Multiset(Box::new(ty)) }
            / type_constr()

        /// `Map[K, V]`.
        rule map_type() -> TypeKind
            = kw(<"Map">) _ "[" _ k:type_() _ "," _ v:type_() _ "]" { TypeKind::Map(Box::new(k), Box::new(v)) }

        /// A user type name, or a collection type with the wrong number of
        /// type arguments (`Seq`, `Set[Int, Int]`), which the typechecker
        /// rejects by name.
        rule type_name() -> Ident
            = ident()
            / keyword_as_name(<kw(<"Seq">) / kw(<"Set">) / kw(<"Map">) / kw(<"Multiset">)>)

        rule keyword_as_name<R>(r: rule<R>) -> Ident
            = node(<n:$(r()) { move |pos| Ident { pos, name: Name::Raw(n.to_string()) } }>)

        rule type_constr() -> TypeKind = nm:type_name() tys:opt(<"[" _ tys:(type_() ** comma()) _ "]" { tys }>)
            { TypeKind::Domain(nm, tys.unwrap_or_default()) }

        rule formal_arg() -> IdnDeclTyped
            = node(<idn:idndecl() _ ":" _ ty:type_() { move |pos| IdnDeclTyped { pos, idn, ty } }>)

        rule decl_named_formal_arg() -> ArgOrType = a:formal_arg()  { ArgOrType::Arg(a) }

        rule decl_formal_arg() -> ArgOrType = decl_named_formal_arg() / t:type_() { ArgOrType::Type(t) }
        /// Accessors
        rule res_access() -> ResAccess
            = e:acc_exp() { ResAccess::Exp(e) }
            / e:location() { ResAccess::Loc(e) }

        /// A field or predicate access. As in Viper, an annotation is on an
        /// atom inside it (`@a("x") r.f` annotates `r`), never on the access.
        rule location() -> Exp = loc:suffix_exp() {?
            if loc.annotations.is_empty() {
                Ok(Exp { ty: InferenceType::Impure, ..loc })
            } else {
                Err("a field or predicate access with no annotation on it")
            }
        }

        rule acc_exp() -> AccExp
            = node(<kw(<"acc">) _ "(" _ loc:location() _ perm:("," _ e:exp() { e })? _ ")" {
                move |pos| AccExp { pos, loc, perm: perm.unwrap_or_else(|| Exp::write(pos)) }
            }>)

        /// A `fold`/`unfold` target: either `acc(P(args), perm)` or a bare
        /// predicate instance `P(args)` (full permission).
        rule fold_target() -> AccExp
            = e:acc_exp() { e }
            / loc:location() { AccExp { pos: loc.pos, perm: Exp::write(loc.pos), loc } }

        rule trigger() -> Trigger
            = node(<"{" _ exp:(exp() ** comma()) _ "}" { move |pos| Trigger { pos, exp } }>)


        /// Expressions

        /// A sequence literal: `Seq[T]()`, `Seq()`, `Seq(e1, ..., en)`, or
        /// `Seq[T](e1, ..., en)`. `kw` keeps `Sequence(..)` a function call.
        rule seq_exp() -> ExpKind
            = kw(<"Seq">) _ ty:("[" _ ty:type_() _ "]" { ty })? _ "(" _ es:(exp() ** comma()) _ ")"
                { ExpKind::SeqLit(ty, es) }

        /// A set literal, written like a sequence literal. `kw` keeps
        /// `Settings(..)` a function call.
        rule set_exp() -> ExpKind
            = kw(<"Set">) _ ty:("[" _ ty:type_() _ "]" { ty })? _ "(" _ es:(exp() ** comma()) _ ")"
                { ExpKind::SetLit(ty, es) }

        /// A map literal: `Map[K, V]()`, `Map()`, `Map(k1 := v1, ...)` or
        /// `Map[K, V](k1 := v1, ...)`. `kw` keeps `Mapping(..)` a function call.
        rule map_exp() -> ExpKind
            = ty:map_with_types() _ "(" _ es:(map_entry() ** comma()) _ ")" { ExpKind::MapLit(ty, es) }

        /// `Map` or `Map[K, V]`.
        rule map_with_types() -> Option<Type>
            = node(<kind:map_type() { move |pos| Some(Type { pos, kind }) }>)
            / kw(<"Map">) { None }

        rule map_entry() -> MapEntry
            = node(<key:exp() _ ":=" _ value:exp() { move |pos| MapEntry { pos, key, value } }>)

        /// `domain(m)` and `range(m)`, the keys and values of a map.
        rule map_set_exp() -> ExpKind
            = kw(<"domain">) _ "(" _ m:exp() _ ")" { ExpKind::MapDomain(m) }
            / kw(<"range">) _ "(" _ m:exp() _ ")" { ExpKind::MapRange(m) }

        /// A multiset literal, written like a sequence literal. `kw` keeps
        /// `Multisets(..)` a function call.
        rule multiset_exp() -> ExpKind
            = kw(<"Multiset">) _ ty:("[" _ ty:type_() _ "]" { ty })? _ "(" _ es:(exp() ** comma()) _ ")"
                { ExpKind::MultisetLit(ty, es) }

        /// `|s|` — the length of a sequence, the cardinality of a set, map or
        /// multiset.
        rule cardinality_exp() -> ExpKind = "|" _ e:exp() _ "|" { ExpKind::UnOp(UnOp::Cardinality, e) }

        /// `[a..b)` — the sequence of the integers from `a` (inclusive) to `b`
        /// (exclusive).
        rule range_exp() -> ExpKind = "[" _ a:exp() _ ".." _ b:exp() _ ")" { ExpKind::BinOp(BinOp::Range, a, b) }

        rule forperm_exp() -> ExpKind = kw(<"forperm">) _ args:(formal_arg() ++ comma()) _ "[" _ res:res_access() _ "]" _ "::" _ exp:exp()
            { ExpKind::ForPerm(args, res, exp) }

        rule let_in_exp() -> ExpKind = kw(<"let">) _ id:idndecl() _ "==" _ "(" _ e:exp() _ ")" _ kw(<"in">) _ body:exp()
            { ExpKind::LetIn(id, e, body) }

        rule func_app() -> ExpKind = id:ident() (" ")* "(" _ es:(exp() ** comma()) _ ")" { ExpKind::Call(Call { kind: None, name: id, args: es }) }

        rule atom() -> ExpKind
            = kw(<"true">) { ExpKind::Const(ConstKind::Bool(true)) }
            / kw(<"false">) { ExpKind::Const(ConstKind::Bool(false)) }
            / i:integer() { ExpKind::Const(ConstKind::Int(i)) }
            / kw(<"null">) { ExpKind::Const(ConstKind::Null) }
            / kw(<"result">) { ExpKind::Result }
            / kw(<"old">) _ i:("[" _ i:old_label() _ "]" {i})? _ "(" _ e:exp() _ ")" { ExpKind::Old(i, e) }
            / kw(<"lhs">) _ "(" _ exp() _ ")" { ExpKind::Unsupported("`lhs`") }
            / kw(<"none">) { ExpKind::Const(ConstKind::Real(num::BigInt::from(0).into())) }
            / kw(<"write">) { ExpKind::Const(ConstKind::Real(num::BigInt::from(1).into())) }
            / kw(<"epsilon">) { ExpKind::Const(ConstKind::Epsilon) }
            / kw(<"wildcard">) { ExpKind::Const(ConstKind::Wildcard) }
            / kw(<"perm">) _ "(" _ l:exp() _ ")" { ExpKind::UnOp(UnOp::Perm, l) }
            / "[" _ e:exp() _ "," _ f:exp() _ "]" { ExpKind::BinOp(BinOp::InhaleExhale, e, f)}

            / kw(<"unfolding">) _ acc:fold_target() _ kw(<"in">) _ e:exp() { ExpKind::Unfolding(acc, e) }
            / kw(<"folding">) _ fold_target() _ kw(<"in">) _ exp() { ExpKind::Unsupported("`folding`") }
            / kw(<"applying">) _ "(" _ exp() _ ")" _ kw(<"in">) _ exp() { ExpKind::Unsupported("`applying`") }
            / kw(<"asserting">) _ "(" _ exp() _ ")" _ kw(<"in">) _ exp() { ExpKind::Unsupported("`asserting`") }
            / kw(<"packaging">) _ "(" _ exp() _ ")" _ kw(<"in">) _ exp() { ExpKind::Unsupported("`packaging`") }
            / kw(<"forall">) _ args:(formal_arg() ++ comma()) _ "::" _ triggers:(trigger()**_) _ e:exp() { ExpKind::Quantifier(QuantifierKind::Forall, args, triggers, e) }
            / kw(<"exists">) _ args:(formal_arg() ++ comma()) _ "::" _ triggers:(trigger()**_) _ e:exp() { ExpKind::Quantifier(QuantifierKind::Exists, args, triggers, e) }

            / seq_exp()
            / set_exp()
            / map_exp()
            / map_set_exp()
            / multiset_exp()
            / cardinality_exp()
            / range_exp()
            / let_in_exp()
            / forperm_exp()
            / a:acc_exp() { ExpKind::Acc(a) }
            / kw(<"new">) _ "(" _ "*" _ ")" { ExpKind::New(StarOrNames::Star) }
            / kw(<"new">) _ "(" _ args:(ident() ** comma()) _ ")" { ExpKind::New(StarOrNames::Names(args)) }
            / func_app()
            / i:ident() { ExpKind::Ident(i) }



        /// The state an `old[..]` reads: a label, or `lhs` inside a magic wand.
        rule old_label() -> Ident
            = ident()
            / keyword_as_name(<kw(<"lhs">)>)

        rule full_exp() -> Exp = precedence! {
            start:position!() e:@ end:position!() { Built::at(e, Position::of(start..end)) }
            --
            x:@ z:(_ "?" _ z:exp() _ ":" _ {z}) y:(@) { Built::Kind(ExpKind::Ternary(x, z, y)) }
            --
            x:@ (_ "<==>" _) y:(@) { Built::Kind(ExpKind::BinOp(BinOp::Iff, x, y)) }
            --
            x:@ (_ "==>" _) y:(@) { Built::Kind(ExpKind::BinOp(BinOp::Implies, x, y)) }
            --
            x:@ (_ "--*" _) y:(@) { Built::Kind(ExpKind::MagicWand(x, y)) }
            --
            x:@ (_ "||" _) y:(@) { Built::Kind(ExpKind::BinOp(BinOp::Or, x, y)) }
            --
            x:@ (_ "&&" _) y:(@) { Built::Kind(ExpKind::BinOp(BinOp::And, x, y)) }
            --
            x:@ (_ "!=" _) y:(@) { Built::Kind(ExpKind::BinOp(BinOp::Neq, x, y)) }
            x:@ (_ "==" _) y:(@) { Built::Kind(ExpKind::BinOp(BinOp::Eq, x, y)) }
            --
            e:comparison_exp() { Built::Exp(e) }
        }

        /// One operand, or several with a comparison between neighbours. Its own
        /// rule because parentheses add no node: from the operands alone,
        /// `(a < b) < c`, which compares a boolean, would look like the chain
        /// `a < b < c`.
        rule comparison_exp() -> Exp
            = first:operand() rest:(_ op:comparison_op() _ operand:operand() { (op, operand) })*
                { comparison_chain(first, rest) }

        /// With the position of all its text: if it stands in parentheses, the position of
        /// the expression is that of what is inside.
        rule operand() -> (Position, Exp) = node(<e:sum_exp() { move |pos| (pos, e) }>)

        rule comparison_op() -> BinOp
            = "<=" { BinOp::Le }
            / ">=" { BinOp::Ge }
            / ">" { BinOp::Gt }
            / "<" { BinOp::Lt }
            / kw(<"in">) { BinOp::In }

        /// The operators that bind tighter than a comparison.
        rule sum_exp() -> Exp = precedence! {
            start:position!() e:@ end:position!() { Built::at(e, Position::of(start..end)) }
            --
            x:(@) (_ "-" _) y:@ { Built::Kind(ExpKind::BinOp(BinOp::Minus, x, y)) }
            x:(@) (_ "+" _) y:@ { Built::Kind(ExpKind::BinOp(BinOp::Plus, x, y)) }
            x:(@) (_ "++" _) y:@ { Built::Kind(ExpKind::BinOp(BinOp::Concat, x, y)) }
            x:(@) (_ kw(<"union">) _) y:@ { Built::Kind(ExpKind::BinOp(BinOp::Union, x, y)) }
            x:(@) (_ kw(<"setminus">) _) y:@ { Built::Kind(ExpKind::BinOp(BinOp::SetMinus, x, y)) }
            x:(@) (_ kw(<"intersection">) _) y:@ { Built::Kind(ExpKind::BinOp(BinOp::Intersection, x, y)) }
            x:(@) (_ kw(<"subset">) _) y:@ { Built::Kind(ExpKind::BinOp(BinOp::Subset, x, y)) }
            --
            x:(@) (_ "*" _) y:@ { Built::Kind(ExpKind::BinOp(BinOp::Mult, x, y)) }
            x:(@) (_ "/" _) y:@ { Built::Kind(ExpKind::BinOp(BinOp::Div, x, y)) }
            x:(@) (_ "\\" _) y:@ { Built::Kind(ExpKind::BinOp(BinOp::IntDiv, x, y)) }
            x:(@) (_ "%" _) y:@ { Built::Kind(ExpKind::BinOp(BinOp::Mod, x, y)) }
            "-" _ x:@ { Built::Kind(ExpKind::UnOp(UnOp::Neg, x)) }
            "!" _ x:@ { Built::Kind(ExpKind::UnOp(UnOp::Not, x)) }
            // Viper's atoms include a negation, so an annotation before one is
            // on the negation: `@a("x") !e.f` annotates `!e.f`.
            anns:atom_annotations() start:position!() op:("-" { UnOp::Neg } / "!" { UnOp::Not }) _ x:@ {
                Built::Annotated(anns, start, ExpKind::UnOp(op, x))
            }
            --
            x:@ i:(_ "." i:ident() {i}) { Built::Kind(ExpKind::Field(x, i)) }
            x:@ _ "[" _ s:seq_op() _ "]" { Built::Kind(ExpKind::Index(x, s)) }
            --
            // An annotation is on the atom that follows it, as in Viper:
            // `@a("x") e.f` annotates `e`. Parentheses add no node, so
            // `@a("x") (@b("y") e)` leaves both on `e`, the outer one first.
            anns:atom_annotations() x:@ {
                let mut x = x;
                x.annotate(anns);
                Built::Exp(x)
            }
            --
            a:atom_exp() { Built::Exp(a) }
        }

        /// An atom as an expression. One in parentheses keeps what was written
        /// inside them, annotations included.
        rule atom_exp() -> Exp
            = node(<"(" _ e:exp() _ ty:(":" _ ty:type_() { ty })? _ ")" { move |pos| match ty {
                Some(ty) => Exp::new(pos, ExpKind::Ascribe(e, ty)),
                None => e
            } }>)
            / node(<kind:atom() { move |pos| Exp::new(pos, kind) }>)

        pub(super) rule exp() -> Exp = full_exp()

        rule suffix_exp() -> Exp = start:position!() anns:annotations() a:atom_exp() suff:(_ s:suffix() end:position!() { (s, end) })*
            {
                let mut res = a;
                res.annotate(anns);
                for (s, end) in suff {
                    let kind = match s {
                        Ok(id) => ExpKind::Field(res, id),
                        Err(e) => ExpKind::Index(res, IndexOp::Index(e))
                    };
                    res = Exp::new(Position::of(start..end), kind);
                }
                res
            }

        rule suffix() -> Result<Ident, Exp> = "." id:ident() { Ok(id) } / "[" _ e:exp() _ "]" { Err(e) }

        rule seq_op() -> IndexOp
            = ".." _ e:exp() { IndexOp::UpperBound(e) }
            / e:exp() _ ".." _ f:exp()? { match f {
                Some(f) => IndexOp::Range(e, f),
                None => IndexOp::LowerBound(e)
            } }
            / e:exp() _ ":=" _ f:exp() { IndexOp::Assign(e, f) }
            / e:exp() { IndexOp::Index(e) }

        /// Statements

        rule block() -> StmtBlock
            = node(<"{" _ body:(s:annotated_statement() opt_semi() { s})* "}" { move |pos| Block { pos, body } }>)

        rule annotated_statement() -> Statement
            = annotated(<kind:statement() { move |annotations, pos| Statement { annotations, pos, kind } }>)

        rule block_exp() -> ExpBlock = node(<"{" _ body:exp() _ "}" { move |pos| Block { pos, body } }>)

        pub(super) rule statement() -> StatementKind
            = kw(<"assert">) _ e:exp() { StatementKind::Assert(e)}
            / kw(<"refute">) _ e:exp() { StatementKind::Refute(e)}
            / kw(<"assume">) _ e:exp() { StatementKind::Assume(e)}
            / kw(<"inhale">) _ e:exp() { StatementKind::Inhale(e)}
            / kw(<"exhale">) _ e:exp() { StatementKind::Exhale(e)}
            / kw(<"fold">) _ e:fold_target() { StatementKind::Fold(e)}
            / kw(<"unfold">) _ e:fold_target() { StatementKind::Unfold(e)}
            / kw(<"goto">) _ id:ident() { StatementKind::Goto(id)}
            / kw(<"label">) _ id:idndecl() invs:(_ i:invariant() { i })* { StatementKind::Label(id, invs)}
            / kw(<"var">) args:opt(<formal_arg() ++ comma()>) e:opt(<":=" _ e:assign_rhs() {e}>) { StatementKind::Var(args.unwrap_or_default(), e)}
            / while_statement()
            / if_statement()
            // Statements we do not implement. Each is parsed into an
            // `Unsupported` marker so the declaration containing it is reported
            // by name and the rest of the file still verifies.
            / kw(<"package">) _ exp() opt(<block()>) { StatementKind::Unsupported("`package`") }
            / kw(<"apply">) _ exp() { StatementKind::Unsupported("`apply`") }
            / kw(<"quasihavocall">) _ (formal_arg() ++ comma()) _ "::" _ exp() { StatementKind::Unsupported("`quasihavocall`") }
            / kw(<"quasihavoc">) _ exp() { StatementKind::Unsupported("`quasihavoc`") }
            / kw(<"fresh">) _ (ident() ++ comma()) { StatementKind::Unsupported("`fresh`") }
            / constraining_block() { StatementKind::Unsupported("`constraining`") }
            / define() { StatementKind::Unsupported("a local `define`") }
            // `a, b := e1, e2`: Viper binds several targets only from a method
            // call, so this is reported as unsupported rather than as a parse
            // error that names the comma.
            / multi_assign_stmt()
            / assign_stmt()
            / b:block() { StatementKind::Block(b) }


        rule opt_semi() = _ ";"? _

        rule semied<R>(r: rule<R>) -> R  = r:r() opt_semi() { r }
        rule tupled<R>(r: rule<R>) -> Vec<R> = "(" _ res:(r() ** comma()) _ ")" { res }
        rule bracketed<R>(r: rule<R>) -> Vec<R> = "[" _ res:(r() ** comma()) _ "]" { res }

        rule while_statement() -> StatementKind = kw(<"while">) _ "(" _ cond:exp() _ ")" _ spec:semied(<while_spec_item()>)* _ block:block()
            {
                let mut invs = Vec::new();
                let mut decs = Vec::new();
                for item in spec {
                    match item {
                        Ok(inv) => invs.push(inv),
                        Err(dec) => decs.push(dec),
                    }
                }
                StatementKind::While(cond, invs, decs, block)
            }

        rule while_spec_item() -> Result<Clause, Decreases> = i:invariant() { Ok(i) } / d:decreases_raw() { Err(d) }

        rule clause<K>(keyword: rule<K>) -> Clause
            = node(<kw(<keyword()>) _ exp:exp() { move |pos| Clause { pos, exp } }>)

        rule invariant() -> Clause = clause(<"invariant">)

        rule if_statement() -> StatementKind = if_with(<"if">)

        rule if_with<K>(keyword: rule<K>) -> StatementKind
            = kw(<keyword()>) _ "(" _ cond:exp() _ ")" _ then:block() else_:opt(<else_block()>)
                { StatementKind::If(cond, then, else_) }

        /// `elseif` is an `else` with nothing but another `if` in it.
        rule else_block() -> StmtBlock
            = kw(<"else">) _ block:block() { block }
            / node(<kind:if_with(<"elseif">) { move |pos| {
                let nested = Statement { annotations: Default::default(), pos, kind };
                Block { pos, body: vec![nested] }
            } }>)

        rule multi_assign_stmt() -> StatementKind =
            (assign_target() ++ comma()) _ ":=" _ e:(exp() ++ comma())
            {? if e.len() > 1 {
                Ok(StatementKind::Unsupported("an assignment of expressions to several targets"))
            } else {
                Err("a single right-hand side")
            } }

        rule assign_stmt() -> StatementKind = tgts:(tgts:(assign_target() ++ comma()) _ ":=" { tgts })? _ rhs:assign_rhs()
            { StatementKind::Assign(tgts.unwrap_or_default(), rhs) }

        // An annotation on the target itself has nowhere to go (one on a field
        // target's receiver is kept), and in Viper there cannot be one:
        // `(@a("x") y) := e` is no assignment there either.
        rule assign_target() -> AssignLhs = e:suffix_exp() {? match *e.kind {
            ExpKind::Ident(idn) if e.annotations.is_empty() => Ok(AssignLhs::Ident(idn)),
            ExpKind::Field(base, idn) if e.annotations.is_empty() => Ok(AssignLhs::Field(base, idn)),
            _ => Err("assignment lhs must be identifier or field access"),
        }}

        rule assign_rhs() -> AssignRhs = e:exp() { AssignRhs::Exp(e) }

        rule constraining_block() -> () = kw(<"constraining">) _ "(" _ exp() ++ comma() _ ")" _ block()

        rule expression_or_block() -> ExpOrBlock = exp:exp()  { ExpOrBlock::Exp(exp) } / block:block() { ExpOrBlock::Block(block) }

        /// Declarations

        pub rule vpr_program() -> Program = _ decls:(d:single_decl() { vec![d] } / multi_decl()) ** opt_semi() _
            { Program(decls.into_iter().flatten().collect()) }

        rule single_decl() -> Declaration
            = i:import() { Declaration::Import(i) }
            / d:define() { Declaration::Define(d) }
            / f:function() { Declaration::Function(f) }
            / p:predicate() { Declaration::Predicate(p) }
            / m:method() { Declaration::Method(m) }

        rule import() -> Import = annotated(<kw(<"import">) _ r:("<" _ r:relative_path() _ ">" { (r, false) } / "\"" _ r:relative_path() _ "\"" { (r, true) })
            { move |annotations, pos| Import { annotations, pos, path: r.0, local: r.1 } }>)

        rule define() -> Define = annotated(<kw(<"define">) _ name:idndecl() _ args:(tupled(<idndecl()>))? _ body:expression_or_block()
            { move |annotations, pos| Define { annotations, pos, name, args, body } }>)

        rule multi_decl() -> Vec<Declaration> =
            domain() / field() / adt()

        rule domain_params() -> Vec<IdnDecl> = params:(bracketed(<idndecl()>))? { params.unwrap_or_default() }

        rule domain() -> Vec<Declaration> = annotated(<
            kw(<"domain">) _
            name:idndecl() _
            params:domain_params() _
            interp:domain_interpretation()? _
            "{" _ elements:(domain_element() ** _) _ "}"
        { move |annotations, pos| {
            [Declaration::Domain(Domain { annotations, pos, name: name.clone(), params, interpretation: interp.unwrap_or_default() })].into_iter().chain(
                elements.into_iter().map(|kind| Declaration::DomainElement(DomainElement { domain: name.0.clone(), kind }))
            ).collect()
        } }>)

        rule domain_interpretation() -> Vec<(Ident, String)> = kw(<"interpretation">) _ rs:tupled(<interpretation_elt()>) { rs }

        rule interpretation_elt() -> (Ident, String) = i:ident() _ ":" _ s:string_lit() { (i, s)}

        rule domain_element() -> DomainElementKind = f:domain_function() { DomainElementKind::Function(f)} / a:axiom() { DomainElementKind::Axiom(a) }

        rule domain_function() -> DomainFunction = annotated(<u:kw(<"unique">)? _ signature:domain_function_signature() interpretation:opt(<func_interpretation()>)
            { move |annotations, pos| DomainFunction { annotations, pos, unique: u.is_some(), signature, interpretation } }>)

        rule domain_function_signature() -> Signature = kw(<"function">) _ id:idndecl() _ "(" _ args:(decl_formal_arg() ** comma()) _ ")" _ ":" _ ret:type_()
            { Signature { name: id, args, ret: vec!(ArgOrType::Type(ret)) } }

        rule func_interpretation() -> String = kw(<"interpretation">) _ s:string_lit() { s }

        // The annotations before a `field` list are on each of its fields.
        rule field() -> Vec<Declaration> = annotations:annotations() kw(<"field">) _ fields:(formal_arg() ++ comma())
            { fields.into_iter().map(|f| Declaration::Field(Field { annotations: annotations.clone(), decl: f })).collect() }

        rule function() -> Function = annotated(<signature:function_signature() contract:contract() body:opt(<block_exp()>)
            { move |annotations, pos| Function { annotations, pos, signature, contract, body } }>)

        rule function_signature() -> Signature = kw(<"function">) _ id:idndecl() _ "(" _ args:(decl_named_formal_arg() ** comma()) _ ")" _ ":" _ ret:type_()
            { Signature { name: id, args, ret: vec!(ArgOrType::Type(ret)) } }

        rule predicate() -> Predicate = annotated(<kw(<"predicate">) _ name:idndecl() _ args:tupled(<decl_named_formal_arg()>) body:opt(<block_exp()>)
            { move |annotations, pos| Predicate { annotations, pos, signature: Signature { name, args, ret: Vec::new() }, body } }>)

        rule formal_returns()  -> Vec<ArgOrType> = kw(<"returns">) _ rets:tupled(<decl_named_formal_arg()>) { rets }

        rule method() -> Method = annotated(<kw(<"method">) _ name:idndecl() _ args:tupled(<decl_named_formal_arg()>) ret:opt(<formal_returns()>) contract:contract() body:opt(<block()>)
            { move |annotations, pos| Method { annotations, pos, signature: Signature { name, args, ret: ret.unwrap_or_default() }, contract, body } }>)

        rule adt() -> Vec<Declaration> = annotated(<kw(<"adt">) _ name:idndecl() _ params:domain_params() _ vars:adt_variants() derives:opt(<derives()>)
            { move |annotations, pos| {
                let variants = vars.iter().map(|v| Variant { name: v.signature.name.clone(), fields: v.signature.args.clone() }).collect();
                let adt = Adt { annotations, pos, name: name.clone(), params, variants, derives: derives.map(|s| vec![s]).unwrap_or_default() };
                let identity = adt.identity();
                [Declaration::Adt(adt)].into_iter().chain(vars.into_iter().map(|mut v| { v.signature.ret = vec![ArgOrType::Type(identity.clone())]; Declaration::AdtConstructor(v) })).collect()
            } }>)

        rule adt_variant() -> AdtConstructor = annotated(<name:idndecl() _ fields:tupled(<formal_arg()>)
            { move |annotations, pos| AdtConstructor { annotations, pos, signature: Signature { name, args: fields.into_iter().map(ArgOrType::Arg).collect(), ret: vec![] } } }>)

        rule adt_variants() -> Vec<AdtConstructor> = "{" _ vars:(v:adt_variant() _ { v })* "}" { vars }

        rule derives() -> String = kw(<"derives">) _ "{" _ str:$((!"}" [_])*) _ "}" { str.to_string() }

        rule relative_path() -> String = s:$(['~' | '.']? (['/']? ['.' | 'A'..='Z' | 'a'..='z' | '0'..='9' | '_' | '\\' | '-' | ' '])+) { s.to_string() }

        rule string_lit() -> String = str:$("\"" _ (!"\"" [_])* _ "\"") { str.to_string() }

        rule axiom() -> Axiom = annotated(<kw(<"axiom">) _ name:idndecl()? _ exp:block_exp()
            { move |annotations, pos| Axiom { annotations, pos, name, exp } }>)

        rule precondition() -> Clause = clause(<"requires">)

        rule postcondition() -> Clause = clause(<"ensures">)

        rule decreases_raw() -> Decreases = node(<kw(<"decreases">) kind:opt(<decreases_kind()>) guard:opt(<kw(<"if">) _ e:exp() { e }>)
            { move |pos| Decreases { pos, kind, guard } }>)

        rule decreases_kind() -> DecreasesKind = "*" { DecreasesKind::Star } / "_" { DecreasesKind::Underscore } / e:(exp() ++ comma()) { DecreasesKind::Exp(e) }

        rule contract() -> Contract =
            pres:(_ p:(e:precondition() { Ok(e) } / d:decreases_raw() { Err(d) }) opt(<";">) {p})*
            posts:(_ p:(e:postcondition() { Ok(e) } / d:decreases_raw() { Err(d) }) opt(<";">) {p})*
            {
                let mut precondition = Vec::new();
                let mut postcondition = Vec::new();
                let mut decreases = Vec::new();
                for p in pres {
                    match p {
                        Ok(e) => precondition.push(e),
                        Err(d) => decreases.push(d),
                    }
                }
                for p in posts {
                    match p {
                        Ok(e) => postcondition.push(e),
                        Err(d) => decreases.push(d),
                    }
                }
                Contract { precondition, postcondition, decreases }
            }


    }
}

/// Parse a whole file.
pub fn parse(source: &str) -> Result<Program, Message> {
    viper_parser::vpr_program(source).map_err(|error| {
        let offset = error.location.offset;
        let rest = &source[offset..];
        let word = rest.find(|c: char| !(c.is_alphanumeric() || c == '_'));
        let length = match word.unwrap_or(rest.len()) {
            0 => rest.chars().next().map_or(0, char::len_utf8),
            word => word,
        };
        let expected = expected(error.expected.tokens().collect());
        let (place, found) = match &rest[..length] {
            // The last character, as no text is left.
            "" => {
                let before = source.trim_end();
                let last = before.chars().next_back().map_or(0, char::len_utf8);
                (
                    before.len() - last..before.len(),
                    "the end of the file".into(),
                )
            }
            found => (offset..offset + length, format!("`{found}`")),
        };
        Message::error(format!("expected {expected}, found {found}"))
            .at(Position::of(place))
            .label(format!("expected {expected}"))
    })
}

/// What the parser could have read, in words. `tokens` is everything it tried, which for
/// an expression are dozens of tokens. The grammar itself says which they are: all that
/// it tries at the start of one.
fn expected(tokens: BTreeSet<&str>) -> String {
    fn tried<T>(result: Result<T, ParseError<LineCol>>) -> BTreeSet<&'static str> {
        let error = result.err().expect("no Viper is written like this");
        error.expected.tokens().collect()
    }
    // A statement can start with an expression, so it comes first.
    let kinds = [
        ("a declaration", tried(viper_parser::vpr_program("?"))),
        ("a statement", tried(viper_parser::statement("?"))),
        ("an expression", tried(viper_parser::exp("?"))),
        ("a type", tried(viper_parser::type_("?"))),
        // `?` is an operator itself.
        ("an operator", tried(viper_parser::exp("1 #"))),
    ];
    let mut words = Vec::new();
    let mut rest = tokens.clone();
    rest.remove(r#"" ""#);
    for (kind, mut starts) in kinds {
        starts.remove("EOF");
        if starts.is_subset(&tokens) && !starts.is_disjoint(&rest) {
            rest.retain(|token| !starts.contains(token));
            words.push(kind.to_string());
        }
    }
    // The parser quotes what is written like this, and names the rest.
    words.extend(rest.iter().map(|token| {
        let quoted = token.strip_prefix('"').and_then(|t| t.strip_suffix('"'));
        match quoted {
            Some(text) => format!("`{}`", text.replace(r#"\""#, "\"").replace(r"\\", r"\")),
            None if *token == "EOF" => "the end of the file".to_string(),
            None => token.to_string(),
        }
    }));
    let last = words.pop().unwrap_or_default();
    match words.as_slice() {
        [] => last,
        _ => format!("{} or {last}", words.join(", ")),
    }
}

/// Words that are never an identifier: Silver's `basicKeywords` and the
/// keywords of the plugins it loads by default (`adt`, `derives`, `without`,
/// `decreases`, `refute`). A word only counts as reserved when it is the whole
/// word: `Integer` or `inhaled` are ordinary identifiers. `perm` is absent, as
/// in Silver, where it may name a field.
const RESERVED: &[&str] = &[
    "true",
    "false",
    "null",
    "Set",
    "Seq",
    "Map",
    "Multiset",
    "Int",
    "Bool",
    "Perm",
    "Ref",
    "Rational",
    "forperm",
    "let",
    "in",
    "union",
    "intersection",
    "setminus",
    "subset",
    "range",
    "if",
    "else",
    "elseif",
    "while",
    "goto",
    "label",
    "var",
    "new",
    "assert",
    "assume",
    "refute",
    "forall",
    "exists",
    "inhale",
    "exhale",
    "unfold",
    "fold",
    "unfolding",
    "package",
    "apply",
    "applying",
    "asserting",
    "quasihavoc",
    "quasihavocall",
    "acc",
    "none",
    "wildcard",
    "write",
    "epsilon",
    "requires",
    "ensures",
    "returns",
    "decreases",
    "result",
    "old",
    "lhs",
    "function",
    "method",
    "predicate",
    "field",
    "domain",
    "interpretation",
    "unique",
    "axiom",
    "define",
    "import",
    "adt",
    "derives",
    "without",
    "invariant",
];

/// What an operator of the grammar builds.
enum Built {
    /// An expression that is all of the text.
    Kind(ExpKind),
    /// An expression that starts at the offset, behind its annotations.
    Annotated(Annotations, usize, ExpKind),
    /// An expression with a position of its own: parentheses add no node.
    Exp(Exp),
}

impl Built {
    fn at(self, pos: Position) -> Exp {
        match self {
            Built::Kind(kind) => Exp::new(pos, kind),
            Built::Annotated(annotations, start, kind) => Exp {
                annotations,
                ..Exp::new(Position::of(start..pos.end()), kind)
            },
            Built::Exp(exp) => exp,
        }
    }
}

/// `a < b <= c` as Viper reads it: `a < b && b <= c`, the conjunctions nested
/// to the left. Every operand but the first and last occurs twice.
fn comparison_chain(first: (Position, Exp), rest: Vec<(BinOp, (Position, Exp))>) -> Exp {
    let binary = |op, (lhs_pos, lhs): (Position, Exp), (rhs_pos, rhs): (Position, Exp)| {
        let pos = Position::of(lhs_pos.start()..rhs_pos.end());
        Exp::new(pos, ExpKind::BinOp(op, lhs, rhs))
    };
    let start = first.0;
    let mut rest = rest.into_iter();
    let Some((op, mut last)) = rest.next() else {
        return first.1;
    };
    let mut chain = binary(op, first, last.clone());
    for (op, operand) in rest {
        let link = binary(op, last, operand.clone());
        chain = binary(BinOp::And, (start, chain), (operand.0, link));
        last = operand;
    }
    chain
}

/// Every node has the position of its text, from the first token to the last.
#[test]
fn positions_are_those_of_the_text() {
    use crate::viper::visit::{AstVisitable, AstVisitor};
    const PROGRAM: &str = r#"
import "a.vpr"  // comment
define twice(a) (a + a) /* comment */
define skip { }
field f: Int  , g: Seq[ Ref ]
domain D[T] interpretation (SMT: "Int") {
  unique function c(): Map[Int , T ]  // comment
  function d(D[T], x: T): Bool interpretation "d"
  @a("x") axiom ax { forall t: T :: { d(c(), t) } { c() } d( c() , t ) }  // comment
}
adt List[T] { Nil()  Cons(head: T, tail: List[T])  } derives { x }
@a("x") predicate P( x: Ref )  // comment

function fac(n: Int): Int
  requires 0 <= n < 7 ;  // comment
  decreases n if n > 0  // comment
  ensures  result  >= (1)  // comment
{ n == 0 ? 1 : (n * fac(n - 1))  }

method m(x: Ref, s: Seq[Int], b: Map[Int, Int]) returns (y: Int  )
  requires acc( x.f ) && acc(P(x), 1/2) && ! ( x == null )
  ensures [ true , old( x.f ) == old[l]( x.f ) ] // comment
{
  var i: Int  // comment
  var j: Int := s[ 0 .. 2 ] [1]  ;
  x.f , y := m(x, Seq[Int]( 1 , 2 ), Map( 1 := 2 )) // comment
  while ( i < |s| )
    invariant 0 <= i // comment
    decreases  // comment
  { i := i + 1 /* comment */ }
  var  // comment
  if (i == 0) { } elseif ( @b("y") ! (i == 1)  ) { fold P(x) } else { unfold acc(P(x) , 1/2) }
  label l  // comment
    invariant  true  // comment
  goto l // comment
  package true --* true // comment
  assert unfolding P(x) in forperm r: Ref [r.f] :: (r in Set(x)) // comment
  assume let z == (b[1 := 2]) in domain( z ) union Set[Int]() == Set(1)
}  // comment
"#;
    struct Check(usize);
    impl Check {
        fn text(&self, pos: Position) -> &str {
            &PROGRAM[pos.start()..pos.end()]
        }
    }
    impl AstVisitor for Check {
        fn visit_position(&mut self, pos: &Position) {
            let text = self.text(*pos);
            assert!(!text.is_empty() && text == text.trim(), "{text:?}");
            assert!(
                !text.ends_with("comment") && !text.ends_with("*/"),
                "{text:?}"
            );
            assert!(!text.starts_with('/') && !text.ends_with(';'), "{text:?}");
            self.0 += 1;
        }

        fn enter_ident(&mut self, ident: &Ident) {
            let Name::Raw(name) = &ident.name else {
                panic!("nothing is interned yet");
            };
            assert_eq!(self.text(ident.pos), name);
        }
    }
    let program = viper_parser::vpr_program(PROGRAM).unwrap();
    let mut check = Check(0);
    check.visit(&program);
    assert!(check.0 > 300, "only {} positions", check.0);

    let texts = |src: &str| {
        struct Texts<'a>(&'a str, Vec<&'a str>);
        impl AstVisitor for Texts<'_> {
            fn enter_exp(&mut self, exp: &Exp) {
                self.1.push(&self.0[exp.pos.start()..exp.pos.end()]);
            }
        }
        let mut texts = Texts(src, Vec::new());
        let exp = viper_parser::exp(src).unwrap();
        exp.drive(&mut texts);
        texts
            .1
            .iter()
            .map(|text| text.to_string())
            .collect::<Vec<_>>()
    };
    // Parentheses and annotations belong only to what stands around them.
    assert_eq!(
        texts(r#"( a + b ) * @k("v") -(c)"#),
        [
            r#"( a + b ) * @k("v") -(c)"#,
            "a + b",
            "a",
            "b",
            "-(c)",
            "c"
        ]
    );
    assert_eq!(
        texts(r#"@k("v") a + acc(@k("v") b.f)"#),
        [
            r#"@k("v") a + acc(@k("v") b.f)"#,
            "a",
            r#"acc(@k("v") b.f)"#,
            r#"@k("v") b.f"#,
            "b",
            // The amount that is left out.
            r#"acc(@k("v") b.f)"#,
        ]
    );
    // An operand of a chain stands in two comparisons.
    assert_eq!(
        texts("a < (b) <= c"),
        ["a < (b) <= c", "a < (b)", "a", "b", "(b) <= c", "b", "c"]
    );
}

/// Identifiers that start with a keyword are ordinary identifiers, and a
/// keyword never matches as the prefix of a longer word.
#[test]
fn keyword_prefixed_identifiers() {
    let parse = |src| *viper_parser::exp(src).unwrap().kind;
    for name in [
        "assertion",
        "inhaled",
        "elseif_",
        "Integer",
        "newer",
        "letter",
        "accum",
        "forallCount",
        "resultant",
        "trueish",
    ] {
        assert_eq!(parse(name), ExpKind::Ident(raw_name(name)), "{name}");
    }
    // `letter == (3) in s` is `letter == ((3) in s)`, not `let ter == (3) in s`.
    let ExpKind::BinOp(BinOp::Eq, lhs, rhs) = parse("letter == (3) in s") else {
        panic!("expected an equality");
    };
    assert_eq!(lhs, raw_ident("letter"));
    assert!(matches!(&*rhs.kind, ExpKind::BinOp(BinOp::In, ..)));
    // `x inside` is not `x in side`, and `accum(x)` is a call, not `acc(..)`.
    assert!(viper_parser::exp("x inside").is_err());
    assert!(matches!(parse("accum(x)"), ExpKind::Call(_)));
    // Reserved words stay reserved whatever follows them.
    assert!(matches!(parse("result"), ExpKind::Result));
    assert!(viper_parser::exp("assert").is_err());
}

/// A `decreases` without arguments ends before the next declaration or
/// invariant instead of reading its keyword as the measure.
#[test]
fn bare_decreases() {
    for next in [
        "function g(): Int",
        "method m()",
        "predicate p()",
        "field f: Int",
        "domain D {}",
        "define d 1",
        "import \"a.vpr\"",
        "adt A { C() }",
    ] {
        let prog = viper_parser::vpr_program(&format!("function h(): Int\n  decreases\n\n{next}"))
            .unwrap_or_else(|e| panic!("{next}: {e}"));
        let Declaration::Function(h) = &prog.0[0] else {
            panic!("expected a function");
        };
        assert!(prog.0.len() >= 2, "{next}");
        assert_eq!(h.contract.decreases.len(), 1, "{next}");
        assert!(h.contract.decreases[0].kind.is_none(), "{next}");
    }
    viper_parser::vpr_program("method m() { while (true) decreases invariant true {} }").unwrap();
    // `domain(m)` is still the domain of a map.
    assert!(viper_parser::exp("domain(m)").is_ok());
}

/// A macro local to a method body is one unsupported statement.
#[test]
fn local_define_is_unsupported() {
    let prog =
        viper_parser::vpr_program("method m(x: Int) { define A x > 0 && x < 9 assert A }").unwrap();
    let Declaration::Method(m) = &prog.0[0] else {
        panic!("expected a method");
    };
    let body = format!("{:?}", m.body);
    assert!(body.contains("Unsupported(\"a local `define`\")"), "{body}");
}

/// `return` and `havoc` are not Viper keywords (VerCors names a variable
/// `return`).
#[test]
fn return_and_havoc_are_names() {
    viper_parser::vpr_program(
        "method havoc() returns (res: Bool)
         method m() { var return: Bool return := havoc() return := true assert return }",
    )
    .unwrap();
}

/// A reserved word is rejected wherever a name is declared or referred to.
#[test]
fn reserved_words_are_not_names() {
    for template in [
        "field KW: Int",
        "function KW(): Int",
        "function f(KW: Int): Int",
        "predicate KW()",
        "method KW()",
        "method m() returns (KW: Int)",
        "domain KW {}",
        "domain D[KW] {}",
        "domain D { function KW(): Int }",
        "domain D { axiom KW { true } }",
        "adt KW { C() }",
        "adt A { KW() }",
        "adt A { C(KW: Int) }",
        "define KW true",
        "define d(KW) true",
        "method m() { var KW: Int }",
        "method m() { label KW }",
        "method m() { goto KW }",
        "method m(x: Ref) { x.KW := 1 }",
        "method m(x: Ref) { assert x.KW == 1 }",
        "method m() { x := new(KW) }",
        "method m() { assert forall KW: Int :: true }",
        "method m() { assert let KW == (1) in true }",
    ] {
        viper_parser::vpr_program(&template.replace("KW", "name"))
            .unwrap_or_else(|e| panic!("{template}: {e}"));
        for word in RESERVED {
            let src = template.replace("KW", word);
            assert!(viper_parser::vpr_program(&src).is_err(), "{src}");
        }
    }
}

/// Reserving a keyword does not take away the construct it introduces.
#[test]
fn keyword_constructs_parse() {
    let parse = |src| *viper_parser::exp(src).unwrap().kind;
    let label = |name: &str| Some(raw_name(name));
    assert_eq!(parse("old(x)"), ExpKind::Old(None, raw_ident("x")));
    assert_eq!(parse("old[l](x)"), ExpKind::Old(label("l"), raw_ident("x")));
    // `lhs` is no label name, but `old[lhs]` reads the left of a magic wand.
    assert_eq!(
        parse("old[lhs](x)"),
        ExpKind::Old(label("lhs"), raw_ident("x"))
    );
    assert!(viper_parser::exp("old[old](x)").is_err());
    assert_eq!(parse("null"), ExpKind::Const(ConstKind::Null));
    assert!(matches!(parse("perm(x.f)"), ExpKind::UnOp(UnOp::Perm, _)));
    assert!(matches!(
        parse("unfolding P(x) in x.f"),
        ExpKind::Unfolding(..)
    ));
    assert_eq!(
        parse("applying (true --* true) in true"),
        ExpKind::Unsupported("`applying`")
    );
    assert_eq!(
        parse("asserting (x > 0) in x"),
        ExpKind::Unsupported("`asserting`")
    );
    viper_parser::vpr_program(
        "domain D interpretation (SMTLIB: \"Int\") {
           unique function u(): D
           function f(d: D): Int interpretation \"f\"
         }
         adt A { C(a: Int) } derives { contains without a }
         field f: Int
         method m(x: Ref, s: Set[Int], n: Map[Int, Int]) {
           var y: Ref := null
           y := new(f)
           y := new(*)
           label l invariant true
           goto l
           assert s union s == s intersection s && s subset s setminus s
           assert domain(n) == range(n)
           refute false
           package true --* true {}
           apply true --* true
           quasihavoc x.f
           quasihavocall z: Ref :: z.f
         }",
    )
    .unwrap();
}

/// Silver does not reserve `perm`, the name of an annotation, or the words
/// `do`, `skip` and `continue`.
#[test]
fn unreserved_words_are_names() {
    viper_parser::vpr_program(
        "field perm: Int
         @old(\"a\") @domain.label(\"b\")
         method m(x: Ref) {
           var do: Int var skip: Int var continue: Int
           x.perm := do + skip + continue
         }",
    )
    .unwrap();
}

#[test]
fn precedence_test() {
    let exp = viper_parser::exp("!r.b").unwrap();
    assert_eq!(
        exp,
        raw_exp(ExpKind::UnOp(
            UnOp::Not,
            raw_exp(ExpKind::Field(
                raw_exp(ExpKind::Ident(raw_name("r"))),
                raw_name("b")
            ))
        ))
    );
}

/// A chain of comparisons is the conjunction of its links, as in Viper.
#[test]
fn comparison_chains() {
    let parse = |src| viper_parser::exp(src).unwrap();
    for (chain, conjunction) in [
        ("a < b < c", "a < b && b < c"),
        (
            "a < b <= c > d >= e",
            "((a < b && b <= c) && c > d) && d >= e",
        ),
        ("a in s in t", "a in s && s in t"),
        ("a + 1 < f(b) * 2 < -c", "a + 1 < f(b) * 2 && f(b) * 2 < -c"),
        // The other operators end a chain: `==` does not extend one.
        ("a < b == c > d", "(a < b) == (c > d)"),
        ("p && a < b < c ==> q", "(p && (a < b && b < c)) ==> q"),
        ("!(a < b < c)", "!(a < b && b < c)"),
        ("a < b < c ? d : e", "(a < b && b < c) ? d : e"),
        ("a < b <==> c < d", "(a < b) <==> (c < d)"),
    ] {
        assert_eq!(parse(chain), parse(conjunction), "{chain}");
    }
    // A comparison in parentheses is an operand, not a link.
    let ExpKind::BinOp(BinOp::Lt, lhs, rhs) = *parse("(a < b) < c").kind else {
        panic!("expected a comparison");
    };
    assert_eq!((lhs, rhs), (parse("a < b"), raw_ident("c")));
    let ExpKind::BinOp(BinOp::Lt, lhs, rhs) = *parse("a < (b < c)").kind else {
        panic!("expected a comparison");
    };
    assert_eq!((lhs, rhs), (raw_ident("a"), parse("b < c")));
    assert!(viper_parser::exp("a < b <").is_err());
}

#[test]
fn unique_domain_function() {
    let prog = viper_parser::vpr_program(
        "domain D { unique function u(): D function f(): D unique function w(): Int }",
    )
    .unwrap();
    let unique: Vec<bool> = prog
        .0
        .iter()
        .filter_map(|d| match d {
            Declaration::DomainElement(DomainElement {
                kind: DomainElementKind::Function(f),
                ..
            }) => Some(f.unique),
            _ => None,
        })
        .collect();
    assert_eq!(unique, [true, false, true]);
}

#[cfg(test)]
fn raw_exp(kind: ExpKind) -> Exp {
    Exp::new(Position::NOWHERE, kind)
}

#[cfg(test)]
fn raw_type(kind: TypeKind) -> Type {
    Type {
        pos: Position::NOWHERE,
        kind,
    }
}

#[cfg(test)]
fn raw_name(name: &str) -> Ident {
    let name = Name::Raw(name.to_string());
    Ident {
        pos: Position::NOWHERE,
        name,
    }
}

#[cfg(test)]
fn raw_ident(name: &str) -> Exp {
    raw_exp(ExpKind::Ident(raw_name(name)))
}

#[cfg(test)]
fn int_lit(n: i64) -> Exp {
    raw_exp(ExpKind::Const(ConstKind::Int(n.into())))
}

#[test]
fn seq_literals() {
    let parse = |src| *viper_parser::exp(src).unwrap().kind;
    assert_eq!(
        parse("Seq[Int]()"),
        ExpKind::SeqLit(Some(raw_type(TypeKind::Int)), vec![])
    );
    assert_eq!(parse("Seq()"), ExpKind::SeqLit(None, vec![]));
    assert_eq!(
        parse("Seq(1, x)"),
        ExpKind::SeqLit(None, vec![int_lit(1), raw_ident("x")])
    );
    assert_eq!(
        parse("Seq[Seq[Bool]](s)"),
        ExpKind::SeqLit(
            Some(raw_type(TypeKind::Seq(Box::new(raw_type(TypeKind::Bool))))),
            vec![raw_ident("s")]
        )
    );
    // `Seq` must stand alone: a longer name is an ordinary function call.
    assert!(matches!(parse("Sequence(1)"), ExpKind::Call(_)));
}

#[test]
fn seq_length_and_range() {
    let parse = |src| *viper_parser::exp(src).unwrap().kind;
    assert_eq!(
        parse("|s|"),
        ExpKind::UnOp(UnOp::Cardinality, raw_ident("s"))
    );
    assert_eq!(
        parse("[0..n)"),
        ExpKind::BinOp(BinOp::Range, int_lit(0), raw_ident("n"))
    );
    // `|s ++ t| == |s| + |t|` keeps each `|..|` around its own operand.
    let ExpKind::BinOp(BinOp::Eq, lhs, rhs) = parse("|s ++ t| == |s| + |t|") else {
        panic!("expected an equality");
    };
    assert!(matches!(&*lhs.kind, ExpKind::UnOp(UnOp::Cardinality, inner)
        if matches!(&*inner.kind, ExpKind::BinOp(BinOp::Concat, ..))));
    assert!(matches!(&*rhs.kind, ExpKind::BinOp(BinOp::Plus, ..)));
}

#[test]
fn set_literals_and_types() {
    let parse = |src| *viper_parser::exp(src).unwrap().kind;
    assert_eq!(
        parse("Set[Int]()"),
        ExpKind::SetLit(Some(raw_type(TypeKind::Int)), vec![])
    );
    assert_eq!(parse("Set()"), ExpKind::SetLit(None, vec![]));
    assert_eq!(
        parse("Set(1, x)"),
        ExpKind::SetLit(None, vec![int_lit(1), raw_ident("x")])
    );
    assert_eq!(
        parse("Set[Seq[Bool]](s)"),
        ExpKind::SetLit(
            Some(raw_type(TypeKind::Seq(Box::new(raw_type(TypeKind::Bool))))),
            vec![raw_ident("s")]
        )
    );
    assert!(matches!(parse("Settings(1)"), ExpKind::Call(_)));
    assert_eq!(
        parse("Set[Set[Int]]()"),
        ExpKind::SetLit(
            Some(raw_type(TypeKind::Set(Box::new(raw_type(TypeKind::Int))))),
            vec![]
        )
    );
}

#[test]
fn multiset_literals_and_types() {
    let parse = |src| *viper_parser::exp(src).unwrap().kind;
    assert_eq!(
        parse("Multiset[Int]()"),
        ExpKind::MultisetLit(Some(raw_type(TypeKind::Int)), vec![])
    );
    assert_eq!(parse("Multiset()"), ExpKind::MultisetLit(None, vec![]));
    assert_eq!(
        parse("Multiset(1, x, 1)"),
        ExpKind::MultisetLit(None, vec![int_lit(1), raw_ident("x"), int_lit(1)])
    );
    assert_eq!(
        parse("Multiset[Multiset[Int]]()"),
        ExpKind::MultisetLit(
            Some(raw_type(TypeKind::Multiset(Box::new(raw_type(
                TypeKind::Int
            ))))),
            vec![]
        )
    );
    assert!(matches!(parse("Multisets(1)"), ExpKind::Call(_)));
    // A written `Multiset[T]` type, in a binder.
    let ExpKind::Quantifier(_, vars, ..) = parse("forall m: Multiset[Ref] :: true") else {
        panic!("expected a quantifier");
    };
    assert_eq!(
        vars[0].ty,
        raw_type(TypeKind::Multiset(Box::new(raw_type(TypeKind::Ref))))
    );
    // `x in m` and the set operators are the set syntax; typecheck tells a
    // multiset apart.
    assert!(matches!(
        parse("x in Multiset(x)"),
        ExpKind::BinOp(BinOp::In, ..)
    ));
}

#[test]
fn map_literals_and_types() {
    let parse = |src| *viper_parser::exp(src).unwrap().kind;
    let map = |k, v| raw_type(TypeKind::Map(Box::new(k), Box::new(v)));
    let pos = Position::NOWHERE;
    let entry = |key, value| MapEntry { pos, key, value };
    assert_eq!(
        parse("Map[Int, Bool]()"),
        ExpKind::MapLit(
            Some(map(raw_type(TypeKind::Int), raw_type(TypeKind::Bool))),
            vec![]
        )
    );
    assert_eq!(parse("Map()"), ExpKind::MapLit(None, vec![]));
    assert_eq!(
        parse("Map(1 := x, 2 := true)"),
        ExpKind::MapLit(
            None,
            vec![
                entry(int_lit(1), raw_ident("x")),
                entry(int_lit(2), raw_exp(ExpKind::Const(ConstKind::Bool(true)))),
            ]
        )
    );
    assert_eq!(
        parse("Map[Seq[Int], Map[Int, Int]]()"),
        ExpKind::MapLit(
            Some(map(
                raw_type(TypeKind::Seq(Box::new(raw_type(TypeKind::Int)))),
                map(raw_type(TypeKind::Int), raw_type(TypeKind::Int))
            )),
            vec![]
        )
    );
    assert!(matches!(parse("Mapping(1)"), ExpKind::Call(_)));
    // A written `Map[K, V]` type, in a binder.
    let ExpKind::Quantifier(_, vars, ..) = parse("forall m: Map[Ref, Int] :: true") else {
        panic!("expected a quantifier");
    };
    assert_eq!(
        vars[0].ty,
        map(raw_type(TypeKind::Ref), raw_type(TypeKind::Int))
    );
}

#[test]
fn map_domain_range_lookup_update() {
    let parse = |src| *viper_parser::exp(src).unwrap().kind;
    assert_eq!(parse("domain(m)"), ExpKind::MapDomain(raw_ident("m")));
    assert_eq!(parse("range(m)"), ExpKind::MapRange(raw_ident("m")));
    // `domains(m)` and `ranges(m)` stay function calls.
    assert!(matches!(parse("domains(m)"), ExpKind::Call(_)));
    assert!(matches!(parse("ranges(m)"), ExpKind::Call(_)));
    // Lookup and update share the sequence syntax; typecheck tells them apart.
    assert!(matches!(
        parse("m[k]"),
        ExpKind::Index(_, IndexOp::Index(_))
    ));
    assert!(matches!(
        parse("m[k := v]"),
        ExpKind::Index(_, IndexOp::Assign(..))
    ));
    // `k in domain(m)`: `in` takes the whole call.
    let ExpKind::BinOp(BinOp::In, _, rhs) = parse("k in domain(m)") else {
        panic!("expected `in` at the root");
    };
    assert!(matches!(&*rhs.kind, ExpKind::MapDomain(_)));
}

#[test]
fn set_operators() {
    let parse = |src| *viper_parser::exp(src).unwrap().kind;
    for (src, op) in [
        ("a union b", BinOp::Union),
        ("a intersection b", BinOp::Intersection),
        ("a setminus b", BinOp::SetMinus),
        ("a subset b", BinOp::Subset),
        ("x in a", BinOp::In),
    ] {
        let ExpKind::BinOp(got, ..) = parse(src) else {
            panic!("`{src}` is not a binary operation");
        };
        assert_eq!(got, op, "{src}");
    }
    // As in Viper, the set operators bind like `+`: tighter than `in` and `==`.
    let ExpKind::BinOp(BinOp::In, _, rhs) = parse("x in a union b") else {
        panic!("expected `in` at the root");
    };
    assert!(matches!(&*rhs.kind, ExpKind::BinOp(BinOp::Union, ..)));
}

#[cfg(test)]
fn annotation(key: &str, values: &[&str]) -> Annotation {
    Annotation {
        pos: Position::NOWHERE,
        key: key.to_string(),
        values: values.iter().map(|v| v.to_string()).collect(),
    }
}

/// An annotation is on the atom that follows it, as in Viper: a suffix or an
/// operator after that atom is outside it.
#[test]
fn annotation_is_on_the_following_atom() {
    let parse = |src| viper_parser::exp(src).unwrap();

    let field = parse(r#"@a("x") e.f"#);
    let ExpKind::Field(receiver, _) = &*field.kind else {
        panic!("expected a field read");
    };
    assert!(field.annotations.is_empty());
    assert_eq!(receiver.annotations.0, [annotation("a", &["x"])]);

    let and = parse(r#"@a("x", "y") @b.c() f(y) && g"#);
    let ExpKind::BinOp(BinOp::And, lhs, rhs) = &*and.kind else {
        panic!("expected a conjunction");
    };
    assert!(and.annotations.is_empty() && rhs.annotations.is_empty());
    assert_eq!(
        lhs.annotations.0,
        [annotation("a", &["x", "y"]), annotation("b.c", &[])]
    );

    // A `forall` is an atom: the annotation is on the whole quantifier.
    let forall = parse(r#"@k("1", "inf") forall x: Int :: {f(x)} {g(x)} f(x) > 0 && g(x) > 0"#);
    assert!(matches!(&*forall.kind, ExpKind::Quantifier(..)));
    assert_eq!(forall.annotations.0, [annotation("k", &["1", "inf"])]);

    // Parentheses make the atom, and keep what is annotated inside them.
    let paren = parse(r#"@a("x") (@b("y") p && q)"#);
    let ExpKind::BinOp(BinOp::And, p, _) = &*paren.kind else {
        panic!("expected a conjunction");
    };
    assert_eq!(paren.annotations.0, [annotation("a", &["x"])]);
    assert_eq!(p.annotations.0, [annotation("b", &["y"])]);

    // A negation is an atom too, with everything selected from its operand.
    let not = parse(r#"@a("x") !e.f && g"#);
    let ExpKind::BinOp(BinOp::And, lhs, _) = &*not.kind else {
        panic!("expected a conjunction");
    };
    assert!(matches!(&*lhs.kind, ExpKind::UnOp(UnOp::Not, _)));
    assert_eq!(lhs.annotations.0, [annotation("a", &["x"])]);
}

/// Where an expression is parsed as a location (an assignment target, the
/// argument of `acc`), an annotation on an atom inside it is kept, in
/// parentheses or not. There is none on the location itself, as in Viper.
#[test]
fn annotations_are_kept_in_locations() {
    let field_of = |target: &AssignLhs| match target {
        AssignLhs::Field(receiver, _) => receiver.annotations.0.clone(),
        other => panic!("expected a field target, got {other:?}"),
    };
    let program = viper_parser::vpr_program(r#"method m(r: Ref) { (@a("x") r).f := 1 }"#).unwrap();
    let Declaration::Method(m) = &program.0[0] else {
        panic!("expected a method");
    };
    let StatementKind::Assign(targets, _) = &m.body.as_ref().unwrap().body[0].kind else {
        panic!("expected an assignment");
    };
    assert_eq!(field_of(&targets[0]), [annotation("a", &["x"])]);

    for location in [r#"acc((@a("x") r).f)"#, r#"acc(@a("x") r.f)"#] {
        let ExpKind::Acc(acc) = *viper_parser::exp(location).unwrap().kind else {
            panic!("expected an accessibility predicate");
        };
        let ExpKind::Field(receiver, _) = &*acc.loc.kind else {
            panic!("expected a field location");
        };
        assert_eq!(receiver.annotations.0, [annotation("a", &["x"])]);
    }

    let parse = |src| viper_parser::exp(src);
    assert!(parse(r#"acc(@a("x") P(r))"#).is_err());
    assert!(parse(r#"acc(@a("x") (r.f))"#).is_err());
    assert!(parse(r#"unfolding @a("x") P(r) in true"#).is_err());
    assert!(parse(r#"unfolding P(@a("x") r) in true"#).is_ok());
}

/// The annotations of a call that is all of an assignment's right-hand side are
/// kept: they say that it is an expression and not the call of a method.
#[test]
fn annotations_are_kept_on_an_assigned_call() {
    let rhs = |src| {
        let program = viper_parser::vpr_program(src).unwrap();
        let Declaration::Method(m) = &program.0[0] else {
            panic!("expected a method");
        };
        match &m.body.as_ref().unwrap().body[0].kind {
            StatementKind::Assign(_, rhs) => rhs.clone(),
            other => panic!("expected an assignment, got {other:?}"),
        }
    };
    for annotated in [
        r#"method m() { y := @a("x") f(x) }"#,
        r#"method m() { y := (@a("x") f(x)) }"#,
    ] {
        let AssignRhs::Exp(e) = rhs(annotated) else {
            panic!("expected an expression");
        };
        assert!(matches!(&*e.kind, ExpKind::Call(_)));
        assert_eq!(e.annotations.0, [annotation("a", &["x"])]);
    }
}

/// Viper's syntax and nothing wider, so a file we accept still parses there:
/// the key directly after the `@`, and only non-empty strings as values.
#[test]
fn annotation_syntax_is_vipers() {
    let parse = |src| viper_parser::exp(src);
    assert!(parse(r#"@a.b$c_1("x") e"#).is_ok());
    assert!(parse(r#"@a ("x") e"#).is_ok());
    assert!(parse("@a() e").is_ok());
    assert!(parse(r#"@ a("x") e"#).is_err());
    assert!(parse("@a(1) e").is_err());
    assert!(parse("@a(x) e").is_err());
    assert!(parse(r#"@a("") e"#).is_err());
    assert!(parse(r#"@a("x",) e"#).is_err());
    assert!(parse("@a e").is_err());

    // The space is skipped, which leaves no value.
    assert!(parse(r#"@a(" ") e"#).is_err());

    let spaced = parse(r#"@a(" x y ", "z") e"#).unwrap();
    assert_eq!(spaced.annotations.0, [annotation("a", &["x y ", "z"])]);
}

/// Every annotation is kept where it was written, whatever its key: on each
/// kind of member, on a domain's functions and axioms, on an `adt`'s
/// constructors and on a statement.
#[test]
fn annotations_are_kept_on_members_and_statements() {
    let program = viper_parser::vpr_program(
        r#"
        @t("import") import "other.vpr"
        @t("define") define twice(x) (x + x)
        @t("field") field f: Int, g: Int
        @t("domain") domain D {
            @t("domain function") function d(x: Int): Int
            @t("axiom") @t("again") axiom a { d(0) == 0 }
        }
        @t("function") function h(): Int
        @t("predicate") predicate P()
        @t("adt") adt List { @t("constructor") Nil() Cons(head: Int) }
        @t("method") method m() {
            @t("statement") assert true
            assert true
        }
        "#,
    )
    .unwrap();
    // The values of every annotation on a node, in source order.
    let values = |a: &Annotations| -> String {
        let values = a.0.iter().flat_map(|a| a.values.iter().map(String::as_str));
        values.collect::<Vec<_>>().join(" ")
    };
    let seen: Vec<String> = program
        .0
        .iter()
        .map(|decl| match decl {
            Declaration::Import(i) => values(&i.annotations),
            Declaration::Define(d) => values(&d.annotations),
            Declaration::Field(f) => values(&f.annotations),
            Declaration::Domain(d) => values(&d.annotations),
            Declaration::DomainElement(e) => match &e.kind {
                DomainElementKind::Function(f) => values(&f.annotations),
                DomainElementKind::Axiom(a) => values(&a.annotations),
            },
            Declaration::Function(f) => values(&f.annotations),
            Declaration::Predicate(p) => values(&p.annotations),
            Declaration::Adt(a) => values(&a.annotations),
            Declaration::AdtConstructor(c) => values(&c.annotations),
            Declaration::Method(m) => {
                let body = &m.body.as_ref().unwrap().body;
                assert_eq!(values(&body[0].annotations), "statement");
                assert!(matches!(body[0].kind, StatementKind::Assert(_)));
                assert!(body[1].annotations.is_empty());
                assert!(matches!(body[1].kind, StatementKind::Assert(_)));
                values(&m.annotations)
            }
        })
        .collect();
    assert_eq!(
        seen,
        [
            "import",
            "define",
            // One for each field of the list.
            "field",
            "field",
            "domain",
            "domain function",
            "axiom again",
            "function",
            "predicate",
            "adt",
            "constructor",
            // `Cons` has none.
            "",
            "method"
        ]
    );
}

#[test]
fn an_error_says_what_is_expected() {
    let cases = [
        ("method m() { assert }", "expected an expression, found `}`"),
        (
            "method m() { x = 1 }",
            "expected a statement, an operator, `,`, `:=`, `;` or `}`, found `=`",
        ),
        (
            "method m() { assert (1 y) }",
            "expected an operator, `)` or `:`, found `y`",
        ),
        ("@name(x) method m()", "expected `)` or `\"`, found `x`"),
        (
            "method m() { assert 1 == 1",
            "expected a statement, an operator, `;` or `}`, found the end of the file",
        ),
    ];
    for (source, expected) in cases {
        assert_eq!(parse(source).unwrap_err().text, expected, "{source}");
    }
}
