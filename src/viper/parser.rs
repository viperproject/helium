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

        rule ident() -> Ident
            = quiet! { !reserved() n:$(start_char() char()*) { Ident::Raw(n.to_string())} }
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
            = quiet! { "@" key:$(annotation_ident()) _ "(" _ values:(annotation_value() ** comma()) _ ")"
                { Annotation { key: key.to_string(), values } } }
            / expected!("annotation")

        /// An annotation name is not an identifier, so it may be, or contain,
        /// reserved words (`@old("..")`).
        rule annotation_ident()
            = ['A'..='Z' | 'a'..='z' | '$' | '_'] ['0'..='9' | 'A'..='Z' | 'a'..='z' | '$' | '_' | '.']*

        rule annotation_value() -> String = "\"" _ s:$((!"\"" [_])+) "\"" { s.to_string() }

        /// The annotations before a member or a statement, possibly none.
        rule annotations() -> Annotations = anns:(a:annotation() _ { a })* { Annotations(anns) }

        /// The annotations before an expression atom.
        rule atom_annotations() -> Vec<Annotation> = (a:annotation() _ { a })+

        /// Types

        rule type_() -> Type
            =
              kw(<"Int">) { Type::Int }
            / kw(<"Bool">) { Type::Bool }
            / kw(<"Perm">) { Type::Real }
            / kw(<"Ref">) { Type::Ref }
            / kw(<"Rational">)   { Type::Real }
            / kw(<"Seq">) _ "[" _ ty:type_() _ "]" { Type::Seq(Box::new(ty)) }
            / kw(<"Set">) _ "[" _ ty:type_() _ "]" { Type::Set(Box::new(ty)) }
            / ty:map_type() { ty }
            / kw(<"Multiset">) _ "[" _ ty:type_() _ "]" { Type::Multiset(Box::new(ty)) }
            / type_constr()

        /// `Map[K, V]`.
        rule map_type() -> Type
            = kw(<"Map">) _ "[" _ k:type_() _ "," _ v:type_() _ "]" { Type::Map(Box::new(k), Box::new(v)) }

        /// A user type name, or a collection type with the wrong number of
        /// type arguments (`Seq`, `Set[Int, Int]`), which the typechecker
        /// rejects by name.
        rule type_name() -> Ident
            = ident()
            / n:$(kw(<"Seq">) / kw(<"Set">) / kw(<"Map">) / kw(<"Multiset">)) { Ident::Raw(n.to_string()) }

        rule type_constr() -> Type = nm:type_name() _ tys:("[" _ tys:(type_() ** comma()) _ "]" { tys })?
            {   let tys = tys.unwrap_or_default();
                Type::Domain(nm, tys)
            }

        rule formal_arg() -> IdnDeclTyped = idn:idndecl() _ ":" _ ty:type_() { IdnDeclTyped { idn, ty } }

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
            = kw(<"acc">) _ "(" _ loc:location() _ perm:("," _ e:exp() { e })? _ ")" {
                AccExp { loc, perm: perm.unwrap_or_else(ExpKind::write) }
            }

        /// A `fold`/`unfold` target: either `acc(P(args), perm)` or a bare
        /// predicate instance `P(args)` (full permission).
        rule fold_target() -> AccExp
            = e:acc_exp() { e }
            / loc:location() { AccExp { loc, perm: ExpKind::write() } }

        rule trigger() -> Trigger = "{" _ es:(exp() ** comma()) _ "}" { Trigger { exp: es } }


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
            = kw(<"Map">) _ ty:("[" _ k:type_() _ "," _ v:type_() _ "]" { Type::Map(Box::new(k), Box::new(v)) })?
                _ "(" _ es:(map_entry() ** comma()) _ ")"
                { ExpKind::MapLit(ty, es) }

        rule map_entry() -> MapEntry = key:exp() _ ":=" _ value:exp() { MapEntry { key, value } }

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

        // rule set_constructor_exp() -> ExpKind
        //     = "Set" _ "[" _ ty:type_() _ "]" _ "(" _ ")" { ExpKind::Ascribe(Box::new(ExpKind::Call(Call { kind: None, name: Ident::set(), args: Vec::new() })), Type::Domain(Ident::set(), vec![ty])) }
        //     / "Set" _ "(" _ es:(exp() ** comma()) _ ")" { ExpKind::Call(Call { kind: None, name: Ident::set(), args: es }) }
        //     / "Multiset" _ "[" _ ty:type_() _ "]" _ "(" _ ")"{ ExpKind::Ascribe(Box::new(ExpKind::Call(Call { kind: None, name: Ident::multiset(), args: Vec::new() })), Type::Domain(Ident::multiset(), vec![ty])) }
        //     / "Multiset" _ "(" _ es:(exp() ** comma()) _ ")" { ExpKind::Call(Call { kind: None, name: Ident::multiset(), args: es }) }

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
            // / "[" _ i:ident() _ "]" _ "(" _ e:exp() _ ")" { ExpKind::At(i, Box::new(e)) }
            / kw(<"lhs">) _ "(" _ exp() _ ")" { ExpKind::Unsupported("lhs") }
            / kw(<"none">) { ExpKind::Const(ConstKind::Real(num::BigInt::from(0).into())) }
            / kw(<"write">) { ExpKind::Const(ConstKind::Real(num::BigInt::from(1).into())) }
            / kw(<"epsilon">) { ExpKind::Const(ConstKind::Epsilon) }
            / kw(<"wildcard">) { ExpKind::Const(ConstKind::Wildcard) }
            / kw(<"perm">) _ "(" _ l:exp() _ ")" { ExpKind::UnOp(UnOp::Perm, l) }
            / "[" _ e:exp() _ "," _ f:exp() _ "]" { ExpKind::BinOp(BinOp::InhaleExhale, e, f)}

            / kw(<"unfolding">) _ acc:fold_target() _ kw(<"in">) _ e:exp() { ExpKind::HeapUpdate(HeapUpdateOp::Unfold, acc, e) }
            / kw(<"folding">) _ fold_target() _ kw(<"in">) _ exp() { ExpKind::Unsupported("folding") }
            / kw(<"applying">) _ "(" _ exp() _ ")" _ kw(<"in">) _ exp() { ExpKind::Unsupported("applying") }
            / kw(<"asserting">) _ "(" _ exp() _ ")" _ kw(<"in">) _ exp() { ExpKind::Unsupported("asserting") }
            / kw(<"packaging">) _ "(" _ exp() _ ")" _ kw(<"in">) _ exp() { ExpKind::Unsupported("packaging") }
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
            / func_app()
            / i:ident() { ExpKind::Ident(i) }



        /// The state an `old[..]` reads: a label, or `lhs` inside a magic wand.
        rule old_label() -> Ident
            = ident()
            / n:$(kw(<"lhs">)) { Ident::Raw(n.to_string()) }

        rule full_exp() -> Exp = precedence! {
            x:@ z:(_ "?" _ z:exp() _ ":" _ {z}) y:(@) { Exp::unknown(ExpKind::Ternary(x, z, y)) }
            --
            x:@ (_ "<==>" _) y:(@) { Exp::unknown(ExpKind::BinOp(BinOp::Iff, x, y)) }
            --
            x:@ (_ "==>" _) y:(@) { Exp::unknown(ExpKind::BinOp(BinOp::Implies, x, y)) }
            --
            x:@ (_ "--*" _) y:(@) { Exp::unknown(ExpKind::MagicWand(x, y)) }
            --
            x:@ (_ "||" _) y:(@) { Exp::unknown(ExpKind::BinOp(BinOp::Or, x, y)) }
            --
            x:@ (_ "&&" _) y:(@) { Exp::unknown(ExpKind::BinOp(BinOp::And, x, y)) }
            --
            x:@ (_ "!=" _) y:(@) { Exp::unknown(ExpKind::BinOp(BinOp::Neq, x, y)) }
            x:@ (_ "==" _) y:(@) { Exp::unknown(ExpKind::BinOp(BinOp::Eq, x, y)) }
            --
            e:comparison_exp() { e }
        }

        /// One operand, or several with a comparison between neighbours. Its own
        /// rule because parentheses add no node: from the operands alone,
        /// `(a < b) < c`, which compares a boolean, would look like the chain
        /// `a < b < c`.
        rule comparison_exp() -> Exp
            = first:sum_exp() rest:(_ op:comparison_op() _ operand:sum_exp() { (op, operand) })*
                { comparison_chain(first, rest) }

        rule comparison_op() -> BinOp
            = "<=" { BinOp::Le }
            / ">=" { BinOp::Ge }
            / ">" { BinOp::Gt }
            / "<" { BinOp::Lt }
            / kw(<"in">) { BinOp::In }

        /// The operators that bind tighter than a comparison.
        rule sum_exp() -> Exp = precedence! {
            x:(@) (_ "-" _) y:@ { Exp::unknown(ExpKind::BinOp(BinOp::Minus, x, y)) }
            x:(@) (_ "+" _) y:@ { Exp::unknown(ExpKind::BinOp(BinOp::Plus, x, y)) }
            x:(@) (_ "++" _) y:@ { Exp::unknown(ExpKind::BinOp(BinOp::Concat, x, y)) }
            x:(@) (_ kw(<"union">) _) y:@ { Exp::unknown(ExpKind::BinOp(BinOp::Union, x, y)) }
            x:(@) (_ kw(<"setminus">) _) y:@ { Exp::unknown(ExpKind::BinOp(BinOp::SetMinus, x, y)) }
            x:(@) (_ kw(<"intersection">) _) y:@ { Exp::unknown(ExpKind::BinOp(BinOp::Intersection, x, y)) }
            x:(@) (_ kw(<"subset">) _) y:@ { Exp::unknown(ExpKind::BinOp(BinOp::Subset, x, y)) }
            --
            x:(@) (_ "*" _) y:@ { Exp::unknown(ExpKind::BinOp(BinOp::Mult, x, y)) }
            x:(@) (_ "/" _) y:@ { Exp::unknown(ExpKind::BinOp(BinOp::Div, x, y)) }
            x:(@) (_ "\\" _) y:@ { Exp::unknown(ExpKind::BinOp(BinOp::IntDiv, x, y)) }
            x:(@) (_ "%" _) y:@ { Exp::unknown(ExpKind::BinOp(BinOp::Mod, x, y)) }
            "-" _ x:@ { Exp::unknown(ExpKind::UnOp(UnOp::Neg, x)) }
            "!" _ x:@ { Exp::unknown(ExpKind::UnOp(UnOp::Not, x)) }
            // Viper's atoms include a negation, so an annotation before one is
            // on the negation: `@a("x") !e.f` annotates `!e.f`.
            anns:atom_annotations() op:("-" { UnOp::Neg } / "!" { UnOp::Not }) _ x:@ {
                Exp { annotations: Annotations(anns), ..Exp::unknown(ExpKind::UnOp(op, x)) }
            }
            --
            x:@ i:(_ "." i:ident() {i}) { Exp::unknown(ExpKind::Field(x, i)) }
            x:@ _ "[" _ s:seq_op() _ "]" _  { Exp::unknown(ExpKind::Index(x, s)) }
            --
            // An annotation is on the atom that follows it, as in Viper:
            // `@a("x") e.f` annotates `e`. Parentheses add no node, so
            // `@a("x") (@b("y") e)` leaves both on `e`, the outer one first.
            anns:atom_annotations() x:@ {
                let mut x = x;
                x.annotations.0.splice(0..0, anns);
                x
            }
            --
            a:atom_exp() { a }
        }

        /// An atom as an expression. One in parentheses keeps what was written
        /// inside them, annotations included.
        rule atom_exp() -> Exp
            = "(" _ e:exp() _ ty:(":" _ ty:type_() { ty })? _ ")" { match ty {
                Some(ty) => Exp::unknown(ExpKind::Ascribe(e, ty)),
                None => e
                }
            }
            / a:atom() { Exp::unknown(a) }

        pub(super) rule exp() -> Exp = full_exp()

        rule suffix_exp() -> Exp = anns:annotations() a:atom_exp() _ suff:(("." id:ident() { Ok(id) } / "[" _ e:exp() _ "]" { Err(e) }) ** _)
            {
                let mut res = a;
                res.annotations.0.splice(0..0, anns.0);
                for s in suff {
                    res = Exp::unknown(match s {
                        Ok(id) => ExpKind::Field(res, id),
                        Err(e) => ExpKind::Index(res, IndexOp::Index(e))
                    });
                }
                res
            }

        rule seq_op() -> IndexOp
            = ".." _ e:exp() { IndexOp::UpperBound(e) }
            / e:exp() _ ".." _ f:exp()? { match f {
                Some(f) => IndexOp::Range(e, f),
                None => IndexOp::LowerBound(e)
            } }
            / e:exp() _ ":=" _ f:exp() { IndexOp::Assign(e, f) }
            / e:exp() { IndexOp::Index(e) }

        /// Statements

        rule block() -> StmtBlock = "{" _ s:(s:annotated_statement() opt_semi() { s})* "}" { Block(s) }

        rule annotated_statement() -> Statement = annotations:annotations() kind:statement() {
            Statement { kind, annotations }
        }

        rule block_exp() -> ExpBlock = "{" _ e:exp() _ "}" { Block(e) }

        rule statement() -> StatementKind
            = kw(<"assert">) _ e:exp() { StatementKind::Assert(e)}
            / kw(<"refute">) _ e:exp() { StatementKind::Refute(e)}
            / kw(<"assume">) _ e:exp() { StatementKind::Assume(e)}
            / kw(<"inhale">) _ e:exp() { StatementKind::Inhale(e)}
            / kw(<"exhale">) _ e:exp() { StatementKind::Exhale(e)}
            / kw(<"fold">) _ e:fold_target() { StatementKind::Fold(e)}
            / kw(<"unfold">) _ e:fold_target() { StatementKind::Unfold(e)}
            / kw(<"goto">) _ id:ident() { StatementKind::Goto(id)}
            / kw(<"label">) _ id:idndecl() _ invs:(invariant() ** _) { StatementKind::Label(id, invs)}
            / kw(<"var">) _ args:(formal_arg() ** comma()) _ e:(":=" _ e:assign_rhs() {e})? { StatementKind::Var(args, e)}
            / while_statement()
            / if_statement()
            // Statements we do not implement. Each is parsed into an
            // `Unsupported` marker so the declaration containing it is reported
            // by name and the rest of the file still verifies.
            / kw(<"package">) _ exp() _ block()? { StatementKind::Unsupported("package") }
            / kw(<"apply">) _ exp() { StatementKind::Unsupported("apply") }
            / kw(<"quasihavocall">) _ (formal_arg() ++ comma()) _ "::" _ exp() { StatementKind::Unsupported("quasihavocall") }
            / kw(<"quasihavoc">) _ exp() { StatementKind::Unsupported("quasihavoc") }
            / kw(<"fresh">) _ (ident() ++ comma()) { StatementKind::Unsupported("fresh") }
            / constraining_block() { StatementKind::Unsupported("constraining") }
            / define() { StatementKind::Unsupported("local define") }
            // `a, b := e1, e2`: Viper binds several targets only from a method
            // call, so this is reported as unsupported rather than as a parse
            // error that names the comma.
            / multi_assign_stmt()
            / assign_stmt()
            / b:block() { StatementKind::Block(b) }


        rule semi() = _ ";" _
        rule opt_semi() = _ ";"? _

        rule semied<R>(r: rule<R>) -> R  = r:r() opt_semi() { r }
        rule tupled<R>(r: rule<R>) -> Vec<R> = "(" _ res:(r() ** comma()) _ ")" { res }
        rule bracketed<R>(r: rule<R>) -> Vec<R> = "[" _ res:(r() ** comma()) _ "]" { res }
        rule braced<R>(r: rule<R>) -> Vec<R> = "{" _ res:(r() ** comma()) _ "}" { res }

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

        rule while_spec_item() -> Result<Invariant, Decreases> = i:invariant() { Ok(i) } / d:decreases_raw() { Err(d) }

        rule invariant() -> Invariant = kw(<"invariant">) _ e:exp() { Invariant(e) }

        rule if_statement() -> StatementKind = kw(<"if">) _ "(" _ cond:exp() _ ")" _ then:block() _ elsifs:(elsif_block()** _) _ else_:(kw(<"else">) _ else_:block() { else_})? {
            let mut elsifs = [(cond, then)].into_iter().chain(elsifs).rev();
            let (cond, then) = elsifs.next().unwrap();
            elsifs.fold(StatementKind::If(cond, then, else_), |kind, (cond, then)| {
                let nested = Statement { kind, annotations: Default::default() };
                StatementKind::If(cond, then, Some(Block(vec![nested])))
            })
        }

        rule elsif_block() -> (Exp, StmtBlock) =
            kw(<"elseif">) _ "(" _ exp:exp() _ ")" _ block:block() { (exp, block)}

        rule multi_assign_stmt() -> StatementKind =
            (assign_target() ++ comma()) _ ":=" _ e:(exp() ++ comma())
            {? if e.len() > 1 {
                Ok(StatementKind::Unsupported("multi-target assignment from an expression"))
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

        rule assign_rhs() -> AssignRhs =
              kw(<"new">) _ "(" _ "*" _ ")" { AssignRhs::New(StarOrNames::Star) }
            / kw(<"new">) _ "(" _ args:(ident() ** comma()) _ ")" { AssignRhs::New(StarOrNames::Names(args))}
            // An annotated call is an expression, as in Viper: only a bare call
            // may be a method's.
            / e:exp() { match *e.kind {
                ExpKind::Call(Call { name, args, .. }) if e.annotations.is_empty() => AssignRhs::Call(Call { kind: None, name, args }),
                _ => AssignRhs::Exp(e)
            }}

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

        rule import() -> Import = annotations:annotations() kw(<"import">) _ r:("<" _ r:relative_path() _ ">" { (r, false) } / "\"" _ r:relative_path() _ "\"" { (r, true) })
            { Import { path: r.0, local: r.1, annotations } }

        rule define() -> Define = annotations:annotations() kw(<"define">) _ nm:idndecl() _ ids:(tupled(<idndecl()>))? _ body:expression_or_block()
            { Define { name: nm, args: ids.unwrap_or_default(), body, annotations } }

        rule multi_decl() -> Vec<Declaration> =
            domain() / field() / adt()

        rule domain_params() -> Vec<IdnDecl> = params:(bracketed(<idndecl()>))? { params.unwrap_or_default() }

        rule domain() -> Vec<Declaration> =
            annotations:annotations()
            kw(<"domain">) _
            name:idndecl() _
            params:domain_params() _
            interp:domain_interpretation()? _
            "{" _ elements:(domain_element() ** _) _ "}"
        {
            [Declaration::Domain(Domain { name: name.clone(), params, interpretation: interp.unwrap_or_default(), annotations })].into_iter().chain(
                elements.into_iter().map(|kind| Declaration::DomainElement(DomainElement { domain: name.0.clone(), kind }))
            ).collect()
        }

        rule domain_interpretation() -> Vec<(Ident, String)> = kw(<"interpretation">) _ rs:tupled(<interpretation_elt()>) { rs }

        rule interpretation_elt() -> (Ident, String) = i:ident() _ ":" _ s:string_lit() { (i, s)}

        rule domain_element() -> DomainElementKind = f:domain_function() { DomainElementKind::Function(f)} / a:axiom() { DomainElementKind::Axiom(a) }

        rule domain_function() -> DomainFunction = annotations:annotations() u:kw(<"unique">)? _ sig:domain_function_signature() _ interp:func_interpretation()?
            { DomainFunction { unique: u.is_some(), signature: sig, interpretation: interp, annotations } }

        rule domain_function_signature() -> Signature = kw(<"function">) _ id:idndecl() _ "(" _ args:(decl_formal_arg() ** comma()) _ ")" _ ":" _ ret:type_()
            { Signature { name: id, args, ret: vec!(ArgOrType::Type(ret)) } }

        rule func_interpretation() -> String = kw(<"interpretation">) _ s:string_lit() { s }

        // The annotations before a `field` list are on each of its fields.
        rule field() -> Vec<Declaration> = annotations:annotations() kw(<"field">) _ fields:(formal_arg() ++ comma())
            { fields.into_iter().map(|f| Declaration::Field(Field(f, annotations.clone()))).collect() }

        rule function() -> Function = annotations:annotations() sig:function_signature() _ cont:contract()  _ body:block_exp()?
            { Function { signature: sig, contract: cont, body, annotations } }

        rule function_signature() -> Signature = kw(<"function">) _ id:idndecl() _ "(" _ args:(decl_named_formal_arg() ** comma()) _ ")" _ ":" _ ret:type_()
            { Signature { name: id, args, ret: vec!(ArgOrType::Type(ret)) } }

        rule predicate() -> Predicate = annotations:annotations() kw(<"predicate">) _ id:idndecl() _ args:tupled(<decl_named_formal_arg()>) _ exp:block_exp()?
            { Predicate { signature: Signature { name: id, args, ret: Vec::new() }, body: exp, annotations } }

        rule formal_returns()  -> Vec<ArgOrType> = kw(<"returns">) _ rets:tupled(<decl_named_formal_arg()>) { rets }

        rule method() -> Method = annotations:annotations() kw(<"method">) _ id:idndecl() _ args:tupled(<decl_named_formal_arg()>) _ ret:formal_returns()? _ cont:contract() _ body:block()?
            { Method { signature: Signature { name: id, args, ret: ret.unwrap_or_default() }, contract: cont, body, annotations } }

        rule adt() -> Vec<Declaration> = annotations:annotations() kw(<"adt">) _ name:idndecl() _ params:domain_params() _ vars:adt_variants() _ derives:derives()?
            {
                let variants = vars.iter().map(|v| Variant { name: v.signature.name.clone(), fields: v.signature.args.clone() }).collect();
                let adt = Adt { name: name.clone(), params, variants, derives: derives.map(|s| vec![s]).unwrap_or_default(), annotations };
                let identity = adt.identity();
                [Declaration::Adt(adt)].into_iter().chain(vars.into_iter().map(|mut v| { v.signature.ret = vec![ArgOrType::Type(identity.clone())]; Declaration::AdtConstructor(v) })).collect()
            }

        rule adt_variant() -> AdtConstructor = annotations:annotations() name:idndecl() _ fields:tupled(<formal_arg()>) _
                { AdtConstructor { signature: Signature { name, args: fields.into_iter().map(ArgOrType::Arg).collect(), ret: vec![] }, annotations } }

        rule adt_variants() -> Vec<AdtConstructor> = "{" _ vars:adt_variant()* _ "}" { vars }

        rule derives() -> String = kw(<"derives">) _ "{" _ str:$((!"}" [_])*) _ "}" { str.to_string() }

        rule relative_path() -> String = s:$(['~' | '.']? (['/']? ['.' | 'A'..='Z' | 'a'..='z' | '0'..='9' | '_' | '\\' | '-' | ' '])+) { s.to_string() }

        rule string_lit() -> String = str:$("\"" _ (!"\"" [_])* _ "\"") { str.to_string() }

        rule axiom() -> Axiom = annotations:annotations() kw(<"axiom">) _ name :idndecl()? _ exp:block_exp()
            { Axiom { name, exp, annotations } }

        rule precondition() -> Exp = kw(<"requires">) _ e:exp() { e }

        rule postcondition() -> Exp = kw(<"ensures">) _ e:exp() { e }

        rule decreases_raw() -> Decreases = kw(<"decreases">) _ d:decreases_kind()? _ e:(kw(<"if">) _ e:exp() { e })? { Decreases { kind: d, guard: e } }

        rule decreases_kind() -> DecreasesKind = "*" { DecreasesKind::Star } / "_" { DecreasesKind::Underscore } / e:(exp() ** comma()) { DecreasesKind::Exp(e) }

        rule contract() -> Contract =
            pres:(p:(e:precondition() { Ok(e) } / d:decreases_raw() { Err(d) }) opt_semi() {p})*
            _ posts:(p:(e:postcondition() { Ok(e) } / d:decreases_raw() { Err(d) }) opt_semi() {p})*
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

/// `a < b <= c` as Viper reads it: `a < b && b <= c`, the conjunctions nested
/// to the left. Every operand but the first and last occurs twice.
fn comparison_chain(first: Exp, rest: Vec<(BinOp, Exp)>) -> Exp {
    let compare = |op, lhs, rhs| Exp::unknown(ExpKind::BinOp(op, lhs, rhs));
    let mut rest = rest.into_iter();
    let Some((op, mut last)) = rest.next() else {
        return first;
    };
    let mut chain = compare(op, first, last.clone());
    for (op, operand) in rest {
        let link = compare(op, last, operand.clone());
        chain = Exp::unknown(ExpKind::BinOp(BinOp::And, chain, link));
        last = operand;
    }
    chain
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
        assert_eq!(
            parse(name),
            ExpKind::Ident(Ident::Raw(name.to_string())),
            "{name}"
        );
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
        let no_measure = match &h.contract.decreases[0].kind {
            None => true,
            Some(DecreasesKind::Exp(es)) => es.is_empty(),
            Some(_) => false,
        };
        assert!(no_measure, "{next}");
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
    assert!(body.contains("Unsupported(\"local define\")"), "{body}");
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
    let label = |name: &str| Some(Ident::Raw(name.to_string()));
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
        ExpKind::HeapUpdate(HeapUpdateOp::Unfold, ..)
    ));
    assert_eq!(
        parse("applying (true --* true) in true"),
        ExpKind::Unsupported("applying")
    );
    assert_eq!(
        parse("asserting (x > 0) in x"),
        ExpKind::Unsupported("asserting")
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
        Exp::unknown(ExpKind::UnOp(
            UnOp::Not,
            Exp::unknown(ExpKind::Field(
                Exp::unknown(ExpKind::Ident(Ident::Raw("r".to_string()))),
                Ident::Raw("b".to_string())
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
fn raw_ident(name: &str) -> Exp {
    Exp::unknown(ExpKind::Ident(Ident::Raw(name.to_string())))
}

#[cfg(test)]
fn int_lit(n: i64) -> Exp {
    Exp::unknown(ExpKind::Const(ConstKind::Int(n.into())))
}

#[test]
fn seq_literals() {
    let parse = |src| *viper_parser::exp(src).unwrap().kind;
    assert_eq!(
        parse("Seq[Int]()"),
        ExpKind::SeqLit(Some(Type::Int), vec![])
    );
    assert_eq!(parse("Seq()"), ExpKind::SeqLit(None, vec![]));
    assert_eq!(
        parse("Seq(1, x)"),
        ExpKind::SeqLit(None, vec![int_lit(1), raw_ident("x")])
    );
    assert_eq!(
        parse("Seq[Seq[Bool]](s)"),
        ExpKind::SeqLit(Some(Type::Seq(Box::new(Type::Bool))), vec![raw_ident("s")])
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
        ExpKind::SetLit(Some(Type::Int), vec![])
    );
    assert_eq!(parse("Set()"), ExpKind::SetLit(None, vec![]));
    assert_eq!(
        parse("Set(1, x)"),
        ExpKind::SetLit(None, vec![int_lit(1), raw_ident("x")])
    );
    assert_eq!(
        parse("Set[Seq[Bool]](s)"),
        ExpKind::SetLit(Some(Type::Seq(Box::new(Type::Bool))), vec![raw_ident("s")])
    );
    assert!(matches!(parse("Settings(1)"), ExpKind::Call(_)));
    assert_eq!(
        parse("Set[Set[Int]]()"),
        ExpKind::SetLit(Some(Type::Set(Box::new(Type::Int))), vec![])
    );
}

#[test]
fn multiset_literals_and_types() {
    let parse = |src| *viper_parser::exp(src).unwrap().kind;
    assert_eq!(
        parse("Multiset[Int]()"),
        ExpKind::MultisetLit(Some(Type::Int), vec![])
    );
    assert_eq!(parse("Multiset()"), ExpKind::MultisetLit(None, vec![]));
    assert_eq!(
        parse("Multiset(1, x, 1)"),
        ExpKind::MultisetLit(None, vec![int_lit(1), raw_ident("x"), int_lit(1)])
    );
    assert_eq!(
        parse("Multiset[Multiset[Int]]()"),
        ExpKind::MultisetLit(Some(Type::Multiset(Box::new(Type::Int))), vec![])
    );
    assert!(matches!(parse("Multisets(1)"), ExpKind::Call(_)));
    // A written `Multiset[T]` type, in a binder.
    let ExpKind::Quantifier(_, vars, ..) = parse("forall m: Multiset[Ref] :: true") else {
        panic!("expected a quantifier");
    };
    assert_eq!(vars[0].ty, Type::Multiset(Box::new(Type::Ref)));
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
    let map = |k, v| Type::Map(Box::new(k), Box::new(v));
    let entry = |key, value| MapEntry { key, value };
    assert_eq!(
        parse("Map[Int, Bool]()"),
        ExpKind::MapLit(Some(map(Type::Int, Type::Bool)), vec![])
    );
    assert_eq!(parse("Map()"), ExpKind::MapLit(None, vec![]));
    assert_eq!(
        parse("Map(1 := x, 2 := true)"),
        ExpKind::MapLit(
            None,
            vec![
                entry(int_lit(1), raw_ident("x")),
                entry(
                    int_lit(2),
                    Exp::unknown(ExpKind::Const(ConstKind::Bool(true)))
                ),
            ]
        )
    );
    assert_eq!(
        parse("Map[Seq[Int], Map[Int, Int]]()"),
        ExpKind::MapLit(
            Some(map(
                Type::Seq(Box::new(Type::Int)),
                map(Type::Int, Type::Int)
            )),
            vec![]
        )
    );
    assert!(matches!(parse("Mapping(1)"), ExpKind::Call(_)));
    // A written `Map[K, V]` type, in a binder.
    let ExpKind::Quantifier(_, vars, ..) = parse("forall m: Map[Ref, Int] :: true") else {
        panic!("expected a quantifier");
    };
    assert_eq!(vars[0].ty, map(Type::Ref, Type::Int));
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
    let StatementKind::Assign(targets, _) = &m.body.as_ref().unwrap().0[0].kind else {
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

/// A call that is all of an assignment's right-hand side is a method call
/// until it is resolved, and a method call has nowhere to keep annotations. An
/// annotated one is an expression, as in Viper.
#[test]
fn an_annotated_call_is_an_expression() {
    let rhs = |src| {
        let program = viper_parser::vpr_program(src).unwrap();
        let Declaration::Method(m) = &program.0[0] else {
            panic!("expected a method");
        };
        match &m.body.as_ref().unwrap().0[0].kind {
            StatementKind::Assign(_, rhs) => rhs.clone(),
            other => panic!("expected an assignment, got {other:?}"),
        }
    };
    assert!(matches!(
        rhs("method m() { y := f(x) }"),
        AssignRhs::Call(_)
    ));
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
            Declaration::Field(f) => values(&f.1),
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
                let body = &m.body.as_ref().unwrap().0;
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
