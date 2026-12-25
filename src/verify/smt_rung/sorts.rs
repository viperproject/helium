//! Helium's types as sorts and datatypes.

use crate::verify::context::VerifyContext;
use crate::verify::smt::{ConstructorDec, DatatypeDec, Declaration, Sort};
use crate::vmir::Type;
use crate::vmir::visit::VmirVisitable;
use crate::{HashMap, vmir};
use std::borrow::Cow;

pub(super) fn sort(ctxt: &mut VerifyContext, ty: &Type) -> Sort {
    if let Some(s) = ctxt.smt.sorts.get(ty) {
        return s.clone();
    }
    // Copy the `&'a` references out, so what they point to is not borrowed
    // through `ctxt` while `ctxt` is passed on mutably.
    let (decls, interner) = (ctxt.decls, ctxt.interner);
    let sort = match ty {
        Type::Int => Sort::Int,
        Type::Bool => Sort::Bool,
        Type::Real => Sort::Real,
        Type::Ref => ctxt.smt.uninterpreted_sort("Ref".into()),
        Type::Domain(id, args) => match &decls[*id] {
            vmir::Declaration::Domain(d) => {
                // A generic domain is one sort per instantiation: `Box<Int>` and
                // `Box<Bool>` must not collapse onto a single sort.
                // Not `type_args`, which puts no space after a comma: a changed name can
                // cost a proof that is near the solver's limit.
                let args = if args.is_empty() {
                    String::new()
                } else {
                    let each: Vec<String> = args.iter().map(|a| a.to_string()).collect();
                    format!("<{}>", each.join(", "))
                };
                let name = format!("dom@{}{args}", interner.resolve(&d.name));
                ctxt.smt.uninterpreted_sort(name)
            }
            vmir::Declaration::Adt(_) => Sort::Named(datatype(ctxt, ty).name.clone()),
            _ => unreachable!("Type::Domain must name a domain or an ADT"),
        },
        Type::Snap(_) | Type::Option(_) => Sort::Named(datatype(ctxt, ty).name.clone()),
        // `addr@[g] T` (translation.typ). The bound is not part of the name: the
        // group already fixes it (fields are 1/1, predicates unbounded).
        Type::Addr { group, value, .. } => {
            let name = format!("addr@[{}] {value}", ctxt.groups.resolve(group));
            ctxt.smt.uninterpreted_sort(name)
        }
        Type::Generic(_) => unreachable!("generics are currently not supported"),
        // Uninterpreted, as are its operations (see `coll_apply`).
        Type::Coll(..) => ctxt.smt.uninterpreted_sort(ty.to_string()),
        Type::ValueMap(t) => ctxt.smt.uninterpreted_sort(format!("vmap@[{t}]")),
        Type::Locations(t) => ctxt.smt.uninterpreted_sort(format!("locs@[{t}]")),
        Type::Reads => ctxt.smt.uninterpreted_sort("reads@".to_string()),
    };
    ctxt.smt.sorts.insert(ty.clone(), sort.clone());
    sort
}

/// The type arguments in the solver's name for an instance of a function, a datatype
/// or a quantifier, `<Int,Bool>`; empty without any.
pub(super) fn type_args(tys: &[Type]) -> String {
    if tys.is_empty() {
        return String::new();
    }
    let tys: Vec<String> = tys.iter().map(Type::to_string).collect();
    format!("<{}>", tys.join(","))
}

/// The datatype for `ty`, declared on first use. Its constructors and fields
/// are in the order of the type's variants.
pub(super) fn datatype<'c>(ctxt: &'c mut VerifyContext, ty: &Type) -> &'c DatatypeDec {
    if !ctxt.smt.adts.contains_key(ty) {
        declare_datatypes(ctxt, ty);
    }
    &ctxt.smt.adts[ty]
}

/// A datatype's declaration over Helium's types: its name and, per
/// constructor, its name and its `(accessor name, field type)`s.
struct DatatypeShape {
    name: String,
    variants: Vec<(String, Vec<(String, Type)>)>,
}

/// Helium's own option type: the one name behind `adt@` that is not from the program or its translation.
const OPTION: &str = "Option";

/// The shape of `ty` if it is a datatype (an ADT, a snapshot, or `Option`);
/// `None` for every other sort.
fn datatype_shape(ctxt: &VerifyContext, ty: &Type) -> Option<DatatypeShape> {
    let interner = ctxt.interner;
    let (adt, args): (Cow<vmir::Adt>, &[Type]) = match ty {
        Type::Option(inner) => {
            let name = format!("adt@{OPTION}<{inner}>");
            return Some(DatatypeShape {
                variants: vec![
                    (
                        format!("{name}.Some"),
                        vec![(format!("{name}.Some.0"), (**inner).clone())],
                    ),
                    (format!("{name}.None"), vec![]),
                ],
                name,
            });
        }
        Type::Domain(id, args) => match &ctxt.decls[*id] {
            vmir::Declaration::Adt(a) => (Cow::Borrowed(a), &args[..]),
            _ => return None,
        },
        Type::Snap(id) => match &ctxt.decls[*id] {
            vmir::Declaration::Resource(r) => (
                Cow::Owned(r.derive_snapshot().expect("adt of resource")),
                &[],
            ),
            _ => unreachable!("snapshot can only be taken from resources."),
        },
        _ => return None,
    };
    let name = interner.resolve(&adt.name);
    // The program's own `Option` is another type than Helium's. No name in Viper has an `@`.
    let mark = if name == OPTION { "@" } else { "" };
    let name = format!("adt@{name}{mark}{}", type_args(args));
    let mut variants = Vec::new();
    for (v, variant) in adt.variants.iter().enumerate() {
        let ctor = match variant.name {
            Some(n) => format!("{name}.{}", interner.resolve(&n)),
            None => format!("{name}#{v}"),
        };
        let fields = variant
            .field_types
            .iter()
            .enumerate()
            .map(|(i, field)| (format!("{ctor}.{i}"), field.subst_generics(args)))
            .collect();
        variants.push((ctor, fields));
    }
    Some(DatatypeShape { name, variants })
}

/// Declare `root` together with every not-yet-declared datatype reachable from
/// it through constructor fields, in one `declare-datatypes`. Inside the
/// group a field refers to another member by name, so recursion through another
/// datatype (a snapshot holding `Option` of itself, mutually recursive ADTs)
/// never needs a sort that does not exist yet.
fn declare_datatypes(ctxt: &mut VerifyContext, root: &Type) {
    let mut group: HashMap<Type, DatatypeShape> = HashMap::default();
    let mut pending = vec![root.clone()];
    while let Some(ty) = pending.pop() {
        if group.contains_key(&ty) || ctxt.smt.adts.contains_key(&ty) {
            continue;
        }
        let Some(shape) = datatype_shape(ctxt, &ty) else {
            continue;
        };
        for (_, fields) in &shape.variants {
            pending.extend(fields.iter().map(|(_, field)| field.clone()));
        }
        group.insert(ty, shape);
    }

    // A field outside the group is not a datatype or is already declared, so
    // `sort` on it never comes back here.
    let mut datatypes = Vec::with_capacity(group.len());
    for shape in group.values() {
        let mut constructors = Vec::with_capacity(shape.variants.len());
        for (ctor, fields) in &shape.variants {
            let mut selectors = Vec::with_capacity(fields.len());
            for (selector, field) in fields {
                let sort = match group.get(field) {
                    Some(member) => Sort::named(member.name.as_str()),
                    None => sort(ctxt, field),
                };
                selectors.push((selector.as_str(), sort));
            }
            constructors.push(ConstructorDec::new(ctor.as_str(), selectors));
        }
        datatypes.push(DatatypeDec::new(shape.name.as_str(), constructors));
    }
    ctxt.smt
        .solver
        .get()
        .declare(&Declaration::Datatypes(datatypes.clone()));
    ctxt.smt.adts.extend(group.into_keys().zip(datatypes));
}
