//! Which ADTs Helium accepts (`docs/viper-semantics.md`): those that have a finite value and do
//! not contain themselves at ever larger types.
//!
//! The values of an ADT are finite, as in Z3, which is told an ADT as one of its datatypes. So
//! `adt Stream { More(head: Int, tail: Stream) }` has no value, and Z3 takes no datatype
//! without one. And Z3 has to be told a datatype together with the types of its fields. `P`
//! with a field of type `P[P[T]]` needs `P[P[Int]]` for `P[Int]`, then `P[P[P[Int]]]`, and
//! so on.
//!
//! Only a field that is itself of an ADT counts. Values of all other types are there without
//! one of an ADT, for example an empty sequence, and Z3 can be told their types alone.

use std::iter::zip;

use crate::dhash::{HashMap, HashSet};
use crate::viper::interner::Interner;
use crate::viper::typed::{Adt, BuiltinCollection, Ident, Type};
use lasso::Spur;
use petgraph::algo::tarjan_scc;
use petgraph::graphmap::DiGraphMap;

use super::TypeError;
use super::error::type_name;

/// The ADTs among `adts` that Helium refuses.
pub(super) fn check_adts<'a>(
    adts: impl Iterator<Item = &'a Adt>,
    interner: &Interner,
) -> Vec<(String, TypeError)> {
    let mut adts = Adts(adts.map(|adt| (adt.name.0, adt)).collect());
    let mut errors = Vec::new();
    for (name, (owner, field)) in adts.uses().growing() {
        let adt = interner.resolve(&name).to_string();
        let error = TypeError::GrowingAdt {
            adt: adt.clone(),
            owner: interner.resolve(&owner).to_string(),
            field: type_name(field, interner),
        };
        errors.push((adt, error));
        adts.0.remove(&name);
    }
    for (name, (constructor, field)) in adts.take_without_value() {
        let adt = interner.resolve(&name).to_string();
        let error = TypeError::AdtWithoutValue {
            adt: adt.clone(),
            constructor: interner.resolve(&constructor).to_string(),
            field: type_name(field, interner),
        };
        errors.push((adt, error));
    }
    errors
}

struct Adts<'a>(HashMap<Spur, &'a Adt>);

impl<'a> Adts<'a> {
    /// Take out the ADTs without a finite value, each with its first constructor and the type of
    /// a field of that which has none either. None of the ADTs is a growing one.
    ///
    /// One group of ADTs that mention each other after the other, each behind those that it
    /// mentions. One that mentions an ADT that is out has a value here if it has one without
    /// that. It is skipped in any case.
    fn take_without_value(&mut self) -> Vec<(Spur, (Spur, &'a Type))> {
        let mut mentions = DiGraphMap::new();
        for (name, adt) in &self.0 {
            mentions.add_node(*name);
            for field in adt.variants.iter().flat_map(|v| &v.params) {
                self.mentioned(&field.ty, &mut |other| {
                    mentions.add_edge(*name, other, ());
                });
            }
        }
        let mut without = Vec::new();
        for names in tarjan_scc(&mentions) {
            let found = Group::of(self, &names).without_value();
            found.iter().for_each(|(name, _)| {
                self.0.remove(name);
            });
            without.extend(found);
        }
        without
    }

    /// The ADTs in `ty`, but for those inside of other types.
    fn mentioned(&self, ty: &Type, visit: &mut impl FnMut(Spur)) {
        if let Type::Domain(name, args) = ty
            && self.0.contains_key(&name.0)
        {
            visit(name.0);
            args.iter().for_each(|arg| self.mentioned(arg, visit));
        }
    }

    /// Rounds over all fields, until one finds no new type parameter of which there is a field.
    fn uses(&self) -> Uses<'a> {
        let mut uses = Uses::default();
        loop {
            let before = uses.fields.len();
            for adt in self.0.values() {
                for field in adt.variants.iter().flat_map(|v| &v.params) {
                    self.uses_of(&mut uses, adt, &field.ty, &field.ty);
                }
            }
            if uses.fields.len() == before {
                return uses;
            }
        }
    }

    /// `ty` is the type of something that a value of `adt` has in a field of type `field`.
    fn uses_of(&self, uses: &mut Uses<'a>, adt: &Adt, ty: &Type, field: &'a Type) {
        let param = |name: &Ident| adt.type_params.iter().position(|param| param == name);
        match ty {
            Type::Generic(name) => {
                uses.fields.extend(param(name).map(|i| (adt.name.0, i)));
            }
            Type::Domain(name, args) if self.0.contains_key(&name.0) => {
                for (i, arg) in args.iter().enumerate() {
                    let to = (name.0, i);
                    let mut generics = HashSet::default();
                    generics_of(arg, &mut generics);
                    let larger = (!matches!(arg, Type::Generic(_))).then_some((adt.name.0, field));
                    for from in generics.iter().filter_map(param) {
                        let from = (adt.name.0, from);
                        let before = uses.arguments.edge_weight(from, to).copied().flatten();
                        uses.arguments.add_edge(from, to, before.or(larger));
                    }
                    if uses.fields.contains(&to) {
                        self.uses_of(uses, adt, arg, field);
                    }
                }
            }
            _ => {}
        }
    }
}

/// An ADT, and which of its arguments have a value. Its own value depends on nothing else.
type Instance = (Spur, Vec<bool>);

/// ADTs that mention each other, while it is found out which have a value. Of all others that
/// they mention it is known that they do.
struct Group<'a, 'b> {
    adts: &'b Adts<'a>,
    names: &'b [Spur],
    /// Per instance that was asked for, whether it is known to have a value.
    values: HashMap<Instance, bool>,
}

impl<'a, 'b> Group<'a, 'b> {
    fn of(adts: &'b Adts<'a>, names: &'b [Spur]) -> Self {
        let mut group = Self {
            adts,
            names,
            values: HashMap::default(),
        };
        let asked = names.iter().map(|name| (group.with_values(*name), false));
        group.values = asked.collect();
        group
    }

    /// The ADT `name` with arguments that all have a value. If this has one for all ADTs, each
    /// type of the program has one, since the arguments of an ADT are types of the program, too.
    fn with_values(&self, name: Spur) -> Instance {
        (name, vec![true; self.adts.0[&name].type_params.len()])
    }

    /// The ADTs of the group that have none, as Z3 finds it out for the datatypes that it is
    /// told: rounds over the instances, until one finds nothing new. Here they also end once
    /// every ADT of the group has a value.
    ///
    /// An ADT with `k` type parameters has `2^k` instances. Many of them are looked at only if
    /// ADTs that mention each other are arguments of each other and have no value for long. Z3
    /// gets such an ADT, when it is used, as so many types. No exact rule avoids this: any
    /// quantified Boolean formula can be written as ADTs that have a value iff it is true.
    fn without_value(mut self) -> Vec<(Spur, (Spur, &'a Type))> {
        loop {
            let known = self.values.len();
            let mut found = false;
            let open = self.values.iter().filter(|(_, has_value)| !**has_value);
            for instance in open.map(|(i, _)| i.clone()).collect::<Vec<_>>() {
                if self.missing(&instance).is_none() {
                    self.values.insert(instance, true);
                    found = true;
                }
            }
            let without = |name: &&Spur| !self.values[&self.with_values(**name)];
            let without: Vec<_> = self.names.iter().filter(without).collect();
            if without.is_empty() || (!found && self.values.len() == known) {
                let mut missing = |name: &Spur| self.missing(&self.with_values(*name));
                return (without.into_iter())
                    .map(|name| (*name, missing(name).expect("the last round found no value")))
                    .collect();
            }
        }
    }

    /// `None` if a constructor of `instance` has only fields that are known to have a value.
    /// Else the first constructor, with its first field that has none.
    fn missing(&mut self, instance: &Instance) -> Option<(Spur, &'a Type)> {
        let adt = self.adts.0[&instance.0];
        let mut first = None;
        for variant in &adt.variants {
            let mut fields = variant.params.iter().map(|field| &field.ty);
            let without = fields.find(|ty| !self.has_value(ty, adt, &instance.1))?;
            first = first.or(Some((variant.name.0, without)));
        }
        Some(first.expect("an ADT without a constructor is rejected before"))
    }

    /// Whether `ty`, in a field of `adt`, is known to have a value, where `args` says it of the
    /// type parameters of `adt`.
    fn has_value(&mut self, ty: &Type, adt: &Adt, args: &[bool]) -> bool {
        match ty {
            Type::Generic(param) => zip(&adt.type_params, args)
                .find(|(p, _)| *p == param)
                .is_none_or(|(_, has_value)| *has_value),
            Type::Domain(name, tys) if self.adts.0.contains_key(&name.0) => {
                let tys = tys.iter().map(|ty| self.has_value(ty, adt, args));
                let instance = (name.0, tys.collect());
                let known = !self.names.contains(&name.0) && instance == self.with_values(name.0);
                known || *self.values.entry(instance).or_insert(false)
            }
            _ => true,
        }
    }
}

/// The type parameters of which a value of the ADT has a field, and per pair of parameters, if
/// one is used in an argument for the other, the field where that argument is more than the
/// parameter itself.
#[derive(Default)]
struct Uses<'a> {
    fields: HashSet<(Spur, usize)>,
    arguments: DiGraphMap<(Spur, usize), Option<(Spur, &'a Type)>>,
}

impl<'a> Uses<'a> {
    /// The ADTs that need endlessly many types, each with a field at which its types get larger:
    /// the ADT that has it, and its type.
    ///
    /// They are those on a cycle of type parameters, each used in an argument for the next one,
    /// where one of the arguments is more than the parameter itself (Kennedy and Pierce, "On
    /// Decidability of Nominal Subtyping with Variance", 2007, for the types that a class
    /// inherits from).
    fn growing(&self) -> Vec<(Spur, (Spur, &'a Type))> {
        let mut growing = HashMap::default();
        for cycle in tarjan_scc(&self.arguments) {
            let cycle: HashSet<_> = cycle.into_iter().collect();
            let larger = (self.arguments.all_edges())
                .filter(|(from, to, _)| cycle.contains(from) && cycle.contains(to))
                .find_map(|(_, _, larger)| *larger);
            if let Some(larger) = larger {
                growing.extend(cycle.iter().map(|(adt, _)| (*adt, larger)));
            }
        }
        growing.into_iter().collect()
    }
}

/// The type parameters in `ty`.
fn generics_of(ty: &Type, generics: &mut HashSet<Ident>) {
    use BuiltinCollection::*;
    match ty {
        Type::Generic(name) => {
            generics.insert(*name);
        }
        Type::Domain(_, args) => args.iter().for_each(|arg| generics_of(arg, generics)),
        Type::Collection(Seq(ty) | Set(ty) | MultiSet(ty)) => generics_of(ty, generics),
        Type::Collection(Map(key, value)) => {
            generics_of(key, generics);
            generics_of(value, generics);
        }
        Type::Bool | Type::Int | Type::Real | Type::Ref => {}
    }
}
