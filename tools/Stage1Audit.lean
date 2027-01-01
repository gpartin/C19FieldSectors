module

public import LeanEinstein
public import Lean.Util.CollectAxioms


@[expose] public section

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``LeanEinstein.Stage1.equations_of_motion, ``LeanEinstein.Stage1.potential_split,
      ``LeanEinstein.Stage1.bond_reciprocal, ``LeanEinstein.Stage1.incident_is_native,
      ``LeanEinstein.Stage1.core_card, ``LeanEinstein.Stage1.matched_free_histories] do
    let axioms ← collectAxioms name
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} depends on unexpected axioms {extra}"
    logInfo m!"{name}: {axioms}"
