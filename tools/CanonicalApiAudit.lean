module

public import C19FieldSectors
public import Lean.Util.CollectAxioms


@[expose] public section

-- Each thematic alias resolves to the original declaration.
#check C19FieldSectors.Action.action
#check C19FieldSectors.Action.equations_of_motion
#check C19FieldSectors.Gravity.massive_ball_clock
#check C19FieldSectors.Gravity.clock_from_measured_energy
#check C19FieldSectors.Maxwell.vacuum_maxwell
#check C19FieldSectors.Maxwell.continuum_maxwell
#check C19FieldSectors.Dirac.action_agrees
#check C19FieldSectors.Dirac.action_to_dirac
#check C19FieldSectors.three_sectors
#check C19FieldSectors.ball_distinct_from_vacuum_launch

-- Explicit canonical/legacy type compatibility, checked by Lean.
example : @C19FieldSectors.three_sectors = @LeanEinstein.Stage2.three_sectors := rfl
example : @C19FieldSectors.ball_distinct_from_vacuum_launch =
    @LeanEinstein.Stage2.ball_distinct_from_vacuum_launch := rfl

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``C19FieldSectors.three_sectors,
      ``C19FieldSectors.ball_distinct_from_vacuum_launch] do
    let deps ← collectAxioms name
    unless (deps.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "{name} uses unexpected axioms {deps}"
    logInfo m!"{name}: {deps}"
