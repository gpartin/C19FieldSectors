module

public import LeanEinstein.Stage2.SolidBody
public import LeanEinstein.Stage2.Stencil
public import LeanEinstein.Stage2.SourceAudit
public import LeanEinstein.Stage2.ThreeSectors
public import Lean.Util.CollectAxioms


@[expose] public section

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``LeanEinstein.Stage2.population_iff, ``LeanEinstein.Stage2.free_family, ``LeanEinstein.Stage2.orbit_readout,
      ``LeanEinstein.Stage2.full_first_variation, ``LeanEinstein.Stage2.point_histories,
      ``LeanEinstein.Stage2.measured_point_response, ``LeanEinstein.Stage2.continuum_point,
      ``LeanEinstein.Stage2.measured_cells, ``LeanEinstein.Stage2.extended_body,
      ``LeanEinstein.Stage2.continuum_energy, ``LeanEinstein.Stage2.weak_clock_equation,
      ``LeanEinstein.Stage2.total_mass_tail, ``LeanEinstein.Stage2.solid_ball,
      ``LeanEinstein.Stage2.solid_ball_energy_and_tail,
      ``LeanEinstein.Stage2.Stencil.native_test_laplacian,
      ``LeanEinstein.Stage2.energy_allocation, ``LeanEinstein.Stage2.native_energy_allocation,
      ``LeanEinstein.Stage2.common_chi_phase_step, ``LeanEinstein.Stage2.clock_from_measured_energy,
      ``LeanEinstein.Stage2.FreeDiracSector.action_agrees, ``LeanEinstein.Stage2.FreeDiracSector.action_to_dirac,
      ``LeanEinstein.Stage2.FreeDiracSector.rest_mode, ``LeanEinstein.Stage2.CorkscrewMaxwell.vacuum_maxwell,
      ``LeanEinstein.Stage2.CorkscrewMaxwell.propagating_family, ``LeanEinstein.Stage2.CorkscrewMaxwell.approved_pitch,
      ``LeanEinstein.Stage2.CorkscrewMaxwell.measured_fields, ``LeanEinstein.Stage2.CorkscrewMaxwell.continuum_maxwell,
      ``LeanEinstein.Stage2.massive_ball_clock, ``LeanEinstein.Stage2.three_sectors,
      ``LeanEinstein.Stage2.ball_distinct_from_vacuum_launch] do
    let deps ← collectAxioms name
    unless (deps.filter fun ax => !allowed.contains ax).isEmpty do
      throwError "{name} uses unexpected axioms {deps}"
    logInfo m!"{name}: {deps}"
