/- Copyright (c) 2026 G. D. Partin. MIT license. -/
module

public import LeanEinstein.V37Substrate
public import LeanEinstein.Stage1.Equations
public import LeanEinstein.Stage1


@[expose] public section

/-! # Native action and variational equations
Canonical import for the original reciprocal V3.7 lattice action. These
exports are name-resolution aliases to the existing proof owners. -/

namespace C19FieldSectors.Action

export LeanEinstein.V37Substrate (State Velocity C19Lattice action periodicC19Geometry)
export LeanEinstein.Stage1 (equations_of_motion potential_split bond_reciprocal
  incident_is_native core_card matched_free_histories)

end C19FieldSectors.Action
