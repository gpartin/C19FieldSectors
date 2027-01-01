/- Copyright (c) 2026 G. D. Partin. MIT license. -/
module

public import LeanEinstein.Stage2.CorkscrewMaxwell


@[expose] public section

/-! # Source-free Maxwell wave
Exact staggered lattice identities, prepared axial circular vacuum wave,
continuum fields and the native long-wavelength speed. -/

namespace C19FieldSectors.Maxwell

export LeanEinstein.Stage2.CorkscrewMaxwell (LatticeMaxwell ContinuumMaxwell
  E B phaseAdvance vacuum_maxwell propagating_family continuum_maxwell
  measured_fields approved_pitch continuum_speed)

end C19FieldSectors.Maxwell
