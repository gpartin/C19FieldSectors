/- Copyright (c) 2026 G. D. Partin. MIT license. -/
module

public import LeanEinstein.Stage2.SolidBody
public import LeanEinstein.Stage2.Stencil
public import LeanEinstein.Stage2.SourceAudit
public import LeanGravityDerivation.Stage2.SolidBallClock


@[expose] public section

/-! # Weak-source inverse-distance clock law
The prepared populated family, measured energy and declared magnitude-clock
readout; not the full Einstein field equations or an empirical gravity result. -/

namespace C19FieldSectors.Gravity

export LeanEinstein.Stage2 (SolidBallClock massive_ball_clock clock_from_measured_energy
  measured_point_response continuum_point weak_clock_equation total_mass_tail
  solid_ball solid_ball_energy_and_tail)
export LeanEinstein.Stage2.Stencil (native_test_laplacian)

end C19FieldSectors.Gravity
