/- Copyright (c) 2026 G. D. Partin. MIT. Exact accepted LeanPool proof adapter for hosted verification. -/
module
public import LeanPool.C19FieldSectors.Stage2.ThreeSectors
@[expose] public section
/-! # Three scoped consequences of one reciprocal two-field lattice action
The exact finite action is explicit above. The infinite-lattice stationarity test
for light and gravity uses the onsite term and both directed incident copies of
that action; the periodic Dirac mode uses its actual punctured action Hessian.
The preparations differ. This is a mathematical conditional result, not an
interacting or calibrated physical unification. -/
namespace PalomarC19ThreeSectors
noncomputable section
open LeanEinstein LeanEinstein.Stage2 Filter Topology MeasureTheory Set
open scoped LeanEinstein.Stage2

/-- Native prepared light/four Maxwell laws, periodic free Dirac mode, and
positive-mass prepared solid-ball clock response from the same action. -/
theorem common_action_three_sectors (R : ℝ) (hR : 0<R) (a : ℕ → ℝ) (ha : ∀ n,0<a n)
    (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) :
    SolidBallClock R a t ∧
    (∀ p,CorkscrewMaxwell.LatticeMaxwell p) ∧
    (∀ k (p : ApprovedLight.Probe),Stage1.FreelyEvolves ApprovedLight.step
      (Corkscrew.history 1 p.hand (Real.sqrt 360) k (CorkscrewMaxwell.phaseAdvance k))) ∧
    (∀ p k t z,CorkscrewMaxwell.ContinuumMaxwell p k t z) ∧
    (∀ p k t z j,CorkscrewMaxwell.MeasuredFields p k t z j) ∧
    CorkscrewMaxwell.phaseAdvance ApprovedLight.pitch₀=ApprovedLight.angle₀ ∧
    HasDerivAt (fun k => CorkscrewMaxwell.phaseAdvance k/ApprovedLight.step)
      LeanDirac.c19ContinuumSpeed 0 ∧
    (∀ {L : ℕ} [NeZero L] (k : LeanDirac.LatticeMomentum)
      (m : LeanDirac.PeriodicC19FourierMode L k) (s : LeanDirac.UniformTwoChannelPhase) (r : ℝ),
      0≤r → (∀ j, |k j|≤r) → 2*r≤1 → FreeDiracSector.ModeCertificate k m s r) := by
  obtain ⟨gravity, lattice, family, continuum, measured, pitch, speed, _action, dirac, _density, _current⟩ :=
    LeanEinstein.Stage2.three_sectors R hR a ha mesh t
  exact ⟨gravity, lattice, family, continuum, measured, pitch, speed, dirac⟩

/-- The populated solid-ball history is not an approved vacuum light launch. -/
theorem distinct_preparations (R : ℝ) (hR : 0<R) (a : ℕ → ℝ) (ha : ∀ n,0<a n)
    (mesh : Tendsto a atTop (𝓝 0)) (n : ℕ) :
    let u := bodyProfile (ballSource R) (ballPosition R) R (a n)
    ∀ᶠ s : ℝ in 𝓝 0, ∀ m p,bodyHistory u (s/a n) m≠ApprovedLight.launch p m := by
  exact LeanEinstein.Stage2.ball_distinct_from_vacuum_launch R hR a ha mesh n
end
end PalomarC19ThreeSectors
