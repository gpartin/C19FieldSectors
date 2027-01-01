/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import PalomarC19ThreeSectorsNativeDefinitions

public import LeanPool.C19Maxwell.Corkscrew
public import LeanPool.C19Maxwell.FaceDifferences

/-! # Approved Light -/

@[expose] public section

namespace LeanEinstein.ApprovedLight
noncomputable section
open Stage1Native Stage1Native.SharedAction Filter Topology
open scoped Stage2




theorem launch_native (p : Probe) : Stage1.FreelyEvolves step (launch p) :=
  fun n => Corkscrew.four_face_free p.rightHand n

theorem face_curl (p : Probe) (j : Fin 3) (n : ℕ) (z : ℤ) :
    let f := face p j
    Corkscrew.circulation f (n+1) z-Corkscrew.circulation f n z =
      (step:ℂ)*(Corkscrew.electric f step n (z+1)-Corkscrew.electric f step n z) ∧
    Corkscrew.electric f step (n+1) z-Corkscrew.electric f step n z =
      (12*(step:ℂ))*(Corkscrew.circulation f (n+1) z-Corkscrew.circulation f (n+1) (z-1)) :=
  Corkscrew.face_pair_update _ _ _ _ _ _ (by norm_num [step])
    (Corkscrew.source_step_dispersion pitch₀) j n z

end
end LeanEinstein.ApprovedLight
