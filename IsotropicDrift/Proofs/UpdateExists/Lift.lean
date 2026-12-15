/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.Congr

/-!
# The annular lift respects a.e. classes of the datum (Section 11)

`LiftSpec` (Section 8): `L_A g` depends on `g` only through its a.e. class on `A ∖ K`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **The annular lift `𝐰_{zi}` of a.e. equal data agree a.e.** -/
theorem liftZI_ae_congr {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    {dat dat' : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d}
    {ω : Realization d} {ν : ℕ} {z : Fin d → ℤ} {i : Label d}
    (hKit : LiftSpec κ p kit.lift) (hstand : κ.Standing p)
    (hB : IsFixedObstacleBalls p n (oldBalls p st.labels))
    (hclear : ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation)
    (hdom : ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
      (fun x => vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z x)))
    (hdom' : ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
      (fun x => vecDot (dat'.dlam i x) (trialQ p dat' n σ Pm st ω ν z x)))
    (hae : (fun x => vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z x)) =ᵐ[volume.restrict
        (clearA i.center i.radius \ obstacleSet (oldBalls p st.labels))]
      fun x => vecDot (dat'.dlam i x) (trialQ p dat' n σ Pm st ω ν z x)) :
    liftZI p kit dat n σ Pm st ω ν z i =ᵐ[volume] liftZI p kit dat' n σ Pm st ω ν z i :=
  (hKit hstand n _ hB i.center i.radius i.generation hclear).2.2.1 _ _ hdom hdom' hae

end IsotropicDrift.Construction

end
