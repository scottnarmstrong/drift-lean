/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs

/-!
# One centre: `e.upd.vector` and `e.upd.compare` for the test pair with `𝐕 = 0`

Section 11: "By `e.upd.vector` with `𝐕 = 0` and `e.upd.compare` for both centres". For the
test pair `(a, 0)` the vector identity reads `-∫ a φ* = ∫ f·∇Ψ` (`Ṽ = 0`, `𝒥`-term and the
annular terms vanish); the comparison estimate then gives `|∫ a φ* + Σ_{W∈𝒮} p_W·Y_W| ≤ err`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE

variable {d : ℕ}

/-- **The vector identity for `𝐕 = 0`**: `∫ a φ* = -∫ f·(Ṽ + ∇Ψ)`. -/
theorem vector_identity_of_zero {p : ConstructionParams d} {kit : Kit d} {σ S C : ℝ}
    {st : State d} {ω : Realization d} {Pm : Set (Vec d)} {z₀ : Fin d → ℤ}
    {dlam : Label d → Vec d → Vec d} {f : Vec d → Vec d}
    {Dφ : Vec d → Vec d} {dpsi : Vec d → Vec d}
    (tp : TestPair p st σ S C z₀) (hV : tp.V = fun _ => 0) {U : Set (Vec d)} (φ : Vec d → ℝ)
    (hid : (∫ x in U, vecDot (tp.V x) (testJq p kit S z₀ σ Pm st ω f Dφ dlam x)) -
        ∫ x in U, tp.a x * φ x =
      (∫ x in U, vecDot (f x) (testVtilde p st S z₀ dlam tp.V x + dpsi x)) -
        ∑ᶠ i ∈ annIndex p st S z₀, ∫ x in U, vecDot (tp.V x - tp.V i.center)
          (testWstar p kit σ Pm st ω f Dφ dlam i x)) :
    ∫ x in U, tp.a x * φ x = -∫ x in U, vecDot (f x) (testVtilde p st S z₀ dlam tp.V x + dpsi x) := by
  have h1 : ∀ x, vecDot (tp.V x) (testJq p kit S z₀ σ Pm st ω f Dφ dlam x) = 0 := fun x => by
    simp [hV, vecDot]
  have h2 : ∀ i x, vecDot (tp.V x - tp.V i.center)
      (testWstar p kit σ Pm st ω f Dφ dlam i x) = 0 := fun i x => by
    simp [hV, vecDot]
  simp only [h1, h2, integral_zero, finsum_zero, sub_zero, zero_sub] at hid
  linarith only [hid]

end IsotropicDrift.UpdateOverlapDual

end
