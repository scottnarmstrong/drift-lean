/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs

/-!
# Pointwise decompositions for the vector identity (Section 11)

* `Ṽ·𝐪 = Π(𝐕·𝐪) - Σ_i ℓ_i (∇λ_i·𝐪)` with `ℓ_i(y) = 𝐕(p_i)·(y - x̄_i)`;
* `𝐕·𝒥𝐪 = Π(𝐕·𝐪) - Σ_i 𝐕·𝐰_i`;
* an integrability transfer for functions vanishing almost everywhere off a measurable set.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem testPair_vecDot_finsetSum_right {ι : Type*} (t : Finset ι) (v : Vec d) (w : ι → Vec d) :
    vecDot v (∑ i ∈ t, w i) = ∑ i ∈ t, vecDot v (w i) := by
  simp only [vecDot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem testPair_vecDot_finsetSum_left {ι : Type*} (t : Finset ι) (v : Vec d) (w : ι → Vec d) :
    vecDot (∑ i ∈ t, w i) v = ∑ i ∈ t, vecDot (w i) v := by
  rw [vecDot_comm, testPair_vecDot_finsetSum_right]
  exact Finset.sum_congr rfl fun i _ => vecDot_comm _ _

/-- `Ṽ·𝐪 = Π(𝐕·𝐪) - Σ_i ℓ_i (∇λ_i·𝐪)`. -/
theorem testVtilde_dot_eq {p : ConstructionParams d} {st : State d} {S : ℝ} {z₀ : Fin d → ℤ}
    (hfin : (annIndex p st S z₀).Finite) (dlam : Label d → Vec d → Vec d) (V : Vec d → Vec d)
    (q x : Vec d) :
    vecDot (testVtilde p st S z₀ dlam V x) q = piAnn p st x * vecDot (V x) q -
      ∑ i ∈ hfin.toFinset, vecDot (V i.center) (x - annMean p st i) * vecDot (dlam i x) q := by
  have h1 : ∀ (c : ℝ) (u : Vec d), vecDot (c • u) q = c * vecDot u q := fun c u => by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have h2 : ∀ u w : Vec d, vecDot (u - w) q = vecDot u q - vecDot w q := fun u w => by
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [testVtilde, finsum_mem_eq_finite_toFinset_sum _ hfin, h2, h1,
    testPair_vecDot_finsetSum_left]
  simp only [h1]

/-- `𝐕·𝒥𝐪 = Π(𝐕·𝐪) - Σ_i 𝐕·𝐰_i`. -/
theorem testJq_dot_eq {p : ConstructionParams d} {st : State d} {S : ℝ} {z₀ : Fin d → ℤ}
    (hfin : (annIndex p st S z₀).Finite) (V : Vec d → Vec d) (qq : Vec d) (w : Label d → Vec d)
    (x : Vec d) :
    vecDot (V x) (piAnn p st x • qq - ∑ᶠ i ∈ annIndex p st S z₀, w i) =
      piAnn p st x * vecDot (V x) qq - ∑ i ∈ hfin.toFinset, vecDot (V x) (w i) := by
  have h1 : ∀ (c : ℝ) (u : Vec d), vecDot (V x) (c • u) = c * vecDot (V x) u := fun c u => by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∀ u w : Vec d, vecDot (V x) (u - w) = vecDot (V x) u - vecDot (V x) w := fun u w => by
    simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, h2, h1, testPair_vecDot_finsetSum_right]

/-- Integrability on `t` of a function that vanishes almost everywhere off a measurable `s`
and is integrable on `s`. -/
theorem testPair_integrableOn_of_ae_zero_off {h : Vec d → ℝ} {s t : Set (Vec d)}
    (hs : MeasurableSet s) (hz : ∀ᵐ x ∂volume, x ∉ s → h x = 0)
    (hint : IntegrableOn h s) : IntegrableOn h t := by
  have hind : Integrable (s.indicator h) volume := (integrable_indicator_iff hs).mpr hint
  refine (hind.integrableOn (s := t)).congr_fun_ae ?_
  filter_upwards [ae_restrict_of_ae hz] with x hx
  by_cases hxs : x ∈ s
  · simp [hxs]
  · simp [hxs, hx hxs]

end IsotropicDrift.Construction

end
