/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import PDEFoundation.Sobolev.ClassicalGradient

/-!
# Whole-space identity of the annular lift

The sign and extension of the lift at Section 11 use the weak
equation of p.clearing(i), Section 8.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

private theorem patch_clearA_isOpen (x : Vec d) (R : ℝ) : IsOpen (clearA x R) := by
  let f := fun y => vecEuclideanNorm (y - x)
  have hc : Continuous f := continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

private theorem patch_clearAplus_isOpen (x : Vec d) (R : ℝ) : IsOpen (clearAplus x R) := by
  let f := fun y => vecEuclideanNorm (y - x)
  have hc : Continuous f := continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- With the exact lift of Section 8, a datum `g` has
whole-space divergence `-g` extended by zero from the perforated annulus.
In particular the input `-f_j` in Section 11 gives divergence `f_j`. -/
theorem annular_lift_isWeakDivergence (κ : KitConstants d) (p : ConstructionParams d)
    {lift : Set (Label d) → Vec d → ℝ → ℕ → (Vec d → ℝ) → Vec d → Vec d}
    (hLift : LiftSpec κ p lift) (hκ : κ.Standing p)
    (n : ℕ) (Bs : Set (Label d)) (hBs : IsFixedObstacleBalls p n Bs)
    (x₀ : Vec d) (R : ℝ) (k : ℕ) (hk : ClearHyp p n Bs x₀ R k)
    (g : Vec d → ℝ) (hg : ClearDomain (obstacleSet Bs) x₀ R g) :
    IsWeakDivergence (lift Bs x₀ R k g) ((clearA x₀ R \ obstacleSet Bs).indicator (-g)) := by
  let K := obstacleSet Bs
  let A := clearA x₀ R \ K
  let U := clearAplus x₀ R \ K
  let a := lift Bs x₀ R k g
  have hK : IsClosed K := isClosed_closure
  have hA : IsOpen A := (patch_clearA_isOpen x₀ R).sdiff hK
  have hU : IsOpen U := (patch_clearAplus_isOpen x₀ R).sdiff hK
  obtain ⟨ha, haK, ⟨S, _, hSU, haS⟩, htest, _⟩ := (hLift hκ n Bs hBs x₀ R k hk).1 g hg
  have haLp : MemLp a (4 * d : ℕ) volume := by
    apply memLp_pi_iff.mpr
    intro i
    simpa only [Measure.restrict_univ] using ha i
  have hgLp : MemLp (A.indicator (-g)) (2 * d : ℕ) volume :=
    (memLp_indicator_iff_restrict hA.measurableSet).mpr hg.1.neg
  have hd := hκ.1
  have hpd : (1 : ℝ≥0∞) ≤ ((4 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 4 * d by omega)
  have hq : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  refine ⟨haLp.locallyIntegrable hpd, hgLp.locallyIntegrable hq, ?_⟩
  intro φ hφ hφc
  let v := W1pFunction.ofContDiff hU (hφ.of_le (by norm_num)) hφc (conjExp (4 * d))
  have he := htest v
  change (∫ x in U, vecDot (a x) (classicalGradient φ x)) = ∫ x in A, g x * φ x at he
  have hvan : ∀ᵐ x ∂volume, x ∉ U → a x = 0 := by
    filter_upwards [haK, haS] with x hxK hxS hx
    by_cases h : x ∈ K
    · exact hxK h
    · exact hxS fun hxS' => hx ⟨hSU hxS', h⟩
  have hI : (∫ x in U, vecDot (a x) (classicalGradient φ x)) =
      ∫ x, vecDot (a x) (classicalGradient φ x) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hvan] with x hx hx'
    rw [hx hx']
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hEq : (fun x => A.indicator (-g) x * φ x) =
      fun x => -(A.indicator (fun y => g y * φ y) x) := by
    funext x
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, Pi.neg_apply, neg_mul]
    · simp only [indicator_of_notMem hx, zero_mul, neg_zero]
  change (∫ x, A.indicator (-g) x * φ x) = -∫ x, vecDot (a x) (classicalGradient φ x)
  rw [hEq, integral_neg, integral_indicator hA.measurableSet, ← he, hI]

end IsotropicDrift.Foundations.PatchCore
