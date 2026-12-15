/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Foundations.RoughDrift.Uniqueness
import IsotropicDrift.Foundations.HarnackCore.BallTools
import PDEFoundation.Sobolev.Ch4.Truncation
import PDEFoundation.Sobolev.Ch4.Compact
import PDEFoundation.Sobolev.Ch4.LipschitzProduct
import PDEFoundation.Sobolev.Inequalities.ZeroBoundaryBall
import PDEFoundation.Sobolev.H1.Algebra

/-!
# The weak maximum principle near the obstacle

Section 11 ("the weak maximum principle near the components of `𝒦_n`").  We prove it in the
following form, which needs no collar around the components.  Let `u ∈ H¹(V)` solve
`∇·(A ∇u) = 0` in the ball `V`, let `ζ` be a Lipschitz function with values in `[0,1]` and compact
support in `V`, whose classical gradient vanishes on a set `Z`, and suppose `|u| ≤ t` a.e. on
`{ζ ≠ 0} ∖ Z`.  Then `|u| ≤ t` a.e. on `{ζ = 1}`.  (Test the equation with `ζ (u - t)⁺`:
`(u - t)⁺ ∇ζ = 0` a.e., so the test function has gradient `ζ 1_{u>t} ∇u`, and coercivity and
Poincaré's inequality give `ζ (u - t)⁺ = 0`.)  With `Z ⊇ 𝒦_n` and `ζ` the collapsing ramp
this is the printed maximum principle.
-/

public section

open MeasureTheory Set PDE PDE.Ch4Infra
open IsotropicDrift IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

private theorem ovSup_vecDot_smul_right (x y : Vec d) (c : ℝ) :
    vecDot x (c • y) = c * vecDot x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The gradient of a nonnegative function vanishes where the function does. -/
private theorem ovSup_classicalGradient_eq_zero_of_eq_zero {ζ : Vec d → ℝ}
    (h0 : ∀ x, 0 ≤ ζ x) {x : Vec d} (hx : ζ x = 0) : classicalGradient ζ x = 0 := by
  have hmin : IsLocalMin ζ x := Filter.Eventually.of_forall fun y => by rw [hx]; exact h0 y
  funext i
  rw [classicalGradient_apply, hmin.fderiv_eq_zero]
  rfl

/-- **One-sided maximum principle** (see the module docstring). -/
theorem ovSup_max_principle_le {c : Vec d} {ρ : ℝ} (hρ : 0 < ρ) (hd : 0 < d)
    {A : Vec d → Mat d} {μ M : ℝ} (hμ : 0 < μ) (hA : IsBoundedCoercive A (eBall c ρ) μ M)
    (u : H1Function (eBall c ρ))
    (hsol : ∀ ψ : H10Function (eBall c ρ),
      ∫ x in eBall c ρ, vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) = 0)
    {ζ : Vec d → ℝ} {L : ℝ} (hζ : EucLip L ζ) (hL : 0 ≤ L) (h01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hsupp : HasCompactSupport ζ) (hsub : tsupport ζ ⊆ eBall c ρ)
    {Z : Set (Vec d)} (hZ : ∀ x ∈ Z, classicalGradient ζ x = 0)
    {t : ℝ} (ht : 0 ≤ t)
    (hbd : ∀ᵐ x ∂volume.restrict (eBall c ρ), x ∉ Z → ζ x ≠ 0 → u x ≤ t) :
    ∀ᵐ x ∂volume.restrict (eBall c ρ), ζ x = 1 → u x ≤ t := by
  have hV : IsOpen (eBall c ρ) := Foundations.HarnackCore.isOpen_eBall c hρ
  have hVm : MeasurableSet (eBall c ρ) := hV.measurableSet
  have hmem := memL2On_positivePart_of_nonneg u ht
  let v := positivePartOpen hV u t hmem
  have hM : ∀ x, |ζ x| ≤ 1 := fun x => by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2
  let w := mulLip hV v hζ hL hM
  have hf0 : ∀ x ∈ eBall c ρ, x ∉ tsupport ζ → w.toFun x = 0 := by
    intro x _ hx
    show ζ x * v.toFun x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  let ψ := toH10OfCompact hV w hsub hsupp.isCompact hf0
  have hψg : ψ.toH1Function.grad = w.grad := rfl
  have hψf : ψ.toH1Function.toFun = w.toFun := rfl
  -- `v ∇ζ = 0` a.e.
  have hvz : ∀ᵐ x ∂volume.restrict (eBall c ρ), v.toFun x • classicalGradient ζ x = 0 := by
    filter_upwards [hbd] with x hx
    by_cases hxZ : x ∈ Z
    · rw [hZ x hxZ, smul_zero]
    · by_cases hz : ζ x = 0
      · rw [ovSup_classicalGradient_eq_zero_of_eq_zero (fun y => (h01 y).1) hz, smul_zero]
      · have : v.toFun x = 0 := by
          show max (u.toFun x - t) 0 = 0
          exact max_eq_right (sub_nonpos.mpr (hx hxZ hz))
        rw [this, zero_smul]
  have hwg : ∀ᵐ x ∂volume.restrict (eBall c ρ), ψ.toH1Function.grad x = ζ x • v.grad x := by
    filter_upwards [hvz] with x hx
    rw [hψg]
    show ζ x • v.grad x + v.toFun x • classicalGradient ζ x = _
    rw [hx, add_zero]
  -- the test
  have hint := integrableOn_flux hA u ψ
  have heq := hsol ψ
  set g : Vec d → ℝ := fun x => ζ x * {y | t < u y}.indicator
    (fun y => vecDot (u.grad y) (matVecMul (A y) (u.grad y))) x with hg
  have hgF : (fun x => vecDot (matVecMul (A x) (u.grad x)) (ψ.toH1Function.grad x))
      =ᵐ[volume.restrict (eBall c ρ)] g := by
    filter_upwards [hwg] with x hx
    rw [hx]
    show _ = ζ x * {y | t < u y}.indicator _ x
    have hvg : v.grad x = {y | t < u y}.indicator u.grad x := rfl
    rw [hvg, ovSup_vecDot_smul_right]
    by_cases h : x ∈ {y | t < u y}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, vecDot_comm]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      simp [vecDot]
  have hgnn : 0 ≤ᵐ[volume.restrict (eBall c ρ)] g := by
    filter_upwards [hA.coercive] with x hx
    show 0 ≤ ζ x * _
    refine mul_nonneg (h01 x).1 ?_
    by_cases h : x ∈ {y | t < u y}
    · rw [Set.indicator_of_mem h]
      exact (mul_nonneg hμ.le (vecNormSq_nonneg _)).trans (hx _)
    · rw [Set.indicator_of_notMem h]
  have hgint : Integrable g (volume.restrict (eBall c ρ)) := hint.congr hgF
  have hg0 : ∫ x in eBall c ρ, g x = 0 := by
    rw [← integral_congr_ae hgF]
    exact heq
  have hgz := (integral_eq_zero_iff_of_nonneg_ae hgnn hgint).mp hg0
  have hgrad0 : ∀ᵐ x ∂volume.restrict (eBall c ρ), ψ.toH1Function.grad x = 0 := by
    filter_upwards [hwg, hgz, hA.coercive] with x hx h0 hcoer
    rw [hx]
    have h0' : ζ x * {y | t < u y}.indicator
        (fun y => vecDot (u.grad y) (matVecMul (A y) (u.grad y))) x = 0 := h0
    by_cases h : x ∈ {y | t < u y}
    · have hvg : v.grad x = u.grad x := Set.indicator_of_mem h _
      rw [Set.indicator_of_mem h] at h0'
      rw [hvg]
      rcases mul_eq_zero.mp h0' with hz | hz
      · rw [hz, zero_smul]
      · have hnn : μ * vecNormSq (u.grad x) ≤ 0 := hz ▸ hcoer _
        have : vecNormSq (u.grad x) = 0 := by
          have := vecNormSq_nonneg (u.grad x)
          nlinarith only [hnn, this, hμ]
        rw [vecNormSq_eq_zero_iff.mp this, smul_zero]
    · have hvg : v.grad x = 0 := Set.indicator_of_notMem h _
      rw [hvg, smul_zero]
  -- Poincaré
  have hP : ∀ U : Set (Vec d), U = euclideanBall c ρ → ∀ ψ : H10Function U,
      ∫ x in U, ψ.toH1Function.toFun x ^ 2 ≤
        (2 * ρ) ^ 2 * ∫ x in U, vecNormSq (ψ.toH1Function.grad x) := by
    rintro U rfl ψ
    exact h10_setIntegral_sq_le_four_mul_radius_sq_setIntegral_vecNormSq_grad_on_euclideanBall
      hd hρ ψ
  have hP' := hP _ (Foundations.HarnackCore.eBall_eq_euclideanBall c hρ) ψ
  have hgi : ∫ x in eBall c ρ, vecNormSq (ψ.toH1Function.grad x) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [hgrad0] with x hx
      rw [hx]
      simp [vecNormSq, vecDot]
  rw [hgi, mul_zero] at hP'
  have hsq : Integrable (fun x => ψ.toH1Function.toFun x ^ 2) (volume.restrict (eBall c ρ)) :=
    ψ.toH1Function.memL2.integrable_sq
  have hψ0 : ∫ x in eBall c ρ, ψ.toH1Function.toFun x ^ 2 = 0 :=
    le_antisymm hP' (integral_nonneg fun x => sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hsq).mp hψ0
  filter_upwards [hz] with x hx hζ1
  have hψx : ζ x * max (u.toFun x - t) 0 = 0 := by
    have : ψ.toH1Function.toFun x ^ 2 = 0 := hx
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  rw [hζ1, one_mul] at hψx
  have := le_max_left (u.toFun x - t) 0
  rw [hψx] at this
  linarith only [this]

/-- **The weak maximum principle near the obstacle** (Section 11): `|u| ≤ t` a.e. on
`{ζ = 1}`, if `|u| ≤ t` a.e. on `{ζ ≠ 0} ∖ Z` and `∇ζ = 0` on `Z`. -/
theorem ovSup_max_principle {c : Vec d} {ρ : ℝ} (hρ : 0 < ρ) (hd : 0 < d)
    {A : Vec d → Mat d} {μ M : ℝ} (hμ : 0 < μ) (hA : IsBoundedCoercive A (eBall c ρ) μ M)
    (u : H1Function (eBall c ρ))
    (hsol : ∀ ψ : H10Function (eBall c ρ),
      ∫ x in eBall c ρ, vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) = 0)
    {ζ : Vec d → ℝ} {L : ℝ} (hζ : EucLip L ζ) (hL : 0 ≤ L) (h01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hsupp : HasCompactSupport ζ) (hsub : tsupport ζ ⊆ eBall c ρ)
    {Z : Set (Vec d)} (hZ : ∀ x ∈ Z, classicalGradient ζ x = 0)
    {t : ℝ} (ht : 0 ≤ t)
    (hbd : ∀ᵐ x ∂volume.restrict (eBall c ρ), x ∉ Z → ζ x ≠ 0 → |u x| ≤ t) :
    ∀ᵐ x ∂volume.restrict (eBall c ρ), ζ x = 1 → |u x| ≤ t := by
  have h1 := ovSup_max_principle_le hρ hd hμ hA u hsol hζ hL h01 hsupp hsub hZ ht
    (by filter_upwards [hbd] with x hx h1 h2 using (abs_le.mp (hx h1 h2)).2)
  have h2 := ovSup_max_principle_le hρ hd hμ hA (-u) (fun ψ => by
      have := hsol ψ
      have e : (fun x => vecDot (matVecMul (A x) ((-u).grad x)) (ψ.grad x)) =
          fun x => -vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) := by
        funext x
        rw [H1Function.neg_grad]
        simp only [vecDot, matVecMul, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_mul]
      rw [e, integral_neg, this, neg_zero]) hζ hL h01 hsupp hsub hZ ht
    (by filter_upwards [hbd] with x hx h1 h2 using by
          have := (abs_le.mp (hx h1 h2)).1
          show (-u).toFun x ≤ t
          rw [H1Function.neg_toFun]
          linarith only [this])
  filter_upwards [h1, h2] with x hx1 hx2 hζ1
  have a := hx1 hζ1
  have b := hx2 hζ1
  have b' : -u.toFun x ≤ t := by simpa [H1Function.neg_toFun] using b
  exact abs_le.mpr ⟨by linarith only [b'], a⟩

end IsotropicDrift.UpdateOverlap

end
