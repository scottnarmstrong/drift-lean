/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basis
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Column divergence along a dilation ray

The coordinate homotopy identity for (e.homotopy.kernel) and (e.homotopy)
from Sections 2 and 4. This is the smooth ray calculation behind
Costabel–McIntosh (3.11) and (3.14).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- An affine dilation along the ray from `y` through `x`. -/
def dilationRay {d : ℕ} (y x : Vec d) (t : ℝ) : Vec d := y + t • (x - y)

/-- The weighted skew integrand whose negative average is used in
(e.homotopy.kernel). -/
def skewRayIntegrand {d : ℕ} (J : Vec d → Vec d) (y : Vec d) (t : ℝ)
    (x : Vec d) (i j : Fin d) : ℝ :=
  t ^ (d - 2) * ((x i - y i) * J (dilationRay y x t) j -
    (x j - y j) * J (dilationRay y x t) i)

private def coord {d : ℕ} (i : Fin d) : Vec d →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

private theorem hasFDerivAt_centeredCoord {d : ℕ} (i : Fin d) (x y : Vec d) :
    HasFDerivAt (fun w : Vec d => w i - y i) (coord i) x := by
  have h := (coord i).hasFDerivAt.sub (hasFDerivAt_const (x := x) (c := y i))
  rw [sub_zero] at h
  exact h

private theorem hasFDerivAt_dilationRay {d : ℕ} (y x : Vec d) (t : ℝ) :
    HasFDerivAt (fun w => dilationRay y w t) (t • ContinuousLinearMap.id ℝ (Vec d)) x := by
  have hId : HasFDerivAt (fun w : Vec d => w - y) (ContinuousLinearMap.id ℝ (Vec d)) x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (x := x) (c := y))
    rw [sub_zero] at h
    exact h
  have h := (hasFDerivAt_const (x := x) (c := y)).add (hId.const_smul t)
  rw [zero_add] at h
  exact h

private theorem fderiv_skewRayIntegrand_apply {d : ℕ} {J : Vec d → Vec d}
    (hJ : Differentiable ℝ J) (y x : Vec d) (t : ℝ) (i j : Fin d) :
    fderiv ℝ (fun w => skewRayIntegrand J y t w i j) x (basisVec i) =
    t ^ (d - 2) * (
      J (dilationRay y x t) j +
      (x i - y i) * (t * (fderiv ℝ J (dilationRay y x t) (basisVec i)) j) -
      ((if i = j then 1 else 0) * J (dilationRay y x t) i +
      (x j - y j) * (t * (fderiv ℝ J (dilationRay y x t) (basisVec i)) i))) := by
  let L := (fderiv ℝ J (dilationRay y x t)).comp (t • ContinuousLinearMap.id ℝ (Vec d))
  have hcomp : HasFDerivAt (fun w => J (dilationRay y w t)) L x :=
    (hJ _).hasFDerivAt.comp x (hasFDerivAt_dilationRay y x t)
  have hcomponent (k : Fin d) : HasFDerivAt (fun w => J (dilationRay y w t) k)
      ((coord k).comp L) x := (coord k).hasFDerivAt.comp x hcomp
  have hleft := (hasFDerivAt_centeredCoord i x y).mul (hcomponent j)
  have hright := (hasFDerivAt_centeredCoord j x y).mul (hcomponent i)
  have hd := ((hleft.sub hright).const_mul (t ^ (d - 2))).fderiv
  change fderiv ℝ _ x = _ at hd
  have hcalc := congrArg (fun F : Vec d →L[ℝ] ℝ => F (basisVec i)) hd
  change fderiv ℝ (fun w => skewRayIntegrand J y t w i j) x (basisVec i) = _ at hcalc
  rw [hcalc]
  simp only [L, smul_apply, sub_apply,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul, coord, ContinuousLinearMap.proj_apply, basisVec_apply,
    ↓reduceIte]
  have hite : (if j = i then (1 : ℝ) else 0) = (if i = j then 1 else 0) := by
    by_cases h : i = j <;> simp [h, eq_comm]
  rw [hite]
  ring

/-- Column divergence of the weighted ray integrand is the time derivative
of the rescaled current, with the explicit correction for nonzero divergence. -/
theorem column_divergence_skewRayIntegrand {d : ℕ} (hd : 2 ≤ d)
    {J : Vec d → Vec d} (hJ : Differentiable ℝ J) (y x : Vec d) (t : ℝ) (j : Fin d) :
    (∑ i : Fin d, fderiv ℝ (fun w => skewRayIntegrand J y t w i j) x (basisVec i)) =
      deriv (fun s => s ^ (d - 1) * J (dilationRay y x s) j) t -
        t ^ (d - 1) * (x j - y j) *
          ∑ i : Fin d, (fderiv ℝ J (dilationRay y x t) (basisVec i)) i := by
  let D := fderiv ℝ J (dilationRay y x t)
  have htime : HasDerivAt (fun s => dilationRay y x s) (x - y) t := by
    have h := (hasDerivAt_const t y).add ((hasDerivAt_id t).smul_const (x - y))
    rw [one_smul, zero_add] at h
    exact h
  have hJt : HasDerivAt (fun s => J (dilationRay y x s) j) (D (x - y) j) t :=
    ((coord j).hasFDerivAt.comp _ (hJ _).hasFDerivAt).comp_hasDerivAt t htime
  have hpow : HasDerivAt (fun s => s ^ (d - 1) * J (dilationRay y x s) j)
      ((↑(d - 1) * t ^ (d - 1 - 1)) * J (dilationRay y x t) j +
        t ^ (d - 1) * D (x - y) j) t :=
    (hasDerivAt_pow (d - 1) t).mul hJt
  rw [hpow.deriv]
  have hD : D (x - y) j = ∑ i : Fin d, (x i - y i) * D (basisVec i) j := by
    conv_lhs => rw [← sum_smul_basisVec (x - y)]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hdelta : (∑ i : Fin d, (if i = j then (1 : ℝ) else 0) * J (dilationRay y x t) i) =
      J (dilationRay y x t) j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  have hexp : d - 1 = (d - 2) + 1 := by omega
  have hnat : d - 1 - 1 = d - 2 := by omega
  simp_rw [fderiv_skewRayIntegrand_apply hJ]
  change (∑ i : Fin d, t ^ (d - 2) * (
      J (dilationRay y x t) j + (x i - y i) * (t * D (basisVec i) j) -
      ((if i = j then 1 else 0) * J (dilationRay y x t) i +
        (x j - y j) * (t * D (basisVec i) i)))) = _
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdelta]
  have hfirst (i : Fin d) : (x i - y i) * (t * D (basisVec i) j) =
      t * ((x i - y i) * D (basisVec i) j) := by ring
  have hsecond (i : Fin d) : (x j - y j) * (t * D (basisVec i) i) =
      ((x j - y j) * t) * D (basisVec i) i := by ring
  simp_rw [hfirst, hsecond, ← Finset.mul_sum]
  rw [hD, hnat, Nat.cast_sub (by omega : 1 ≤ d)]
  rw [hexp, pow_succ]
  push_cast
  ring

private theorem fderiv_integral_comp_prodMk {d : ℕ}
    {F : Vec d × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x v : Vec d) {T : ℝ} (hT : 1 ≤ T) :
    fderiv ℝ (fun x' => ∫ t in (1 : ℝ)..T, F (x', t)) x v =
      ∫ t in (1 : ℝ)..T, fderiv ℝ (fun x' => F (x', t)) x v := by
  simp only [intervalIntegral.integral_of_le hT]
  let μ := (volume : Measure ℝ).restrict (Ioc 1 T)
  let F' (x' : Vec d) (t : ℝ) :=
    (fderiv ℝ F (x', t)).comp (ContinuousLinearMap.inl ℝ (Vec d) ℝ)
  have hc : Continuous (fun p : Vec d × ℝ => F' p.1 p.2) := by
    exact Continuous.clm_comp (hF.continuous_fderiv one_ne_zero) continuous_const
  have hd (x' : Vec d) (t : ℝ) : HasFDerivAt (fun w => F (w, t)) (F' x' t) x' :=
    ((hF.differentiable (by norm_num)) _).hasFDerivAt.comp x' (hasFDerivAt_prodMk_left x' t)
  have hcompact := (isCompact_closedBall x (1 : ℝ)).prod (isCompact_Icc (α := ℝ) (a := 1) (b := T))
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
  have hi (x' : Vec d) : Integrable (fun t => F (x', t)) μ :=
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_Icc (a := (1 : ℝ)) (b := T)) |>.mono_set Ioc_subset_Icc_self
  have hi' : Integrable (F' x) μ :=
    (hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_Icc (a := (1 : ℝ)) (b := T)) |>.mono_set Ioc_subset_Icc_self
  have hbound : ∀ᵐ t ∂μ, ∀ w ∈ Metric.closedBall x 1, ‖F' w t‖ ≤ C :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht w hw =>
      hC (w, t) ⟨hw, Ioc_subset_Icc_self ht⟩
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w t => F (w, t)) (F' := F')
    (Metric.closedBall_mem_nhds x (by norm_num))
    (Filter.Eventually.of_forall fun w => (hi w).aestronglyMeasurable)
    (hi x) hi'.aestronglyMeasurable hbound (integrable_const C)
    (ae_of_all μ fun t w _ => hd w t)
  rw [hdiff.fderiv, ContinuousLinearMap.integral_apply hi']
  simp only [(hd x _).fderiv]
  rfl

/-- The finite ray potential with the sign for column divergence. -/
noncomputable def truncatedSkewRay {d : ℕ} (J : Vec d → Vec d) (y : Vec d) (T : ℝ)
    (x : Vec d) (i j : Fin d) : ℝ :=
  -∫ t in (1 : ℝ)..T, skewRayIntegrand J y t x i j

/-- The finite ray potential inverts column divergence up to the far endpoint.
This is the pre-limit identity in the proof of Section 4 of an earlier version (e.homotopy). -/
theorem column_divergence_truncatedSkewRay {d : ℕ} (hd : 2 ≤ d)
    {J : Vec d → Vec d} (hJ : ContDiff ℝ 1 J)
    (hdiv : ∀ z, ∑ i : Fin d, (fderiv ℝ J z (basisVec i)) i = 0)
    (y x : Vec d) {T : ℝ} (hT : 1 ≤ T) (j : Fin d) :
    (∑ i : Fin d, fderiv ℝ (fun w => truncatedSkewRay J y T w i j) x (basisVec i)) =
      J x j - T ^ (d - 1) * J (dilationRay y x T) j := by
  have hF (i : Fin d) : ContDiff ℝ 1 (fun p : Vec d × ℝ => skewRayIntegrand J y p.2 p.1 i j) := by
    unfold skewRayIntegrand dilationRay
    fun_prop
  have hterm (i : Fin d) :
      fderiv ℝ (fun w => truncatedSkewRay J y T w i j) x (basisVec i) =
        -(∫ t in (1 : ℝ)..T, fderiv ℝ (fun w => skewRayIntegrand J y t w i j) x (basisVec i)) := by
    change fderiv ℝ (fun w => -∫ t in (1 : ℝ)..T, skewRayIntegrand J y t w i j) x _ = _
    let f : Vec d → ℝ := fun w => ∫ t in (1 : ℝ)..T, skewRayIntegrand J y t w i j
    change fderiv ℝ (-f) x (basisVec i) = _
    rw [fderiv_neg, neg_apply]
    exact congrArg Neg.neg (fderiv_integral_comp_prodMk (hF i) x (basisVec i) hT)
  have hint (i : Fin d) : IntervalIntegrable
      (fun t => fderiv ℝ (fun w => skewRayIntegrand J y t w i j) x (basisVec i))
      volume 1 T := by
    let F : Vec d × ℝ → ℝ := fun p => skewRayIntegrand J y p.2 p.1 i j
    have hFC : ContDiff ℝ 1 F := hF i
    have hdiff (t : ℝ) :
        fderiv ℝ (fun w => skewRayIntegrand J y t w i j) x (basisVec i) =
          fderiv ℝ F (x, t) (basisVec i, 0) := by
      have h := ((hFC.differentiable one_ne_zero (x, t)).hasFDerivAt).comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
      exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) h.fderiv
    simp_rw [hdiff]
    exact ((hFC.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id) |>.clm_apply
        (continuous_const (y := (basisVec i, 0)))).intervalIntegrable 1 T
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib]
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hint i)]
  simp_rw [column_divergence_skewRayIntegrand hd (hJ.differentiable (by norm_num)),
    hdiv, mul_zero, sub_zero]
  have ht : ContDiff ℝ 1 (fun t => t ^ (d - 1) * J (dilationRay y x t) j) := by
    unfold dilationRay
    fun_prop
  rw [intervalIntegral.integral_deriv_of_contDiffOn_Icc ht.contDiffOn hT]
  simp [dilationRay]

end IsotropicDrift.Foundations.DeRham
