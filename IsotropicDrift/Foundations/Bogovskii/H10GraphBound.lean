/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.ZeroBoundaryGradientRange
public import PDEFoundation.Sobolev.H1.ZeroExtension
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Coordinate derivative bounds in the zero-boundary graph

The existing Poincaré inequality converts the coordinate
derivative estimates into an operator bound on the complete graph.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- A bound on each gradient coordinate controls the Euclidean
(L^2) norm of the gradient in the zero-boundary graph. -/
theorem norm_gradient_h10_le_of_coord {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (u : H10Function U) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hcoord : ∀ j : Fin d, eLpNorm (fun x => u.toH1Function.grad x j) 2 (volumeOn U) ≤ B) :
    ‖w10pGradientCLM 2 hU (u.toH10Graph hU)‖ ≤ d * B.toReal := by
  let F := w10pGradientCLM 2 hU (u.toH10Graph hU)
  have hF : F = u.toH1Function.toW1pFunction.toW1pGraph.1.2 := rfl
  have hFae (j : Fin d) :
      (fun x => F x j) =ᵐ[volumeOn U] fun x => u.toH1Function.grad x j := by
    rw [hF]
    exact u.toH1Function.toW1pFunction.gradMemLp.coeFn_toHilbertVectorLp_apply j
  have hFcoord (j : Fin d) : AEStronglyMeasurable (fun x => F x j) (volumeOn U) :=
    (u.toH1Function.gradMemL2 j).aestronglyMeasurable.congr (hFae j).symm
  have hnorm : eLpNorm F 2 (volumeOn U) ≤ (d : ℝ≥0∞) * B := by
    calc
      _ ≤ eLpNorm (fun x => ∑ j : Fin d, |F x j|) 2 (volumeOn U) := by
        apply eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
        filter_upwards with x
        rw [HilbertVec.norm_eq_vecEuclideanNorm, Real.norm_eq_abs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        exact vecEuclideanNorm_le_sum_abs (F x).toVec
      _ ≤ ∑ j : Fin d, eLpNorm (fun x => |F x j|) 2 (volumeOn U) := by
        rw [← Finset.sum_fn]
        exact eLpNorm_sum_le (by norm_num)
      _ = ∑ j : Fin d, eLpNorm (fun x => u.toH1Function.grad x j) 2 (volumeOn U) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [← Real.norm_eq_abs]
        rw [eLpNorm_norm _ (hFcoord j), eLpNorm_congr_ae (hFae j)]
      _ ≤ (d : ℝ≥0∞) * B := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum fun j _ => hcoord j :
            (∑ j : Fin d, eLpNorm (fun x => u.toH1Function.grad x j) 2 (volumeOn U)) ≤
              ∑ _j : Fin d, B)
  rw [show ‖w10pGradientCLM 2 hU (u.toH10Graph hU)‖ = ‖F‖ by rfl,
    Lp.norm_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) hB) hnorm).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast])

/-- Extending a zero-boundary representative by zero preserves its
quotient graph norm. -/
theorem norm_h10Graph_zeroExtend_eq {d : ℕ} {U V : Set (Vec d)}
    (hV : IsOpen V) (hU : IsOpen U) (hUV : U ⊆ V) (w : H10Function U) :
    ‖(w.zeroExtend hV hU hUV).toH10Graph hV‖ = ‖w.toH10Graph hU‖ := by
  let u := w.toH1Function.toW1pFunction
  let v := (w.zeroExtend hV hU hUV).toH1Function.toW1pFunction
  have hv : v.toFun = U.indicator u.toFun := H10Function.zeroExtend_toFun hV hU hUV w
  have hg : toHilbertVecField v.grad = U.indicator (toHilbertVecField u.grad) := by
    have h := H10Function.zeroExtend_grad hV hU hUV w
    change v.grad = U.indicator u.grad at h
    rw [h]
    funext x
    by_cases hx : x ∈ U <;> simp [toHilbertVecField, Vec.toHilbertVec, hx]
  have hm : (volumeOn V).restrict U = volumeOn U := by
    rw [volumeOn, Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr hUV]
  have hfun : ‖v.toW1pGraph.1.1‖ = ‖u.toW1pGraph.1.1‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae v.coeFn_toW1pGraph_fst,
      eLpNorm_congr_ae u.coeFn_toW1pGraph_fst, hv,
      eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet, hm]
  have hgrad : ‖v.toW1pGraph.1.2‖ = ‖u.toW1pGraph.1.2‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae v.coeFn_toW1pGraph_snd,
      eLpNorm_congr_ae u.coeFn_toW1pGraph_snd, hg,
      eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet, hm]
  change ‖v.toW1pGraph‖ = ‖u.toW1pGraph‖
  rw [W1pGraph.norm_eq_max, W1pGraph.norm_eq_max, hfun, hgrad]

/-- On a bounded convex domain, a coordinate derivative bound
controls the full (H^1_0) graph norm. -/
theorem norm_h10Graph_le_of_coord {d : ℕ} (hd : 0 < d) {U : Set (Vec d)} {D : ℝ}
    (hU : IsOpenBoundedConvexDomain U) (hdiam : HasEuclideanDiameterLE U D) (hD : 0 ≤ D)
    (u : H10Function U) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hcoord : ∀ j : Fin d, eLpNorm (fun x => u.toH1Function.grad x j) 2 (volumeOn U) ≤ B) :
    ‖u.toH10Graph hU.isOpen‖ ≤ (max (((2 : ℝ) ^ d + 1) * D) 1 * d) * B.toReal := by
  have hp := W10pGraph.norm_le_max_two_pow_add_one_mul_diameter_one_mul_gradient
    hd hU hdiam hD (q := 2) (by norm_num)
  have hP' : ‖u.toH10Graph hU.isOpen‖ ≤ max (((2 : ℝ) ^ d + 1) * D) 1 *
      ‖w10pGradientCLM 2 hU.isOpen (u.toH10Graph hU.isOpen)‖ := by
    have hp' (p : ℝ≥0∞) (h : p = ENNReal.ofReal 2) [Fact (1 ≤ p)]
        (z : W10pGraph (p := p) hU.isOpen) :
        ‖z‖ ≤ max (((2 : ℝ) ^ d + 1) * D) 1 * ‖w10pGradientCLM p hU.isOpen z‖ := by
      subst p
      exact hp z
    exact hp' 2 (by norm_num) (u.toH10Graph hU.isOpen)
  refine hP'.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_gradient_h10_le_of_coord hU.isOpen u hB hcoord)
    (zero_le_one.trans (le_max_right _ _))

/-- A bounded convex enclosing domain gives the same graph estimate on
any open subset, using the zero extension. -/
theorem norm_h10Graph_le_of_coord_subset {d : ℕ} (hd : 0 < d)
    {U V : Set (Vec d)} {D : ℝ} (hU : IsOpen U) (hV : IsOpenBoundedConvexDomain V)
    (hUV : U ⊆ V) (hdiam : HasEuclideanDiameterLE V D) (hD : 0 ≤ D)
    (u : H10Function U) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hcoord : ∀ j : Fin d, eLpNorm (fun x => u.grad x j) 2 (volumeOn U) ≤ B) :
    ‖u.toH10Graph hU‖ ≤ (max (((2 : ℝ) ^ d + 1) * D) 1 * d) * B.toReal := by
  let v := u.zeroExtend hV.isOpen hU hUV
  rw [← norm_h10Graph_zeroExtend_eq hV.isOpen hU hUV u]
  refine norm_h10Graph_le_of_coord hd hV hdiam hD v hB fun j => ?_
  have he : (fun x => v.grad x j) = U.indicator (fun x => u.grad x j) := by
    have hg := H10Function.zeroExtend_grad hV.isOpen hU hUV u
    change v.grad = _ at hg
    rw [hg]
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet,
    volumeOn, Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr hUV]
  exact hcoord j

/-- Each native gradient coordinate is controlled by the full zero-boundary graph norm. -/
theorem grad_coord_eLpNorm_toReal_le_h10Graph {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (w : H10Function U) (j : Fin d) :
    (eLpNorm (fun x => w.grad x j) 2 (volumeOn U)).toReal ≤
      ‖w.toH10Graph hU‖ := by
  let W := w10pGradientCLM 2 hU (w.toH10Graph hU)
  have hW : W = w.toH1Function.toW1pFunction.toW1pGraph.1.2 := rfl
  have hWae : (fun x => W x j) =ᵐ[volumeOn U] fun x => w.grad x j := by
    rw [hW]
    exact w.toH1Function.toW1pFunction.gradMemLp.coeFn_toHilbertVectorLp_apply j
  have hm : AEStronglyMeasurable (fun x => W x j) (volumeOn U) :=
    (w.gradMemL2 j).aestronglyMeasurable.congr hWae.symm
  rw [← eLpNorm_congr_ae hWae]
  have hle : eLpNorm (fun x => W x j) 2 (volumeOn U) ≤ eLpNorm W 2 (volumeOn U) := by
    apply eLpNorm_mono hm
    intro x
    rw [Real.norm_eq_abs, HilbertVec.norm_eq_vecEuclideanNorm]
    exact abs_apply_le_vecEuclideanNorm _ _
  refine (ENNReal.toReal_mono (Lp.memLp W).eLpNorm_ne_top hle).trans ?_
  rw [← Lp.norm_def]
  change ‖(w.toH10Graph hU).1.1.2‖ ≤ ‖(w.toH10Graph hU).1.1‖
  exact norm_snd_le _

end IsotropicDrift.Foundations.Bogovskii
