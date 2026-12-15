/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.SecondOrderBound
public import IsotropicDrift.Foundations.Neumann.Morrey
import PDEFoundation.PDE.DirichletGradientConvergence

/-!
# Scalar Neumann bounds on round templates

These are the (W^{2,p}) bounds behind the scalar lifts in Section 4 of an earlier version.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U : Set (Vec d)}

private theorem w1pNorm_le_twice_graphNorm {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (v : W1pFunction U (ENNReal.ofReal p)) :
    w1pNorm U p v ≤ ENNReal.ofReal (2 * ‖v.toW1pGraph‖) := by
  let q := ENNReal.ofReal p
  have hV : ‖v.toW1pGraph.1.1‖ = (eLpNorm v.toFun q (volumeOn U)).toReal := by
    rw [MeasureTheory.Lp.norm_def, eLpNorm_congr_ae v.coeFn_toW1pGraph_fst]
  have hG : ‖v.toW1pGraph.1.2‖ =
      (eLpNorm (fun x => vecEuclideanNorm (v.grad x)) q (volumeOn U)).toReal := by
    rw [MeasureTheory.Lp.norm_def, eLpNorm_congr_ae v.coeFn_toW1pGraph_snd,
      eLpNorm_toHilbertVecField_eq (hF :=
        (aemeasurable_pi_iff.2 fun i => (v.gradMemLp i).aemeasurable).aestronglyMeasurable)]
  have hVT := v.memLp.eLpNorm_ne_top
  have hGT := v.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_ne_top
  unfold w1pNorm w1pPairNorm
  rw [← ENNReal.ofReal_toReal hVT, ← ENNReal.ofReal_toReal hGT, ← hV, ← hG, ← ENNReal.ofReal_add
    (norm_nonneg _) (norm_nonneg _), W1pGraph.norm_eq_max]
  apply ENNReal.ofReal_le_ofReal
  linarith [le_max_left ‖v.toW1pGraph.1.1‖ ‖v.toW1pGraph.1.2‖,
    le_max_right ‖v.toW1pGraph.1.1‖ ‖v.toW1pGraph.1.2‖]

private theorem exists_unified_bound_of_coordinate_bounds {p : ℝ} (hp : 2 ≤ p)
    (h : ∀ i : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H1Function U) {f : Vec d → ℝ}
      (_ : IsWeakSolution u f 0) (hf : MemLp f (ENNReal.ofReal p) (volumeOn U)),
      ∃ v : W1pFunction U (ENNReal.ofReal p), v.toFun = (fun x => u.grad x i) ∧
        letI : Fact (1 ≤ ENNReal.ofReal p) :=
          ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
        ‖v.toW1pGraph‖ ≤ C * ‖hf.toLp f‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H1Function U) {f : Vec d → ℝ}
      (_ : IsWeakSolution u f 0) (_ : MemLp f (ENNReal.ofReal p) (volumeOn U)),
      ∀ i : Fin d, ∃ v : W1pFunction U (ENNReal.ofReal p), v.toFun = (fun x => u.grad x i) ∧
        w1pNorm U p v ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (volumeOn U) := by
  classical
  let : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
  choose C hC hB using h
  let K : ℝ := 2 * ∑ i, C i
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hC i)
  refine ⟨K, hK, fun u f hu hf i => ?_⟩
  obtain ⟨v, hv, hNorm⟩ := hB i u hu hf
  refine ⟨v, hv, (w1pNorm_le_twice_graphNorm v).trans ?_⟩
  have hSum := Finset.single_le_sum (s := Finset.univ) (fun j _ => hC j) (Finset.mem_univ i)
  have hg : 2 * ‖v.toW1pGraph‖ ≤ K * ‖hf.toLp f‖ := by
    dsimp only [K]
    calc
      _ ≤ 2 * (C i * ‖hf.toLp f‖) := mul_le_mul_of_nonneg_left hNorm (by norm_num)
      _ ≤ _ := by rw [mul_assoc]; gcongr
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← MeasureTheory.Lp.norm_toLp f hf,
    ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal hg

/-- On a centered annular template, each coordinate of the gradient has
its value and all weak derivatives bounded in (L^p) by the scalar datum. -/
theorem exists_coordinate_w1p_bound_on_roundAnnulus_zero
    (hd : 2 ≤ d) {a b p : ℝ} (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) :
    let U := roundAnnulus (0 : Vec d) a b
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H1Function U) {f : Vec d → ℝ}
      (_ : IsWeakSolution u f 0) (_ : MemLp f (ENNReal.ofReal p) (volumeOn U)),
      ∀ i : Fin d, ∃ v : W1pFunction U (ENNReal.ofReal p), v.toFun = (fun x => u.grad x i) ∧
        w1pNorm U p v ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (volumeOn U) := by
  let U := roundAnnulus (0 : Vec d) a b
  have ho : IsOpen U := isOpen_roundAnnulus ..
  have hpos : 0 < volume U :=
    ho.measure_pos volume (roundAnnulus_nonempty (by omega : 0 < d) 0 ha.le hab)
  have hb := ha.trans hab
  have htop : volume U < ∞ := (measure_mono (roundAnnulus_subset_ball 0 a hb)).trans_lt
    (isOpenBoundedConvexDomain_euclideanBall 0 hb).volume_lt_top
  obtain ⟨K, hK, hP⟩ := exists_centered_poincare_on_roundAnnulus hd ha hab
  apply exists_unified_bound_of_coordinate_bounds hp
  intro i
  exact exists_coordinate_w1p_bound_of_memW1p hp ho hpos htop (Real.sqrt_nonneg K)
    (by simpa only [Real.sq_sqrt hK] using hP 0) i
    (fun hu hf => hu.coordinate_memW1p_roundAnnulus_zero hd ha hab hp hf i)

/-- On the centered unit ball the scalar datum bounds every first
derivative in (W^{1,p}). -/
theorem exists_coordinate_w1p_bound_on_unitBall
    (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) :
    let U := euclideanBall (0 : Vec d) 1
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H1Function U) {f : Vec d → ℝ}
      (_ : IsWeakSolution u f 0) (_ : MemLp f (ENNReal.ofReal p) (volumeOn U)),
      ∀ i : Fin d, ∃ v : W1pFunction U (ENNReal.ofReal p), v.toFun = (fun x => u.grad x i) ∧
        w1pNorm U p v ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (volumeOn U) := by
  let U := euclideanBall (0 : Vec d) 1
  have hU := isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos
  have hP := centeredPoincare_sq_on_boundedConvexDomain hU
    (hasEuclideanDiameterLE_euclideanBall (0 : Vec d) one_pos)
    (by positivity) ⟨0, center_mem_euclideanBall 0 one_pos⟩
  apply exists_unified_bound_of_coordinate_bounds hp
  intro i
  exact exists_coordinate_w1p_bound_of_memW1p hp hU.isOpen (volume_euclideanBall_pos _ one_pos)
    hU.volume_lt_top (by positivity) hP i
    (fun hu hf => hu.coordinate_memW1p_euclideanBall_zero hd one_pos hp hf i)

end IsotropicDrift.Foundations.Neumann
