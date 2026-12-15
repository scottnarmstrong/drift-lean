/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.CrescentFrame
public import IsotropicDrift.Foundations.Clearing.QuantitativeParentRows
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Euclidean bounds for the completed row chart

In `ss.current.lift#shell-chart` (Section 4 of an earlier version), the normal rows are
written in a Euclidean frame before using a small perturbation of the
identity. The bounds on the physical row map use the Euclidean norm.
-/

public section

open PDE Set Filter
open scoped Topology

namespace IsotropicDrift.Foundations.Clearing

open Poincare

variable {d : ℕ}

private noncomputable def rowMap (v : Fin d → Vec d) : Vec d →L[ℝ] Vec d :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin d, (v i j) • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ)

private theorem rowMap_apply (v : Fin d → Vec d) (x : Vec d) (i : Fin d) :
    rowMap v x i = vecDot (v i) x := by
  simp only [rowMap, ContinuousLinearMap.pi_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, vecDot]

private theorem vecEuclideanNorm_rowMap_sub_le (v : Fin d → Vec d) {δ : ℝ}
    (hδ : 0 ≤ δ) (hv : ∀ i, vecEuclideanNorm (v i - basisVec i) ≤ δ)
    (x : Vec d) :
    vecEuclideanNorm (rowMap v x - x) ≤ Real.sqrt d * δ * vecEuclideanNorm x := by
  have hPi : ‖rowMap v x - x‖ ≤ δ * vecEuclideanNorm x := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hδ (vecEuclideanNorm_nonneg x))).mpr
    intro i
    rw [Real.norm_eq_abs, Pi.sub_apply, rowMap_apply,
      ← vecDot_basisVec_left i x]
    have he : vecDot (v i) x - vecDot (basisVec i) x =
        vecDot (v i - basisVec i) x := by
      simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [he]
    exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (hv i) (vecEuclideanNorm_nonneg _))
  calc
    _ ≤ Real.sqrt d * ‖rowMap v x - x‖ := vecEuclideanNorm_le_sqrt_natCast_mul_norm _
    _ ≤ Real.sqrt d * (δ * vecEuclideanNorm x) :=
      mul_le_mul_of_nonneg_left hPi (Real.sqrt_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

private theorem exists_coordEquiv_of_small_row_perturbation (v : Fin d → Vec d)
    {δ α : ℝ} (hδ : 0 ≤ δ) (hα : α ≤ 1 / 2) (hdim : Real.sqrt d * δ ≤ α)
    (hv : ∀ i, vecEuclideanNorm (v i - basisVec i) ≤ δ) :
    ∃ S : CoordEquiv d, (∀ x i, S x i = vecDot (v i) x) ∧
      ‖S.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Vec d)‖ ≤ α * Real.sqrt d ∧
      (∀ x, vecEuclideanNorm (S x) ≤ (1 + α) * vecEuclideanNorm x) ∧
      (∀ x, vecEuclideanNorm (S.symm x) ≤ 2 * vecEuclideanNorm x) := by
  let L := rowMap v
  have hα₀ : 0 ≤ α := (mul_nonneg (Real.sqrt_nonneg _) hδ).trans hdim
  have hdiff (x : Vec d) : vecEuclideanNorm (L x - x) ≤ α * vecEuclideanNorm x :=
    (vecEuclideanNorm_rowMap_sub_le v hδ hv x).trans
      (mul_le_mul_of_nonneg_right hdim (vecEuclideanNorm_nonneg x))
  have hlo (x : Vec d) : (1 - α) * vecEuclideanNorm x ≤ vecEuclideanNorm (L x) := by
    have h := vecEuclideanNorm_add_le (L x) (x - L x)
    rw [show L x + (x - L x) = x by abel, vecEuclideanNorm_sub_comm] at h
    linarith only [h, hdiff x]
  have hInjective : Function.Injective L := by
    intro x y hxy
    have hz := hlo (x - y)
    rw [map_sub, hxy, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at hz
    exact sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hz (by linarith only [hα] : 0 < 1 - α))
      (vecEuclideanNorm_nonneg _)))
  let S : CoordEquiv d := (LinearEquiv.ofInjectiveEndo L.toLinearMap hInjective).toContinuousLinearEquiv
  have hS (x : Vec d) : S x = L x := rfl
  refine ⟨S, fun x i => (congrFun (hS x) i).trans (rowMap_apply v x i), ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hα₀ (Real.sqrt_nonneg _))
    intro x
    change ‖S x - x‖ ≤ _
    rw [hS]
    calc
      _ ≤ vecEuclideanNorm (L x - x) := norm_le_vecEuclideanNorm _
      _ ≤ α * vecEuclideanNorm x := hdiff x
      _ ≤ α * (Real.sqrt d * ‖x‖) :=
        mul_le_mul_of_nonneg_left (vecEuclideanNorm_le_sqrt_natCast_mul_norm x) hα₀
      _ = _ := (mul_assoc _ _ _).symm
  · intro x
    rw [hS, show (1 + α) * vecEuclideanNorm x =
      α * vecEuclideanNorm x + vecEuclideanNorm x by ring]
    have h := vecEuclideanNorm_add_le (L x - x) x
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (hdiff x) le_rfl)
  · intro x
    have h := hlo (S.symm x)
    rw [← hS, S.apply_symm_apply] at h
    have hhalf := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - α by linarith only [hα])
      (vecEuclideanNorm_nonneg (S.symm x))
    linarith only [h, hhalf]

/-- Small Gram error and curvature give a near-identity row map. The
Euclidean deviation of the frame in `ss.current.lift#shell-chart` is
linear in the off-diagonal Gram bound before any hierarchy is chosen. -/
theorem exists_fixed_chart_of_small_gram_quantitative {V : Set ((Vec d →L[ℝ] Vec d) × Vec d)}
    (hV : V ∈ 𝓝 (ContinuousLinearMap.id ℝ (Vec d), (0 : Vec d))) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ → ∀ (I : Finset (Fin d)) (v : I → Vec d) (β : Vec d),
      (∀ i, vecEuclideanNorm (v i) = 1) →
      (Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε) →
      vecEuclideanNorm β ≤ ε₀ →
      ∃ e T : CoordEquiv d,
        (∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x) ∧
        (((e.symm.trans T).toContinuousLinearMap, β) ∈ V) ∧
        (∀ i : I, ∀ x, T x i.val = vecDot (v i) x) ∧
        (∀ x, vecEuclideanNorm (T x) ≤ 3 * vecEuclideanNorm x) ∧
        (∀ x, vecEuclideanNorm (T.symm x) ≤ 3 * vecEuclideanNorm x) ∧
        vecEuclideanNorm β ≤ 3 ∧ vecNormSq (T.symm β) ≤ (1 / 8 : ℝ) ^ 2 ∧
        ∀ x, vecEuclideanNorm ((e.symm.trans T) x - x) ≤ C * ε * vecEuclideanNorm x := by
  classical
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  let D := max 1 (Real.sqrt (d : ℝ))
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let α := min (1 / 2 : ℝ) (r / (2 * D))
  have hα : 0 < α := lt_min (by norm_num) (div_pos hr (by positivity))
  have hαr : α * Real.sqrt d < r := by
    have h₁ := mul_le_mul_of_nonneg_left (show Real.sqrt d ≤ D from le_max_right _ _) hα.le
    have h₂ : α * D ≤ r / 2 := by
      have h : α * (2 * D) ≤ r :=
        (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hD)).mp (min_le_right _ _)
      linarith only [show α * (2 * D) = 2 * (α * D) by ring, h]
    exact (h₁.trans h₂).trans_lt (half_lt_self hr)
  let δ := α / D
  have hδ : 0 < δ := div_pos hα hD
  have hdim : Real.sqrt d * δ ≤ α := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (show Real.sqrt d ≤ D from le_max_right _ _) hδ.le).trans_eq
      (div_mul_cancel₀ _ hD.ne')
  choose ε C hε hC hgood using fun I : Finset (Fin d) => exists_quantitative_orthonormal_rows I
  let C₀ : ℝ := 1 + ∑ I, C I
  have hCle (I : Finset (Fin d)) : C I ≤ C₀ := by
    have h := Finset.single_le_sum (f := C)
      (fun I _ => (hC I).le) (Finset.mem_univ I)
    dsimp only [C₀]
    linarith only [h]
  have hC₀ : 0 < C₀ := (hC ∅).trans_le (hCle ∅)
  have hNonempty : (Finset.univ.image ε).Nonempty :=
    Finset.image_nonempty.mpr Finset.univ_nonempty
  let ε₀ := (Finset.univ.image ε).min' hNonempty
  have hε₀ : 0 < ε₀ := by
    obtain ⟨I, _, hI⟩ := Finset.mem_image.mp (Finset.min'_mem _ hNonempty)
    have hI' : ε I = ε₀ := hI
    exact hI' ▸ hε I
  let η := min (min ε₀ (δ / C₀)) (min (r / 2) (1 / 16 : ℝ))
  refine ⟨η, Real.sqrt d * C₀, lt_min (lt_min hε₀ (div_pos hδ hC₀))
    (lt_min (half_pos hr) (by norm_num)), mul_nonneg (Real.sqrt_nonneg _) hC₀.le, ?_⟩
  intro q hq hqη I v β hv hgram hβ
  have hηI : η ≤ ε I :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans
      (Finset.min'_le (Finset.univ.image ε) _ (Finset.mem_image_of_mem _ (Finset.mem_univ I)))
  obtain ⟨w, hw, horth, hnear⟩ := hgood I hq (hqη.trans hηI) v hv hgram
  have hRowSmall : C₀ * q ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hC₀).mp (hqη.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨e, he, hframe⟩ := exists_euclidean_frame_of_orthonormal_rows I w hw horth
  let rows (i : Fin d) := if hi : i ∈ I then e (v ⟨i, hi⟩) else basisVec i
  have hrows (i : Fin d) : vecEuclideanNorm (rows i - basisVec i) ≤ C₀ * q := by
    by_cases hi : i ∈ I
    · let j : I := ⟨i, hi⟩
      rw [show rows i = e (v j) from dite_eq_left hi,
        ← show e (w j) = basisVec i from hframe j, ← map_sub, he]
      rw [vecEuclideanNorm_sub_comm]
      exact (hnear j).trans (mul_le_mul_of_nonneg_right (hCle I) hq)
    · rw [show rows i = basisVec i from dite_eq_right hi, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg hC₀.le hq
  obtain ⟨S, hS, hSid, hSn, hSi⟩ :=
    exists_coordEquiv_of_small_row_perturbation rows hδ.le (min_le_left _ _) hdim
      (fun i => (hrows i).trans hRowSmall)
  let T := e.trans S
  have hT (x : Vec d) : T x = S (e x) := rfl
  have hTi (x : Vec d) : T.symm x = e.symm (S.symm x) := rfl
  have hβr : vecEuclideanNorm β ≤ r / 2 :=
    hβ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβs : vecEuclideanNorm β ≤ 1 / 16 :=
    hβ.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨e, T, he, hrV ?_, ?_, ?_, ?_, hβs.trans (by norm_num), ?_, ?_⟩
  · have hEq : (e.symm.trans T).toContinuousLinearMap = S.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro x
      change T (e.symm x) = S x
      rw [hT, e.apply_symm_apply]
    rw [hEq, Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_zero_right]
    exact max_lt_iff.mpr ⟨hSid.trans_lt hαr,
      ((norm_le_vecEuclideanNorm _).trans hβr).trans_lt (half_lt_self hr)⟩
  · intro i x
    rw [hT, hS, show rows i.val = e (v i) from dite_eq_left i.property,
      vecDot_map_of_euclideanNorm e he]
  · intro x
    rw [hT]
    refine (hSn (e x)).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right (by
      have h : α ≤ 1 / 2 := min_le_left _ _
      linarith only [h]) (vecEuclideanNorm_nonneg x)
  · intro x
    rw [hTi, vecEuclideanNorm_symm_eq_of_euclideanNorm e he]
    exact (hSi x).trans (mul_le_mul_of_nonneg_right (by norm_num) (vecEuclideanNorm_nonneg x))
  · rw [← vecEuclideanNorm_sq, hTi, vecEuclideanNorm_symm_eq_of_euclideanNorm e he]
    exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _)
      ((hSi β).trans (by linarith only [hβs])) _
  · intro x
    have heq : (e.symm.trans T) x = rowMap rows x := by
      change T (e.symm x) = rowMap rows x
      rw [hT, e.apply_symm_apply]
      funext i
      exact (hS x i).trans (rowMap_apply rows x i).symm
    rw [heq, mul_assoc (Real.sqrt d) C₀ q]
    exact vecEuclideanNorm_rowMap_sub_le rows (mul_nonneg hC₀.le hq) hrows x

/-- Small Gram error and curvature give a genuinely near-identity row map
in a Euclidean frame and uniform Euclidean bounds in physical coordinates. -/
theorem exists_fixed_chart_of_small_gram {V : Set ((Vec d →L[ℝ] Vec d) × Vec d)}
    (hV : V ∈ 𝓝 (ContinuousLinearMap.id ℝ (Vec d), (0 : Vec d))) :
    ∃ ε > 0, ∀ (I : Finset (Fin d)) (v : I → Vec d) (β : Vec d),
      (∀ i, vecEuclideanNorm (v i) = 1) →
      (Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε) →
      vecEuclideanNorm β ≤ ε →
      ∃ e T : CoordEquiv d,
        (∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x) ∧
        (((e.symm.trans T).toContinuousLinearMap, β) ∈ V) ∧
        (∀ i : I, ∀ x, T x i.val = vecDot (v i) x) ∧
        (∀ x, vecEuclideanNorm (T x) ≤ 3 * vecEuclideanNorm x) ∧
        (∀ x, vecEuclideanNorm (T.symm x) ≤ 3 * vecEuclideanNorm x) ∧
        vecEuclideanNorm β ≤ 3 ∧ vecNormSq (T.symm β) ≤ (1 / 8 : ℝ) ^ 2 := by
  obtain ⟨ε, _, hε, _, h⟩ := exists_fixed_chart_of_small_gram_quantitative hV
  refine ⟨ε, hε, fun I v β hv hGram hβ => ?_⟩
  obtain ⟨e, T, he, hNear, hRow, hT, hInv, hβ₀, hsmall, _⟩ :=
    h hε.le le_rfl I v β hv hGram hβ
  exact ⟨e, T, he, hNear, hRow, hT, hInv, hβ₀, hsmall⟩

end IsotropicDrift.Foundations.Clearing
