/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.FixedOrthonormalRows
import PDEFoundation.Sobolev.H1.GraphPairing

/-! # Quantitative orthonormalization of parent normals

Graph node `ss.current.lift#shell-chart`, Section 4 of an earlier version. Each step projects
onto the orthogonal complement of the first row and renormalizes.
-/

public section

open PDE
open scoped InnerProductSpace

namespace IsotropicDrift.Foundations.Clearing

private theorem normalize_projected_rows {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {a : X} (ha : ‖a‖ = 1) (v : Fin m → X) (hv : ∀ i, ‖v i‖ = 1)
    {ε : ℝ} (_hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hpair : ∀ i, |⟪a, v i⟫_ℝ| ≤ ε)
    (hGram : Pairwise fun i j => |⟪v i, v j⟫_ℝ| ≤ ε) :
    ∃ w : Fin m → X, (∀ i, ‖w i‖ = 1) ∧
      (Pairwise fun i j => |⟪w i, w j⟫_ℝ| ≤ 5 * ε) ∧
      (∀ i, ‖w i - v i‖ ≤ 2 * ε) ∧
      (∀ i, ⟪w i, a⟫_ℝ = 0) ∧
      ∀ z : X, ⟪a, z⟫_ℝ = 0 → (∀ i, ⟪v i, z⟫_ℝ = 0) → ∀ i, ⟪w i, z⟫_ℝ = 0 := by
  let u (i : Fin m) := v i - ⟪a, v i⟫_ℝ • a
  let w (i : Fin m) := ‖u i‖⁻¹ • u i
  have huv (i : Fin m) : ‖u i - v i‖ ≤ ε := by
    rw [show u i - v i = -(⟪a, v i⟫_ℝ • a) by dsimp only [u]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, ha, mul_one]
    exact hpair i
  have hdiff (i : Fin m) : |‖u i‖ - 1| ≤ ε := by
    rw [← hv i]
    exact (abs_norm_sub_norm_le _ _).trans (huv i)
  have hu (i : Fin m) : 0 < ‖u i‖ := by
    have h := (abs_le.mp (hdiff i)).1
    linarith only [h, hε']
  have hw (i : Fin m) : ‖w i‖ = 1 := by
    rw [show w i = ‖u i‖⁻¹ • u i from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (hu i).le), inv_mul_cancel₀ (hu i).ne']
  have hwu (i : Fin m) : ‖w i - u i‖ ≤ ε := by
    have he : w i - u i = (‖u i‖⁻¹ - 1) • u i := by
      rw [sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg (u i)),
      ← abs_mul, abs_of_nonneg (norm_nonneg (u i))]
    rw [sub_mul, inv_mul_cancel₀ (hu i).ne', one_mul, abs_sub_comm]
    exact hdiff i
  have hwv (i : Fin m) : ‖w i - v i‖ ≤ 2 * ε := by
    have h := norm_sub_le_norm_sub_add_norm_sub (w i) (u i) (v i)
    linarith only [h, hwu i, huv i]
  refine ⟨w, hw, ?_, hwv, ?_, ?_⟩
  · intro i j hij
    have h₁ := abs_real_inner_le_norm (w i - v i) (w j)
    have h₂ := abs_real_inner_le_norm (v i) (w j - v j)
    rw [hw j, mul_one] at h₁
    rw [hv i, one_mul] at h₂
    calc
      _ = |⟪w i - v i, w j⟫_ℝ + ⟪v i, w j - v j⟫_ℝ + ⟪v i, v j⟫_ℝ| := by
        rw [inner_sub_left, inner_sub_right]
        ring_nf
      _ ≤ |⟪w i - v i, w j⟫_ℝ| + |⟪v i, w j - v j⟫_ℝ| + |⟪v i, v j⟫_ℝ| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by linarith only [h₁, h₂, hwv i, hwv j, hGram hij]
  · intro i
    dsimp only [w, u]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ha, one_pow, mul_one, real_inner_comm (v i) a, sub_self, mul_zero]
  · intro z hz hz' i
    dsimp only [w, u]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hz, hz' i, mul_zero, sub_zero, mul_zero]

private theorem exists_row_orthonormalization_bound (m : ℕ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X],
        ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
        ∀ v : Fin m → X, (∀ i, ‖v i‖ = 1) →
        (Pairwise fun i j => |⟪v i, v j⟫_ℝ| ≤ ε) →
        ∃ w : Fin m → X, Orthonormal ℝ w ∧ (∀ i, ‖w i - v i‖ ≤ C * ε) ∧
          ∀ z : X, (∀ i, ⟪v i, z⟫_ℝ = 0) → ∀ i, ⟪w i, z⟫_ℝ = 0 := by
  induction m with
  | zero =>
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro X _ _ ε hε hsmall v hv hpair
    exact ⟨v, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨ε₀, C, hε₀, hC, hi⟩ := ih
    refine ⟨min (1 / 2) (ε₀ / 5), 5 * C + 2, lt_min (by norm_num) (by positivity),
      by positivity, ?_⟩
    intro X _ _ ε hε hε' v hv hvGram
    let a := v 0
    let v' (i : Fin m) := v i.succ
    have hp (i : Fin m) : |⟪a, v' i⟫_ℝ| ≤ ε :=
      hvGram (Fin.succ_ne_zero i).symm
    have hg : Pairwise fun i j : Fin m => |⟪v' i, v' j⟫_ℝ| ≤ ε :=
      fun _ _ hij => hvGram (Fin.succ_injective m |>.ne hij)
    obtain ⟨u, hu, hg', hclose, hperp, hspan⟩ := normalize_projected_rows (hv 0) v'
      (fun i => hv i.succ) hε (hε'.trans (min_le_left _ _)) hp hg
    have hsmall : 5 * ε ≤ ε₀ := by
      have h := hε'.trans (min_le_right _ _)
      linarith only [h]
    obtain ⟨w, hw, hnear, hwspan⟩ := hi (by positivity : 0 ≤ 5 * ε) hsmall u hu hg'
    let w' : Fin (m + 1) → X := Fin.cons a w
    have hwa (i : Fin m) : ⟪w i, a⟫_ℝ = 0 := hwspan a hperp i
    refine ⟨w', ⟨?_, ?_⟩, ?_, ?_⟩
    · refine Fin.cases ?_ fun i => ?_
      · simpa only [w', Fin.cons_zero] using hv 0
      · simpa only [w', Fin.cons_succ] using hw.1 i
    · intro i j hne
      revert hne
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
        simpa only [w', Fin.cons_zero, Fin.cons_succ, real_inner_comm a (w j)] using hwa j
      · refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
        · simpa only [w', Fin.cons_zero, Fin.cons_succ] using hwa i
        · simpa only [w', Fin.cons_succ] using hw.2 (fun he => h (congrArg Fin.succ he))
    · refine Fin.cases ?_ (fun i => ?_)
      · simp only [w', Fin.cons_zero, a, sub_self, norm_zero]
        positivity
      · simp only [w', Fin.cons_succ]
        have h := norm_sub_le_norm_sub_add_norm_sub (w i) (u i) (v' i)
        change ‖w i - v' i‖ ≤ _
        linarith only [h, hnear i, hclose i]
    · intro z hz
      refine Fin.cases ?_ (fun i => ?_)
      · simpa only [w', Fin.cons_zero, a] using hz 0
      · simpa only [w', Fin.cons_succ] using hwspan z (hspan z (hz 0) (fun j => hz j.succ)) i

/-- Orthogonalizing the true unit parent normals moves each one by at most
a constant times the off-diagonal Gram bound. The constants are selected
before the active list and its normals. -/
theorem exists_quantitative_orthonormal_rows {d : ℕ} (I : Finset (Fin d)) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
      ∀ v : I → Vec d, (∀ i, vecEuclideanNorm (v i) = 1) →
        (Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε) →
        ∃ w : I → Vec d, (∀ i, vecEuclideanNorm (w i) = 1) ∧
          (Pairwise fun i j => vecDot (w i) (w j) = 0) ∧
          ∀ i, vecEuclideanNorm (w i - v i) ≤ C * ε := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨ε₀, C, hε₀, hC, h⟩ := exists_row_orthonormalization_bound (Fintype.card I)
  refine ⟨ε₀, C, hε₀, hC, ?_⟩
  intro ε hε hsmall v hv hGram
  let V (i : Fin (Fintype.card I)) : HilbertVec d := (v (e.symm i)).toHilbertVec
  have hV (i) : ‖V i‖ = 1 := (Vec.vecEuclideanNorm_eq_norm_toHilbertVec _).symm.trans (hv _)
  have hG : Pairwise fun i j => |⟪V i, V j⟫_ℝ| ≤ ε := by
    intro i j hij
    exact (congrArg abs (inner_toHilbertVec_eq_vecDot _ _)) ▸ hGram (e.symm.injective.ne hij)
  obtain ⟨W, hW, hnear, _⟩ := h hε hsmall V hV hG
  let w (i : I) := (W (e i)).toVec
  refine ⟨w, fun i => ?_, ?_, fun i => ?_⟩
  · rw [← HilbertVec.norm_eq_vecEuclideanNorm]
    exact hW.1 (e i)
  · intro i j hij
    rw [← inner_toHilbertVec_eq_vecDot]
    change inner ℝ (W (e i)).toVec.toHilbertVec (W (e j)).toVec.toHilbertVec = 0
    rw [Vec.toHilbertVec_toVec, Vec.toHilbertVec_toVec]
    exact hW.2 (e.injective.ne hij)
  · let A : HilbertVec d ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
    have hA : A (W (e i) - V (e i)) = w i - v i := by
      rw [map_sub]
      change w i - v (e.symm (e i)) = w i - v i
      rw [e.symm_apply_apply]
    rw [← hA]
    exact (HilbertVec.norm_eq_vecEuclideanNorm _).symm.trans_le (hnear _)

end IsotropicDrift.Foundations.Clearing
