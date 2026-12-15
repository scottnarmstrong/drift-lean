/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContractionStep.Gluing
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents

/-! # The deterministic excess estimate from the contraction test (Section 10) -/

public section

open Set Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem dot_self_nonneg_real (v : PDE.Vec d) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem quad_smul (v : Vec2 d) (s : ℝ) (A : Mat2 d) :
    v ⬝ᵥ (s • A) *ᵥ v = s * (v ⬝ᵥ A *ᵥ v) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The scalar ratio bounds control the change of reference matrix. -/
theorem bSigma_le_of_ratios {σ σ' c : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (hf : σ' / σ ≤ c) (hb : σ / σ' ≤ c) :
    LoewnerLE (bSigma (d := d) σ) (c • bSigma σ') := by
  intro v
  rw [quad_smul, ← Sum.elim_comp_inl_inr v]
  change Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) ⬝ᵥ
      (Foundations.bSigma σ *ᵥ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) ≤
    c * (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) ⬝ᵥ
      (Foundations.bSigma σ' *ᵥ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)))
  rw [Foundations.dotProduct_bSigma_mulVec, Foundations.dotProduct_bSigma_mulVec, mul_add,
    ← mul_assoc, ← mul_assoc]
  have hi : σ⁻¹ ≤ c * (σ')⁻¹ := by
    calc
      σ⁻¹ = (σ' / σ) * (σ')⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hf (inv_nonneg.mpr hσ'.le)
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hσ').mp hb) (dot_self_nonneg_real _))
    (mul_le_mul_of_nonneg_right hi (dot_self_nonneg_real _))

private theorem excess_le_of_loewner {A : Mat2 d} (hA : A.IsSymm) {σ x : ℝ}
    (hσ : 0 < σ) (hx : 0 ≤ x) (h : LoewnerLE A ((1 + x) • bSigma σ)) :
    matrixExcess A σ ≤ x := by
  apply (Foundations.matrixExcess_le_iff hA hσ hx).mpr
  apply Foundations.posSemidef_of_quadratic
  · rw [Matrix.IsSymm, transpose_sub, transpose_smul,
      (Foundations.isSymm_bSigma σ).eq, hA.eq]
  · intro v
    rw [sub_mulVec, dotProduct_sub, sub_nonneg]
    exact h v

/-- The deterministic passage from the test to the excess in Section 10,
with the coefficient comparison evaluated on the parent cube. -/
theorem excess_of_good_succ_of_tiled_comparison
    {p : ConstructionParams d} {kit : Kit d} {run : Run d} {n : ℕ}
    {z y : Fin d → ℤ} {ω : Realization d}
    (hg : good p kit run (n + 1) z ω)
    (hy : cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)))
    (hσ : 0 < run.sigma n) (hσ' : 0 < run.sigma (n + 1))
    (hratio : run.sigma (n + 1) / run.sigma n ≤ 2 ∧ run.sigma n / run.sigma (n + 1) ≤ 2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hbudget : 2 * δ ≤ p.S.eps (n + 1) / 10)
    (c : PDE.Vec d → PDE.Mat d) (B : Mat2 d)
    (hdata : IsCGData (cube (latticePoint y) (p.S.r (n + 1))) c)
    (hB : IsCoarseGrainedMatrix (cube (latticePoint y) (p.S.r (n + 1))) c B)
    (hmatch : ∀ j ∈ contrTiles p n,
      let V := cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)
      EqOn (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n) V) c V)
    (A : Mat2 d)
    (hAdata : IsCGData (cube (latticePoint y) (p.S.r (n + 1)))
      (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
        (cube (latticePoint y) (p.S.r (n + 1)))))
    (hA : IsCoarseGrainedMatrix (cube (latticePoint y) (p.S.r (n + 1)))
      (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
        (cube (latticePoint y) (p.S.r (n + 1)))) A)
    (hcompare : ∀ v : Vec2 d, |v ⬝ᵥ (A - B) *ᵥ v| ≤
      δ * (v ⬝ᵥ bSigma (run.sigma n) *ᵥ v)) :
    ExcessAtMost (cube (latticePoint y) (p.S.r (n + 1)))
      (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
        (cube (latticePoint y) (p.S.r (n + 1))))
      (run.sigma (n + 1)) (p.S.eps (n + 1) / 8) := by
  let ε := p.S.eps (n + 1)
  have hε : 0 ≤ ε := by dsimp [ε, ScaleParameters.eps, ScaleParameters.r]; positivity
  obtain ⟨As, hAs, htest⟩ := ((good_succ p kit run n z ω).mp hg).1.1 y hy
  have hsub := coarseGrained_le_contrTiles p n (latticePoint y) c
    (fun j => cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
      (cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)))
    B As hdata hB (fun j hj =>
      ⟨hmatch j hj, ((hAs j hj).2 (not_isStopped_of_good_succ hg hy hj)).2⟩)
  have hsig := bSigma_le_of_ratios (d := d) hσ hσ' hratio.1 hratio.2
  refine ⟨hAdata, A, hA, excess_le_of_loewner hA.1 hσ' (div_nonneg hε (by norm_num)) ?_⟩
  intro v
  have hcomp := (le_abs_self _).trans (hcompare v)
  rw [sub_mulVec, dotProduct_sub] at hcomp
  have href := hsig v
  rw [quad_smul] at href
  have hmean := (hsub v).trans (htest v)
  rw [quad_smul] at hmean ⊢
  let bv := v ⬝ᵥ bSigma (run.sigma (n + 1)) *ᵥ v
  have hb : 0 ≤ bv := by
    dsimp only [bv]
    rw [← Sum.elim_comp_inl_inr v]
    change 0 ≤ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) ⬝ᵥ
      (Foundations.bSigma (run.sigma (n + 1)) *ᵥ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr))
    rw [Foundations.dotProduct_bSigma_mulVec]
    exact add_nonneg (mul_nonneg hσ'.le (dot_self_nonneg_real _))
      (mul_nonneg (inv_nonneg.mpr hσ'.le) (dot_self_nonneg_real _))
  have hcost := mul_le_mul_of_nonneg_left href hδ
  have hεcost := mul_le_mul_of_nonneg_right hbudget hb
  change 2 * δ ≤ ε / 10 at hbudget
  change (2 * δ) * bv ≤ ε / 10 * bv at hεcost
  change v ⬝ᵥ B *ᵥ v ≤ (1 + ε / 40) * bv at hmean
  change δ * (v ⬝ᵥ bSigma (run.sigma n) *ᵥ v) ≤ δ * (2 * bv) at hcost
  change v ⬝ᵥ A *ᵥ v ≤ (1 + ε / 8) * bv
  linarith only [hcomp, hcost, hεcost, hmean]

/-- The gluing error is absorbed uniformly in the stage by increasing the
base exponent (Section 10). -/
theorem eventually_gluing_error_le {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n,
      2 * S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps (n + 1) / 10 := by
  have ht := K.tau_pos hα
  have hτ : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 600000
    (show 0 < 0.59 * K.tau α by positivity)
  refine ⟨M, fun S hS n => ?_⟩
  let τ := K.tau α
  let r := S.r n
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  have hr' : 0 < S.r (n + 1) := by unfold ScaleParameters.r; positivity
  have hm (j : ℕ) : (0 : ℝ) ≤ S.m j := Nat.cast_nonneg _
  have hnext : (S.m (n + 1) : ℝ) ≤ 1 + 1.01 * S.m n := by
    have hceil : S.m (n + 1) = ⌈(1 + τ / 2) * (S.m n : ℝ)⌉₊ := rfl
    rw [hceil]
    have hpos : 0 ≤ (1 + τ / 2) * (S.m n : ℝ) :=
      mul_nonneg (by change 0 ≤ 1 + K.tau α / 2; linarith only [ht]) (hm n)
    have hlt := (Nat.ceil_lt_add_one hpos).le
    have hmul := mul_le_mul_of_nonneg_right
      (show 1 + τ / 2 ≤ 1.01 by change 1 + K.tau α / 2 ≤ 1.01; linarith only [hτ]) (hm n)
    linarith only [hlt, hmul]
  have hside : S.r (n + 1) ≤ 3 * r ^ (1.01 : ℝ) := by
    change (3 : ℝ) ^ S.m (n + 1) ≤ 3 * ((3 : ℝ) ^ S.m n) ^ (1.01 : ℝ)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    conv_rhs => lhs; rw [← Real.rpow_one (3 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), mul_comm (S.m n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hnext
  have hpow : r ^ (-(1.01 * τ)) / 3 ≤ S.r (n + 1) ^ (-τ) := by
    calc
      _ ≤ (3 : ℝ) ^ (-τ) * r ^ (-(1.01 * τ)) := by
        rw [div_eq_inv_mul, ← Real.rpow_neg_one]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          change -(1 : ℝ) ≤ -K.tau α
          linarith only [hτ])
      _ = (3 * r ^ (1.01 : ℝ)) ^ (-τ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hr.le _),
          ← Real.rpow_mul hr.le, mul_neg]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hr' hside (neg_nonpos.mpr ht.le)
  have habsorb := mul_le_mul_of_nonneg_right (hM S hS n)
    (Real.rpow_nonneg hr.le (-(1.6 * τ)))
  change 600000 * r ^ (-(1.6 * τ)) ≤ r ^ (0.59 * τ) * r ^ (-(1.6 * τ)) at habsorb
  rw [← Real.rpow_add hr, show 0.59 * τ + -(1.6 * τ) = -(1.01 * τ) by ring] at habsorb
  change 2 * r ^ (-(1.6 * τ)) ≤ S.r (n + 1) ^ (-τ) / 10 ^ 4 / 10
  linarith only [habsorb, hpow]

end IsotropicDrift.Construction
