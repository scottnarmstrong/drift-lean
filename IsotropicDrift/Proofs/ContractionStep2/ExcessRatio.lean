/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContractionStep.Gluing
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
import IsotropicDrift.Proofs.ContractionStep.Excess

/-! # The excess estimate with an arbitrary reference-ratio bound (Section 10) -/

public section

open Set Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem dot_self_nonneg_real (v : PDE.Vec d) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem quad_smul (v : Vec2 d) (s : ℝ) (A : Mat2 d) :
    v ⬝ᵥ (s • A) *ᵥ v = s * (v ⬝ᵥ A *ᵥ v) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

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
with the coefficient comparison evaluated on the parent cube and an arbitrary bound on the
reference ratios. -/
theorem excess_of_good_succ_of_tiled_comparison_of_ratio
    {p : ConstructionParams d} {kit : Kit d} {run : Run d} {n : ℕ}
    {z y : Fin d → ℤ} {ω : Realization d}
    (hg : good p kit run (n + 1) z ω)
    (hy : cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)))
    (hσ : 0 < run.sigma n) (hσ' : 0 < run.sigma (n + 1))
    {B₀ : ℝ} (hratio : run.sigma (n + 1) / run.sigma n ≤ B₀ ∧ run.sigma n / run.sigma (n + 1) ≤ B₀)
    {δ : ℝ} (hδ : 0 ≤ δ) (hbudget : B₀ * δ ≤ p.S.eps (n + 1) / 10)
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
  change B₀ * δ ≤ ε / 10 at hbudget
  change (B₀ * δ) * bv ≤ ε / 10 * bv at hεcost
  change v ⬝ᵥ B *ᵥ v ≤ (1 + ε / 40) * bv at hmean
  change δ * (v ⬝ᵥ bSigma (run.sigma n) *ᵥ v) ≤ δ * (B₀ * bv) at hcost
  change v ⬝ᵥ A *ᵥ v ≤ (1 + ε / 8) * bv
  linarith only [hcomp, hcost, hεcost, hmean]

end IsotropicDrift.Construction
