/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrMean.Step2Mean
public import IsotropicDrift.Proofs.ContrMean.Deficits
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Contraction.Balanced
import IsotropicDrift.Proofs.Contraction.MeanProperties
import IsotropicDrift.Proofs.ContractionStep2.MeanBounds
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! # `p.contraction.step`, Steps 2 and 3 on a fixed stage (Section 10)

The deficits of the means `E A_R` at `σ_{n+1}`; the one-level inequality
`d_{K_A R} ≤ (1 - 2ν) d_R + 4 r^{-1.6τ}` from the Claim applied to the glued coefficient; and the
iteration up to the side `H`. -/

public section

open MeasureTheory Matrix Set
open scoped ENNReal MatrixOrder

namespace IsotropicDrift.Construction.ContrMean

open Foundations Foundations.ContractionClaim

variable {d : ℕ}

theorem stage_m_le_succ (p : ConstructionParams d) (n : ℕ) : p.S.m n ≤ p.S.m (n + 1) := by
  change p.S.mShifted (n + 2) ≤ p.S.mShifted (n + 2 + 1)
  nth_rewrite 2 [ScaleParameters.mShifted]
  have ht := p.K.tau_pos p.S.one_lt_alpha
  exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (p.S.mShifted (n + 2)))
    (by linarith only [ht] : 1 ≤ 1 + p.K.tau p.α / 2)).trans (Nat.le_ceil _)

/-- `r_{n+1} = r_n 3^{m_{n+1} - m_n}`. -/
theorem stage_radius_succ_eq (p : ConstructionParams d) (n : ℕ) :
    p.S.r (n + 1) = p.S.r n * 3 ^ (p.S.m (n + 1) - p.S.m n) := by
  unfold ScaleParameters.r
  rw [← pow_add, Nat.add_sub_cancel' (stage_m_le_succ p n)]

section

variable {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → PDE.Vec d → PDE.Mat d}
  {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {run : Run d} {n : ℕ}

/-- Step 2 (Section 10): the reference scalar ratios, and the means of the cubes of side
`r_n 3^i ≤ r_{n+1}` between `(1 - 2δ) B_{σ_{n+1}}` and `(1 + x)² B_{σ_{n+1}}`, where
`δ = r_n^{-1.6τ}` and `x = ε_n + B e^{-m_n²} + δ ≤ 2 ε_n`. -/
theorem step2_mean_bounds (hd : 3 ≤ d) (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n)
    (href : IsStepReferenceScalar p P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hEnv : IsRandomEnvironment a bs) (hSt : Stationarity P a bs)
    (hSym : SignedPermutationSymmetry P a bs)
    (hmeas : ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ hData : (∀ ω : RealSpace d p.Lam, IsCGData (cube x R) (stageCoeff p run n x R ω.val)),
      Measurable[realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube x R))]
        (fun ω : RealSpace d p.Lam => coarseGrainedMatrix (cube x R)
          (stageCoeff p run n x R ω.val) (hData ω)))
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ω, InRealizationSpace p.Lam ω → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R) (stageCoeff p run n x R ω) A →
        LoewnerLE A (B • Construction.bSigma (run.sigma n)))
    (hglue : ∀ ω, InRealizationSpace p.Lam ω → ∀ (y : PDE.Vec d) (L R : ℝ), 0 < L →
      p.S.r n ≤ R → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → PDE.Vec d),
      (∀ i, cube (z i) R ⊆ cube y L) →
      Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)) →
      volume (cube y L \ ⋃ i, cube (z i) R) = 0 →
      ∃ (c : PDE.Vec d → PDE.Mat d) (A B' : Mat2 d),
        (∀ i, EqOn (stageCoeff p run n (z i) R ω) c (cube (z i) R)) ∧
        IsCGData (cube y L) (stageCoeff p run n y L ω) ∧ IsCGData (cube y L) c ∧
        IsCoarseGrainedMatrix (cube y L) (stageCoeff p run n y L ω) A ∧
        IsCoarseGrainedMatrix (cube y L) c B' ∧
        ∀ v : Vec2 d, |v ⬝ᵥ (A - B') *ᵥ v| ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) *
          (v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v))
    (hgauss : B * Real.exp (-(p.S.m n : ℝ) ^ 2) ≤ p.S.eps n / 10)
    (hδ : p.S.r n ^ (-(1.6 * p.K.tau p.α)) ≤ p.S.eps n / 10) :
    let x := p.S.eps n + B * Real.exp (-(p.S.m n : ℝ) ^ 2) +
      p.S.r n ^ (-(1.6 * p.K.tau p.α))
    0 < run.sigma n ∧ 0 < run.sigma (n + 1) ∧
      run.sigma (n + 1) / run.sigma n ≤ 1 + x ∧ run.sigma n / run.sigma (n + 1) ≤ 1 + x ∧
      0 ≤ x ∧ x ≤ 2 * p.S.eps n ∧ x ≤ 1 / 100 ∧
      ∀ i ≤ p.S.m (n + 1) - p.S.m n, ∀ Y : Mat2 d,
        IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ i))
          (fun ω => stageCoeff p run n 0 (p.S.r n * 3 ^ i) (realize a bs ω)) Y →
        (∃ α μ β : ℝ, Y = scalarBlocks α β μ) ∧ Y.PosDef ∧
          LoewnerLE Y ((1 + x) ^ 2 • Construction.bSigma (run.sigma (n + 1))) ∧
          LoewnerLE ((1 - 2 * p.S.r n ^ (-(1.6 * p.K.tau p.α))) •
            Construction.bSigma (run.sigma (n + 1))) Y := by
  intro x
  have hd0 : 0 < d := by omega
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hr1 : 1 ≤ p.S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hε0 : 0 ≤ p.S.eps n := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  have hε1 : p.S.eps n ≤ 1 / 10 ^ 4 := by
    unfold ScaleParameters.eps
    have h : p.S.r n ^ (-p.K.tau p.α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.mpr (p.K.tau_pos p.S.one_lt_alpha).le)
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hg0 : 0 ≤ B * Real.exp (-(p.S.m n : ℝ) ^ 2) := mul_nonneg hB0 (Real.exp_nonneg _)
  have hδ0 : 0 ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) := Real.rpow_nonneg hr.le _
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx2 : x ≤ 2 * p.S.eps n := by dsimp only [x]; linarith only [hgauss, hδ, hε0]
  have hx100 : x ≤ 1 / 100 := by linarith only [hx2, hε1]
  have hσ : 0 < run.sigma n := by
    have h := (abs_le.mp hInd.h3_sigma).1
    linarith only [h, p.K.cEff_le]
  have hz : latticePoint (0 : Fin d → ℤ) = (0 : PDE.Vec d) := by
    funext i
    exact Int.cast_zero
  have hupper (i : ℕ) (Y : Mat2 d) (hY : IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ i))
      (fun ω => stageCoeff p run n 0 (p.S.r n * 3 ^ i) (realize a bs ω)) Y) :
      LoewnerLE Y ((1 + x) • Construction.bSigma (run.sigma n)) := by
    have h := stage_mean_upper hRun hInd hLam hEnv hReal hB0 hB hglue 0 i (Y := Y)
      (by rwa [hz])
    have e : (1 : ℝ) + (p.S.eps n + B * Real.exp (-(p.S.m n : ℝ) ^ 2) +
        p.S.r n ^ (-(1.6 * p.K.tau p.α))) = 1 + x := rfl
    rwa [e] at h
  set Δ := p.S.m (n + 1) - p.S.m n with hΔ
  have hT : p.S.r (n + 1) = p.S.r n * 3 ^ Δ := stage_radius_succ_eq p n
  have hTpos : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  -- the mean on the parent cube
  have hdata : ∀ᵐ ω ∂P, IsCGData (cube 0 (p.S.r (n + 1)))
      (cubeCoeff p.K (holes p (run.state n (realize a bs ω)).labels)
        (run.state n (realize a bs ω)) (realize a bs ω) (run.sigma n)
        (cube 0 (p.S.r (n + 1)))) :=
    hReal.mono fun ω hω => isCGData_cubeCoeff_of_induction hRun hInd hLam hω 0 (p.S.r (n + 1))
  obtain ⟨hσ', hr12, hr21⟩ := step_reference_ratios_of_mean_upper hd0 href hσ hdata (x := x)
    (fun Y hY => by
      refine hupper Δ Y ?_
      rw [← hT]
      exact hY)
  refine ⟨hσ, hσ', hr12, hr21, hx0, hx2, hx100, fun i hi Y hY => ?_⟩
  obtain ⟨X, hX, ξ₁, ξ₂, hξ₁, hξ₂, h11, h22, hσX⟩ := href
  have hXT : IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ (i + (Δ - i))))
      (fun ω => stageCoeff p run n 0 (p.S.r n * 3 ^ (i + (Δ - i))) (realize a bs ω)) X := by
    rw [Nat.add_sub_cancel' hi, ← hT]
    exact hX
  have hRpos : 0 < p.S.r n * 3 ^ (i + (Δ - i)) := by positivity
  obtain ⟨hswapX, hPDX, αX, μX, βX, hXs⟩ := stage_mean_centred hRun hInd hLam hEnv hSym hmeas
    hReal hRpos hXT
  have hRi : 0 < p.S.r n * 3 ^ i := by positivity
  obtain ⟨-, hPDY, hs⟩ := stage_mean_centred hRun hInd hLam hEnv hSym hmeas hReal hRi hY
  -- the lower bound at the parent
  have hXlow : LoewnerLE (Construction.bSigma (run.sigma (n + 1))) X := by
    have hα : αX = ξ₁ := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M ⟨0, hd0⟩ ⟨0, hd0⟩) h11
      rw [hXs] at h
      simpa [scalarBlocks, Matrix.toBlocks₁₁] using h
    have hβ : βX = ξ₂ := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M ⟨0, hd0⟩ ⟨0, hd0⟩) h22
      rw [hXs] at h
      simpa [scalarBlocks, Matrix.toBlocks₂₂] using h
    have h := bSigma_loewnerLE_of_swapBound hd0 (hXs ▸ hPDX) (hXs ▸ hswapX)
    rw [hσX, ← hα, ← hβ, hXs]
    exact h
  have hchild := stage_mean_le_child_mean hRun hInd hLam hEnv hSt hmeas hReal hB0 hB hglue 0 i
    (Δ - i) (Y := X) (Yc := Y) (by rwa [hz]) (by rwa [hz])
  have hratio : LoewnerLE (Construction.bSigma (d := d) (run.sigma n))
      ((2 : ℝ) • Construction.bSigma (run.sigma (n + 1))) := by
    refine bSigma_le_smul_bSigma hσ hσ' ?_ ?_
    · have h := (div_le_iff₀ hσ').mp hr21
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hx100]) hσ'.le)
    · have h := (div_le_iff₀ hσ).mp hr12
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hx100]) hσ.le)
  have hratio' : LoewnerLE (Construction.bSigma (d := d) (run.sigma n))
      ((1 + x) • Construction.bSigma (run.sigma (n + 1))) := by
    refine bSigma_le_smul_bSigma hσ hσ' ?_ ?_
    · exact (div_le_iff₀ hσ').mp hr21
    · exact (div_le_iff₀ hσ).mp hr12
  refine ⟨hs, hPDY, ?_, fun v => ?_⟩
  · rw [sq, mul_smul]
    exact loewnerLE_trans (hupper i Y hY)
      (loewnerLE_smul (by linarith only [hx0]) hratio')
  · have h1 := hXlow v
    have h2 := hchild v
    have h3 := hratio v
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at h2
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h3
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h4 := mul_le_mul_of_nonneg_left h3 hδ0
    linarith only [h1, h2, h4]

/-- Step 3 at one level (Section 10): the contraction inequality of the Claim for the glued
coefficient, the gluing comparison and the quadratic error of Step 2 give
`d_{K R} ≤ (1 - 2ν) d_R + 4 r_n^{-1.6τ}`. -/
theorem mean_step_of_claim (hd : 3 ≤ d) (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n)
    (href : IsStepReferenceScalar p P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hEnv : IsRandomEnvironment a bs) (hSt : Stationarity P a bs)
    (hSym : SignedPermutationSymmetry P a bs)
    (hmeas : ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ hData : (∀ ω : RealSpace d p.Lam, IsCGData (cube x R) (stageCoeff p run n x R ω.val)),
      Measurable[realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube x R))]
        (fun ω : RealSpace d p.Lam => coarseGrainedMatrix (cube x R)
          (stageCoeff p run n x R ω.val) (hData ω)))
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ω, InRealizationSpace p.Lam ω → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R) (stageCoeff p run n x R ω) A →
        LoewnerLE A (B • Construction.bSigma (run.sigma n)))
    (hglue : ∀ ω, InRealizationSpace p.Lam ω → ∀ (y : PDE.Vec d) (L R : ℝ), 0 < L →
      p.S.r n ≤ R → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → PDE.Vec d),
      (∀ i, cube (z i) R ⊆ cube y L) →
      Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)) →
      volume (cube y L \ ⋃ i, cube (z i) R) = 0 →
      ∃ (c : PDE.Vec d → PDE.Mat d) (A B' : Mat2 d),
        (∀ i, EqOn (stageCoeff p run n (z i) R ω) c (cube (z i) R)) ∧
        IsCGData (cube y L) (stageCoeff p run n y L ω) ∧ IsCGData (cube y L) c ∧
        IsCoarseGrainedMatrix (cube y L) (stageCoeff p run n y L ω) A ∧
        IsCoarseGrainedMatrix (cube y L) c B' ∧
        ∀ v : Vec2 d, |v ⬝ᵥ (A - B') *ᵥ v| ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) *
          (v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v))
    (hgauss : B * Real.exp (-(p.S.m n : ℝ) ^ 2) ≤ p.S.eps n / 10)
    (hδ : p.S.r n ^ (-(1.6 * p.K.tau p.α)) ≤ p.S.eps n / 10)
    {k m : ℕ} (hodd : (3 : ℕ) ^ k = 2 * m + 1) {ν : ℝ} {i : ℕ}
    (hi : i + k ≤ p.S.m (n + 1) - p.S.m n) {ι : ℝ} (hι : ι ^ 2 = 1)
    {c' : Ω → PDE.Vec d → PDE.Mat d} {w₀ : Fin d → ℤ} {aW bW mW aR bR mR : ℝ}
    (hEq : ∀ᵐ ω ∂P, ∀ j : Fin d → Fin (2 * m + 1),
      EqOn (c' ω) (stageCoeff p run n
          (childCenter 0 (p.S.r n * 3 ^ i) m j) (p.S.r n * 3 ^ i) (realize a bs ω))
        (cube (childCenter 0 (p.S.r n * 3 ^ i) m j) (p.S.r n * 3 ^ i)))
    (hW : IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ (i + k))) c' (scalarBlocks aW bW mW))
    (hR : IsMeanCoarseGrained P (cube (latticePoint w₀) (p.S.r n * 3 ^ i))
      (fun ω => stageCoeff p run n (latticePoint w₀) (p.S.r n * 3 ^ i) (realize a bs ω))
      (scalarBlocks aR bR mR))
    (hclaim : deficit aW bW mW (run.sigma (n + 1)) ι ≤
      (1 - 2 * ν) * deficit aR bR mR (run.sigma (n + 1)) ι +
        2 * (deficitT aR bR (run.sigma (n + 1)) - deficit aR bR mR (run.sigma (n + 1)) ι) ^ 2)
    {a₀ b₀ μ₀ a₁ b₁ μ₁ : ℝ}
    (h₀ : IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ i))
      (fun ω => stageCoeff p run n 0 (p.S.r n * 3 ^ i) (realize a bs ω)) (scalarBlocks a₀ b₀ μ₀))
    (h₁ : IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ (i + k)))
      (fun ω => stageCoeff p run n 0 (p.S.r n * 3 ^ (i + k)) (realize a bs ω))
      (scalarBlocks a₁ b₁ μ₁)) :
    deficit a₁ b₁ μ₁ (run.sigma (n + 1)) ι ≤
      (1 - 2 * ν) * deficit a₀ b₀ μ₀ (run.sigma (n + 1)) ι +
        4 * p.S.r n ^ (-(1.6 * p.K.tau p.α)) := by
  have hd0 : 0 < d := by omega
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hr1 : 1 ≤ p.S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hz : latticePoint (0 : Fin d → ℤ) = (0 : PDE.Vec d) := by
    funext i
    exact Int.cast_zero
  obtain ⟨hσ, hσ', hr12, hr21, hx0, hx2, hx100, hmean⟩ := step2_mean_bounds hd hRun hInd href
    hLam hEnv hSt hSym hmeas hReal hB0 hB hglue hgauss hδ
  have hε0 : 0 ≤ p.S.eps n := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  have hδ0 : 0 ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) := Real.rpow_nonneg hr.le _
  have hRpos : 0 < p.S.r n * 3 ^ i := by positivity
  -- the child mean equals the central mean
  have hR0 : IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ i))
      (fun ω => stageCoeff p run n 0 (p.S.r n * 3 ^ i) (realize a bs ω))
      (scalarBlocks aR bR mR) := by
    refine stage_mean_shift hRun hInd hLam hEnv hSt hmeas hReal w₀ 0 hRpos ?_
    rwa [zero_add]
  have hsame := stage_mean_unique hRun hInd hLam hReal hR0 h₀
  obtain ⟨haR, hbR, hmR⟩ := Proofs.Contraction.scalarBlocks_injective hd0 hsame
  rw [haR, hbR, hmR] at hclaim
  -- the quadratic error
  obtain ⟨-, hPD, hup, hlo⟩ := hmean i (by omega) _ h₀
  have hquad : (deficitT a₀ b₀ (run.sigma (n + 1)) -
      deficit a₀ b₀ μ₀ (run.sigma (n + 1)) ι) ^ 2 ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) := by
    have h := deficit_step2_sq hd0 hσ' hPD hx0 (by linarith only [hx100])
      (mul_nonneg (by norm_num) hδ0) hup hlo (ε := p.S.eps n) hx2
      (by linarith only [hδ]) ι hι
    refine h.trans ?_
    have ht := p.K.tau_pos p.S.one_lt_alpha
    have heps : p.S.eps n ^ 2 = p.S.r n ^ (-(2 * p.K.tau p.α)) / 10 ^ 8 := by
      unfold ScaleParameters.eps
      rw [div_pow, ← Real.rpow_mul_natCast hr.le]
      congr 1
      · congr 1
        push_cast
        ring
      · norm_num
    have hmono : p.S.r n ^ (-(2 * p.K.tau p.α)) ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [ht])
    rw [heps]
    linarith only [hmono, Real.rpow_nonneg hr.le (-(2 * p.K.tau p.α))]
  -- the gluing comparison in the mean
  obtain ⟨Ag, hAg, hAgInt, hAgY⟩ := hW
  obtain ⟨A, hA, hAInt, hAY⟩ := h₁
  have hLR : ((2 * m + 1 : ℕ) : ℝ) * (p.S.r n * 3 ^ i) = p.S.r n * 3 ^ (i + k) := by
    rw [← hodd, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    ring
  obtain ⟨hsub, hdisj, hfull⟩ := child_grid_tiles (0 : PDE.Vec d) hRpos m
  simp only [hLR] at hsub hdisj hfull
  have hLpos : 0 < p.S.r n * 3 ^ (i + k) := by positivity
  have hrR : p.S.r n ≤ p.S.r n * 3 ^ i :=
    le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))
  have hpoint : ∀ᵐ ω ∂P, ∀ v : Vec2 d, v ⬝ᵥ A ω *ᵥ v ≤ v ⬝ᵥ Ag ω *ᵥ v +
      p.S.r n ^ (-(1.6 * p.K.tau p.α)) *
        (v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v) := by
    filter_upwards [hReal, hA, hAg, hEq] with ω hω hMat hMatg heq v
    obtain ⟨c, A', B', hmatch, _, hcc, hA', hB', hcmp⟩ := hglue (realize a bs ω) hω 0
      (p.S.r n * 3 ^ (i + k)) (p.S.r n * 3 ^ i) hLpos hrR
      (fun j => childCenter 0 (p.S.r n * 3 ^ i) m j) hsub hdisj hfull
    have hae : ∀ᵐ x ∂volume, x ∈ cube (0 : PDE.Vec d) (p.S.r n * 3 ^ (i + k)) →
        c x = c' ω x := by
      have hmem : ∀ᵐ x ∂volume, x ∈ cube (0 : PDE.Vec d) (p.S.r n * 3 ^ (i + k)) →
          x ∈ ⋃ j, cube (childCenter 0 (p.S.r n * 3 ^ i) m j) (p.S.r n * 3 ^ i) := by
        refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) hfull)
        simp only [mem_ofPred_eq, Classical.not_imp] at hx
        exact hx
      filter_upwards [hmem] with x hx hxW
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hx hxW)
      rw [← hmatch j hj, heq j hj]
    have hopen := (Foundations.PoincareForms.isOpen_cube (0 : PDE.Vec d)
      (p.S.r n * 3 ^ (i + k))).measurableSet
    have hB'' := isCoarseGrainedMatrix_congr_ae hopen hae hB'
    have e1 : B' = Ag ω := ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hB'').unique
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMatg)
    have e2 : A' = A ω := ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hA').unique
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat)
    have h := (le_abs_self _).trans (hcmp v)
    rw [sub_mulVec, dotProduct_sub, e1, e2] at h
    linarith only [h]
  have hmeanle : LoewnerLE (scalarBlocks (d := d) a₁ b₁ μ₁)
      (scalarBlocks aW bW mW + p.S.r n ^ (-(1.6 * p.K.tau p.α)) •
        Construction.bSigma (run.sigma n)) := by
    intro v
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hAY, hAgY, (quadratic_of_isMean hAInt v).2, (quadratic_of_isMean hAgInt v).2]
    have hi1 := (quadratic_of_isMean hAInt v).1
    have hi2 := (quadratic_of_isMean hAgInt v).1
    have hrhs : Integrable (fun ω => v ⬝ᵥ Ag ω *ᵥ v + p.S.r n ^ (-(1.6 * p.K.tau p.α)) *
        (v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v)) P := hi2.add (integrable_const _)
    have h := integral_mono_ae hi1 hrhs (hpoint.mono fun ω h => h v)
    rwa [integral_add hi2 (integrable_const _), integral_const, probReal_univ, one_smul] at h
  have h12 : run.sigma n / run.sigma (n + 1) ≤ 2 := hr21.trans (by linarith only [hx100])
  have h21 : run.sigma (n + 1) / run.sigma n ≤ 2 := hr12.trans (by linarith only [hx100])
  have hglued := deficit_le_of_loewnerLE_add_bSigma' hd0 hσ' hσ hδ0 hι h12 h21 hmeanle
  exact deficit_step_recurrence hglued hclaim hquad

/-- Step 3 (Section 10): iterating the one-level inequality from `j_0 ≡ h (mod k)` up to the
side `H = r_n 3^h` gives `E A_H ≤ (1 + ε_{n+1}/64) B_{σ_{n+1}}`. -/
theorem mean_H_of_step (hd : 3 ≤ d) (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n)
    (href : IsStepReferenceScalar p P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hEnv : IsRandomEnvironment a bs) (hSt : Stationarity P a bs)
    (hSym : SignedPermutationSymmetry P a bs)
    (hmeas : ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ hData : (∀ ω : RealSpace d p.Lam, IsCGData (cube x R) (stageCoeff p run n x R ω.val)),
      Measurable[realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube x R))]
        (fun ω : RealSpace d p.Lam => coarseGrainedMatrix (cube x R)
          (stageCoeff p run n x R ω.val) (hData ω)))
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ω, InRealizationSpace p.Lam ω → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R) (stageCoeff p run n x R ω) A →
        LoewnerLE A (B • Construction.bSigma (run.sigma n)))
    (hglue : ∀ ω, InRealizationSpace p.Lam ω → ∀ (y : PDE.Vec d) (L R : ℝ), 0 < L →
      p.S.r n ≤ R → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → PDE.Vec d),
      (∀ i, cube (z i) R ⊆ cube y L) →
      Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)) →
      volume (cube y L \ ⋃ i, cube (z i) R) = 0 →
      ∃ (c : PDE.Vec d → PDE.Mat d) (A B' : Mat2 d),
        (∀ i, EqOn (stageCoeff p run n (z i) R ω) c (cube (z i) R)) ∧
        IsCGData (cube y L) (stageCoeff p run n y L ω) ∧ IsCGData (cube y L) c ∧
        IsCoarseGrainedMatrix (cube y L) (stageCoeff p run n y L ω) A ∧
        IsCoarseGrainedMatrix (cube y L) c B' ∧
        ∀ v : Vec2 d, |v ⬝ᵥ (A - B') *ᵥ v| ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) *
          (v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v))
    (hgauss : B * Real.exp (-(p.S.m n : ℝ) ^ 2) ≤ p.S.eps n / 10)
    (hδ : p.S.r n ^ (-(1.6 * p.K.tau p.α)) ≤ p.S.eps n / 10)
    {k : ℕ} {ν γ : ℝ}
    (hdecay : ∀ (F : ℕ → ℝ) (C δ : ℝ), 0 ≤ C → 0 ≤ δ → ∀ M, (∀ j ≤ M, F j ≤ C) →
      (∀ j, j + k ≤ M → F (j + k) ≤ (1 - 2 * ν) * F j + δ) →
      ∀ m ≤ M, F m ≤ δ / (2 * ν) + 2 * (3 : ℝ) ^ (-(γ * m)) * C)
    (hstep : ∀ i : ℕ, i + k ≤ contrExp p n → ∀ ι : ℝ, ι = 1 ∨ ι = -1 →
      ∀ a₀ b₀ μ₀ a₁ b₁ μ₁ : ℝ,
      IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ i))
        (fun ω => stageCoeff p run n 0 (p.S.r n * 3 ^ i) (realize a bs ω))
        (scalarBlocks a₀ b₀ μ₀) →
      IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ (i + k)))
        (fun ω => stageCoeff p run n 0 (p.S.r n * 3 ^ (i + k)) (realize a bs ω))
        (scalarBlocks a₁ b₁ μ₁) →
      deficit a₁ b₁ μ₁ (run.sigma (n + 1)) ι ≤
        (1 - 2 * ν) * deficit a₀ b₀ μ₀ (run.sigma (n + 1)) ι +
          4 * p.S.r n ^ (-(1.6 * p.K.tau p.α)))
    (hrate : (3 : ℝ) ^ (-(γ * contrExp p n)) ≤ 3 * p.S.bigL n ^ (-(3 * p.K.tau p.α)))
    (hbigL : 156 * p.S.eps n * p.S.bigL n ^ (-(3 * p.K.tau p.α)) ≤ p.S.eps (n + 1) / 128)
    (hsmall : (4 / ν + 2) * p.S.r n ^ (-(1.6 * p.K.tau p.α)) ≤ p.S.eps (n + 1) / 128)
    (w : Fin d → ℤ) {Y : Mat2 d}
    (hY : IsMeanCoarseGrained P (cube (latticePoint w) (contrSide p n))
      (fun ω => stageCoeff p run n (latticePoint w) (contrSide p n) (realize a bs ω)) Y) :
    LoewnerLE Y ((1 + p.S.eps (n + 1) / 64) •
      Construction.bSigma (run.sigma (n + 1))) := by
  have hd0 : 0 < d := by omega
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  obtain ⟨hσ, hσ', hr12, hr21, hx0, hx2, hx100, hmean⟩ := step2_mean_bounds hd hRun hInd href
    hLam hEnv hSt hSym hmeas hReal hB0 hB hglue hgauss hδ
  have hε0 : 0 ≤ p.S.eps n := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  have hδ0 : 0 ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) := Real.rpow_nonneg hr.le _
  set δ := p.S.r n ^ (-(1.6 * p.K.tau p.α)) with hδdef
  have hh : contrExp p n ≤ p.S.m (n + 1) - p.S.m n := by unfold contrExp; omega
  have hex (i : ℕ) : ∃ α β μ : ℝ, IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ i))
      (fun ω => stageCoeff p run n 0 (p.S.r n * 3 ^ i) (realize a bs ω))
      (scalarBlocks α β μ) := by
    have hR : 0 < p.S.r n * 3 ^ i := by positivity
    obtain ⟨Z, hZ⟩ := stage_mean_exists hRun hInd hLam hEnv hmeas hReal hB0 hB
      (0 : PDE.Vec d) hR
    obtain ⟨-, -, α, μ, β, hs⟩ := stage_mean_centred hRun hInd hLam hEnv hSym hmeas hReal hR hZ
    exact ⟨α, β, μ, hs ▸ hZ⟩
  choose aa bb mm hm using hex
  have hbounds (i : ℕ) (hi : i ≤ contrExp p n) := hmean i (hi.trans hh) _ (hm i)
  have hdef (i : ℕ) (hi : i ≤ contrExp p n) := by
    obtain ⟨-, hPD, hup, hlo⟩ := hbounds i hi
    exact deficit_step2 hd0 hσ' hPD hx0 (by linarith only [hx100])
      (mul_nonneg (by norm_num) hδ0) hup hlo
  have hiter (ι : ℝ) (hι : ι = 1 ∨ ι = -1) :
      deficit (aa (contrExp p n)) (bb (contrExp p n)) (mm (contrExp p n))
          (run.sigma (n + 1)) ι ≤
        4 * δ / (2 * ν) + 2 * (3 : ℝ) ^ (-(γ * contrExp p n)) * (13 * p.S.eps n) := by
    have hι2 : ι ^ 2 = 1 := by rcases hι with rfl | rfl <;> norm_num
    refine hdecay (fun j => deficit (aa j) (bb j) (mm j) (run.sigma (n + 1)) ι)
      (13 * p.S.eps n) (4 * δ) (by positivity) (by positivity) (contrExp p n) ?_ ?_
      (contrExp p n) le_rfl
    · intro j hj
      have h := ((hdef j hj).1 ι hι2).2
      refine h.trans ?_
      linarith only [hx2, hδ, hε0]
    · intro j hj
      exact hstep j hj ι hι _ _ _ _ _ _ (hm j) (hm (j + k))
  have hH : contrSide p n = p.S.r n * 3 ^ contrExp p n := rfl
  have hHpos : 0 < contrSide p n := by rw [hH]; positivity
  have hY0 : IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ contrExp p n))
      (fun ω => stageCoeff p run n 0 (p.S.r n * 3 ^ contrExp p n) (realize a bs ω)) Y := by
    rw [← hH]
    refine stage_mean_shift hRun hInd hLam hEnv hSt hmeas hReal w 0 hHpos ?_
    rwa [zero_add]
  have hYeq : Y = scalarBlocks (aa (contrExp p n)) (bb (contrExp p n)) (mm (contrExp p n)) :=
    stage_mean_unique hRun hInd hLam hReal hY0 (hm _)
  obtain ⟨-, hPD, hup, hlo⟩ := hbounds _ le_rfl
  have hsymm : (scalarBlocks (d := d) (aa (contrExp p n)) (bb (contrExp p n))
      (mm (contrExp p n))).IsSymm := by
    simp [Matrix.IsSymm, scalarBlocks, fromBlocks_transpose]
  have hMlo := smul_one_le_conj_of_loewnerLE hσ' hsymm hlo
  have hL0 : 0 ≤ p.S.bigL n ^ (-(3 * p.K.tau p.α)) := by
    refine Real.rpow_nonneg ?_ _
    unfold ScaleParameters.bigL ScaleParameters.r
    positivity
  have hsum : deficit (aa (contrExp p n)) (bb (contrExp p n)) (mm (contrExp p n))
        (run.sigma (n + 1)) 1 +
      deficit (aa (contrExp p n)) (bb (contrExp p n)) (mm (contrExp p n))
        (run.sigma (n + 1)) (-1) + 2 * δ ≤ p.S.eps (n + 1) / 64 := by
    have h1 := hiter 1 (Or.inl rfl)
    have h2 := hiter (-1) (Or.inr rfl)
    have hrate' : 2 * (3 : ℝ) ^ (-(γ * contrExp p n)) * (13 * p.S.eps n) ≤
        78 * p.S.eps n * p.S.bigL n ^ (-(3 * p.K.tau p.α)) := by
      have h := mul_le_mul_of_nonneg_right hrate (show 0 ≤ 26 * p.S.eps n by positivity)
      linarith only [h]
    have e : (4 / ν + 2) * δ = 2 * (4 * δ / (2 * ν)) + 2 * δ := by ring
    rw [e] at hsmall
    linarith only [h1, h2, hrate', hbigL, hsmall]
  have hε' : 0 ≤ p.S.eps (n + 1) / 64 := by
    have : 0 ≤ p.S.eps (n + 1) := by unfold ScaleParameters.eps ScaleParameters.r; positivity
    positivity
  rw [hYeq]
  exact loewnerLE_of_deficits hd0 hσ' hPD (mul_nonneg (by norm_num) hδ0) hMlo hsum hε'

end

end IsotropicDrift.Construction.ContrMean

end
