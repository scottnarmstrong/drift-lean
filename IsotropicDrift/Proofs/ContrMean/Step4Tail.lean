/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrMean.Step2Mean
public import IsotropicDrift.Proofs.ContrMean.Step4Matrix
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.ContrMean.Step4Realization
import IsotropicDrift.Proofs.ContrMean.Step4Deviation
import IsotropicDrift.Proofs.ContractionStep.Counting
import IsotropicDrift.Proofs.ContractionStep.Tiles
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.ContractionStep2.Realization
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.CoarseGrained.Inversion
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar

/-! # `p.contraction.step`, Step 4: the mean of the stopped matrices and the tail (Section 10)

`E Ã(V) ≤ (1 + ε_{n+1}/64 + ε_{n+1}/400) B_{σ_{n+1}}`, Hoeffding on the residue classes and a
union bound over the cubes `Q ⊆ z + 4T□₀` give `P[Contr_n(z)ᶜ] ≤ exp(-r_n^{2δ₁}/2)`. -/

public section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace IsotropicDrift.Construction.ContrMean

open Foundations

variable {d : ℕ}

private theorem quad_bSigma_nonneg_aux {σ : ℝ} (hσ : 0 < σ) (v : Vec2 d) :
    0 ≤ v ⬝ᵥ Construction.bSigma σ *ᵥ v := by
  rw [quad_bSigma]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (bdiag_pos hσ k).le (sq_nonneg _)

private theorem loewnerLE_smul_bSigma_mono {σ c c' : ℝ} (hσ : 0 < σ) (h : c ≤ c') :
    LoewnerLE (c • Construction.bSigma (d := d) σ) (c' • Construction.bSigma σ) := fun v => by
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_right h (quad_bSigma_nonneg_aux hσ v)

/-- The number of tiles of a tested cube is `(T/H)^d`. -/
theorem card_contrTiles_eq (p : ConstructionParams d) (n : ℕ) :
    ((contrTiles p n).card : ℝ) = (p.S.r (n + 1) / contrSide p n) ^ d := by
  obtain ⟨hside, q, hq⟩ := contrSide_mul_odd p n
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  have hK : p.S.r (n + 1) / contrSide p n =
      ((3 ^ (p.S.m (n + 1) - p.S.m n - contrExp p n) : ℕ) : ℝ) := by
    rw [div_eq_iff hH.ne', Nat.cast_pow, Nat.cast_ofNat]
    exact hside.symm
  have hcard : (contrTiles p n).card =
      (3 ^ (p.S.m (n + 1) - p.S.m n - contrExp p n)) ^ d := by
    unfold contrTiles
    rw [Fintype.card_piFinset]
    simp only [hq, show (2 * q + 1 - 1) / 2 = q by omega, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  rw [hcard, hK, Nat.cast_pow]

/-- The tail `e.contr.tail` on one run, from the mean bound at side `H`, the stopping
probability, and the scale inequalities. -/
theorem tail_of_mean_bound {p : ConstructionParams d} {kit : Kit d} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hEnv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P 1 p.η p.α a bs)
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
    (hσ : 0 < run.sigma n) (hσ' : 0 < run.sigma (n + 1)) (hε : 0 < p.S.eps n)
    (hε1 : p.S.eps n ≤ 1 / 100) (hε' : 0 ≤ p.S.eps (n + 1))
    (hr12 : run.sigma n ≤ (1 + 2 * p.S.eps n) * run.sigma (n + 1))
    (hr21 : run.sigma (n + 1) ≤ (1 + 2 * p.S.eps n) * run.sigma n)
    (hr2 : run.sigma n ≤ 2 * run.sigma (n + 1)) (hr2' : run.sigma (n + 1) ≤ 2 * run.sigma n)
    (hreal : B * ((261 ^ d * p.S.capN (n + 8) : ℕ) : ℝ) * (p.S.r n / contrSide p n) ^ d +
      p.S.r n ^ (-(1.6 * p.K.tau p.α)) ≤ p.S.eps n)
    (hmeanH : ∀ (w : Fin d → ℤ) (Y : Mat2 d),
      IsMeanCoarseGrained P (cube (latticePoint w) (contrSide p n))
        (fun ω => stageCoeff p run n (latticePoint w) (contrSide p n) (realize a bs ω)) Y →
      LoewnerLE Y ((1 + p.S.eps (n + 1) / 64) • Construction.bSigma (run.sigma (n + 1))))
    (hstop : ∀ w : Fin d → ℤ,
      P {ω | IsStopped p run n (good p kit run n) (latticePoint w) (realize a bs ω)} ≤
        ENNReal.ofReal (p.S.eps (n + 1) / 10 ^ 3))
    (hgap : (3 : ℝ) ^ p.S.m n < 2 * contrSide p n - 60 * p.S.r n)
    (hsize : 20 ≤ p.S.r (n + 1) / contrSide p n)
    (hquarter : p.S.bigL n ^ (1 / 4 : ℝ) ≤ p.S.r (n + 1) / contrSide p n)
    (htail : (4 * p.S.r (n + 1)) ^ d * ((4 : ℝ) ^ d * (2 * d) ^ 2 *
        (2 * Real.exp (-(((p.S.bigL n ^ (1 / 4 : ℝ) / 5) ^ d) *
          (p.S.eps (n + 1) / (400 * d)) ^ 2) / (2 * (14 * p.S.eps n) ^ 2)))) ≤
      Real.exp (-(p.S.r n ^ (2 * p.K.delta1 p.α) / 2)))
    (hd : 0 < d) (z : Fin d → ℤ) :
    P {ω | ¬ contrTest p run n (good p kit run n) z (realize a bs ω)} ≤
      ENNReal.ofReal (Real.exp (-(p.S.r n ^ (2 * p.K.delta1 p.α) / 2))) := by
  classical
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  have hT : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  have hZex (w : Fin d → ℤ) := exists_tilde_field (P := P) hRun hInd hLam hmeas (latticePoint w)
  choose Z hZm hZ using hZex
  -- the bound on every realization
  have hbound (w : Fin d → ℤ) : ∀ᵐ ω ∂P, ∀ k l,
      |sM (run.sigma (n + 1)) (Z w ω) k l - (1 : Mat2 d) k l| ≤ 7 * p.S.eps n := by
    filter_upwards [hReal] with ω hω k l
    have h2ε : 0 < 1 + 2 * p.S.eps n := by linarith only [hε]
    have hmain : (Z w ω).IsSymm ∧
        LoewnerLE (Z w ω) ((1 + 2 * p.S.eps n) • Construction.bSigma (run.sigma n)) ∧
        LoewnerLE ((1 + 2 * p.S.eps n)⁻¹ • Construction.bSigma (run.sigma n)) (Z w ω) := by
      by_cases hs : IsStopped p run n (good p kit run n) (latticePoint w) (realize a bs ω)
      · rw [(hZ w ω hω).1 hs]
        have h1 : (1 : ℝ) ≤ 1 + 2 * p.S.eps n := by linarith only [hε]
        refine ⟨?_, ?_, ?_⟩
        · exact Foundations.isSymm_bSigma _
        · have h := loewnerLE_smul_bSigma_mono (d := d) hσ h1
          rwa [one_smul] at h
        · have h := loewnerLE_smul_bSigma_mono (d := d) hσ (inv_le_one_of_one_le₀ h1)
          rwa [one_smul] at h
      · have hA := (hZ w ω hω).2 hs
        have hData : IsCGData (cube (latticePoint w) (contrSide p n))
            (stageCoeff p run n (latticePoint w) (contrSide p n) (realize a bs ω)) :=
          isCGData_cubeCoeff_of_induction hRun hInd hLam hω _ _
        have hup := realization_upper hRun hInd hLam hω hB0 (hB _ hω) (hglue _ hω) w hs hA
        have hup' : LoewnerLE (Z w ω) ((1 + 2 * p.S.eps n) •
            Construction.bSigma (run.sigma n)) :=
          loewnerLE_trans hup (loewnerLE_smul_bSigma_mono hσ (by linarith only [hreal]))
        have hne : (cube (latticePoint w) (contrSide p n)).Nonempty :=
          ⟨_, Foundations.PoincareForms.center_mem_cube _ hH⟩
        have hlow := cg_matrix_lower_of_upper hData hne hA hσ
          (by linarith only [hε] : (0 : ℝ) ≤ 2 * p.S.eps n) hup'
        exact ⟨hlow.1, hup', hlow.2⟩
    exact realization_scaled_bound hmain.1 hσ hσ' hε.le hε1 hr12 hr21 hmain.2.1 hmain.2.2 k l
  -- the mean of the stopped matrices
  have hmean (w : Fin d → ℤ) :
      (∀ i j, Integrable (fun ω => Z w ω i j) P) ∧
      LoewnerLE (Matrix.of fun i j => ∫ ω, Z w ω i j ∂P)
        ((1 + (p.S.eps (n + 1) / 64 + p.S.eps (n + 1) / 400)) •
          Construction.bSigma (run.sigma (n + 1))) := by
    obtain ⟨Y, hY⟩ := stage_mean_exists hRun hInd hLam hEnv hmeas hReal hB0 hB
      (latticePoint w) hH
    have hYle := hmeanH w Y hY
    obtain ⟨A, hA, hAint, hAY⟩ := hY
    have hZamb (i j : Fin d ⊕ Fin d) : Measurable fun ω => Z w ω i j :=
      (hZm w i j).mono (Foundations.fieldSigma_le hEnv _ _) le_rfl
    have hZA : ∀ᵐ ω ∂P,
        (IsStopped p run n (good p kit run n) (latticePoint w) (realize a bs ω) →
          Z w ω = Construction.bSigma (run.sigma n)) ∧
        (¬ IsStopped p run n (good p kit run n) (latticePoint w) (realize a bs ω) →
          Z w ω = A ω) := by
      filter_upwards [hReal, hA] with ω hω hMat
      refine ⟨(hZ w ω hω).1, fun hs => ?_⟩
      have hData : IsCGData (cube (latticePoint w) (contrSide p n))
          (stageCoeff p run n (latticePoint w) (contrSide p n) (realize a bs ω)) :=
        isCGData_cubeCoeff_of_induction hRun hInd hLam hω _ _
      exact ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp ((hZ w ω hω).2 hs)).unique
        ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat)
    have hZint (i j : Fin d ⊕ Fin d) : Integrable (fun ω => Z w ω i j) P := by
      refine Integrable.mono' ((hAint i j).norm.add
        (integrable_const ‖Construction.bSigma (d := d) (run.sigma n) i j‖))
        (hZamb i j).aestronglyMeasurable ?_
      filter_upwards [hZA] with ω h
      by_cases hs : IsStopped p run n (good p kit run n) (latticePoint w) (realize a bs ω)
      · rw [h.1 hs]
        exact le_add_of_nonneg_left (norm_nonneg _)
      · rw [h.2 hs]
        exact le_add_of_nonneg_right (norm_nonneg _)
    refine ⟨hZint, fun v => ?_⟩
    obtain ⟨G, hG, hGeq⟩ := exists_fieldSigma_event_ae_eq (a := a) (bs := bs) (P := P) hReal
      (measurableSet_isStopped_of_induction hRun hInd (latticePoint w))
    have hnull : NullMeasurableSet
        {ω | IsStopped p run n (good p kit run n) (latticePoint w) (realize a bs ω)} P :=
      ((Foundations.fieldSigma_le hEnv _ _) _ hG).nullMeasurableSet.congr hGeq
    obtain ⟨bn, hbn⟩ : ∃ bn, bn = v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v := ⟨_, rfl⟩
    have hbn0 : 0 ≤ bn := hbn ▸ quad_bSigma_nonneg_aux hσ v
    let I : Ω → ℝ :=
      {ω | IsStopped p run n (good p kit run n) (latticePoint w) (realize a bs ω)}.indicator
        fun _ => bn
    have hI : Integrable I P := (integrable_const bn).indicator₀ hnull
    have hpoint : ∀ᵐ ω ∂P, v ⬝ᵥ Z w ω *ᵥ v ≤ v ⬝ᵥ A ω *ᵥ v + I ω := by
      filter_upwards [hReal, hA, hZA] with ω hω hMat h
      by_cases hs : IsStopped p run n (good p kit run n) (latticePoint w) (realize a bs ω)
      · have hData : IsCGData (cube (latticePoint w) (contrSide p n))
            (stageCoeff p run n (latticePoint w) (contrSide p n) (realize a bs ω)) :=
          isCGData_cubeCoeff_of_induction hRun hInd hLam hω _ _
        obtain ⟨-, -, μ, M, hell⟩ := isCGData_iff_exists_ellipticOn.mp hData
        have hnn : 0 ≤ v ⬝ᵥ A ω *ᵥ v := coarseGrained_quadratic_nonneg hell
          ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat) v
        have e : I ω = bn := indicator_of_mem (a := ω) hs _
        rw [h.1 hs, e, ← hbn]
        exact le_add_of_nonneg_left hnn
      · have e : I ω = 0 := indicator_of_notMem (a := ω) hs _
        rw [h.2 hs, e, add_zero]
    have hq1 := quadratic_of_isMean hZint v
    have hq2 := quadratic_of_isMean hAint v
    have hmono := integral_mono_ae hq1.1 (hq2.1.add hI) hpoint
    simp only [Pi.add_apply] at hmono
    rw [integral_add hq2.1 hI, ← hq1.2, ← hq2.2, ← hAY] at hmono
    have hIint : ∫ ω, I ω ∂P ≤ p.S.eps (n + 1) / 10 ^ 3 * bn := by
      have e : ∫ ω, I ω ∂P = (P {ω | IsStopped p run n (good p kit run n) (latticePoint w)
          (realize a bs ω)}).toReal * bn := by
        change (∫ ω, ({ω | IsStopped p run n (good p kit run n) (latticePoint w)
          (realize a bs ω)}.indicator fun _ => bn) ω ∂P) = _
        rw [integral_indicator₀ hnull, integral_const, Measure.real,
          Measure.restrict_apply_univ, smul_eq_mul]
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hbn0
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hstop w)
      rwa [ENNReal.toReal_ofReal (div_nonneg hε' (by norm_num))] at h
    have hY1 := hYle v
    have hratio := bSigma_le_smul_bSigma (d := d) hσ hσ' hr2 hr2' v
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hY1 hratio ⊢
    rw [← hbn] at hratio
    obtain ⟨b', hb'⟩ : ∃ b', b' = v ⬝ᵥ Construction.bSigma (run.sigma (n + 1)) *ᵥ v :=
      ⟨_, rfl⟩
    have hb'0 : 0 ≤ b' := hb' ▸ quad_bSigma_nonneg_aux hσ' v
    rw [← hb'] at hY1 hratio ⊢
    have h3 := mul_le_mul_of_nonneg_left hratio
      (show 0 ≤ p.S.eps (n + 1) / 10 ^ 3 from div_nonneg hε' (by norm_num))
    have h4 := mul_nonneg hε' hb'0
    linarith only [hmono, hIint, hY1, h3, h4]
  -- one cube
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (4 : ℝ) ^ d * (2 * d) ^ 2 *
      (2 * Real.exp (-(((p.S.bigL n ^ (1 / 4 : ℝ) / 5) ^ d) *
        (p.S.eps (n + 1) / (400 * d)) ^ 2) / (2 * (14 * p.S.eps n) ^ 2))) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  let E (y : Fin d → ℤ) (ω : Ω) : Prop :=
    ∃ A : (Fin d → ℤ) → Mat2 d,
      (∀ j ∈ contrTiles p n,
        let x := latticePoint y + contrSide p n • latticePoint j
        let V := cube x (contrSide p n)
        let c := cubeCoeff p.K (holes p (run.state n (realize a bs ω)).labels)
          (run.state n (realize a bs ω)) (realize a bs ω) (run.sigma n) V
        (IsStopped p run n (good p kit run n) x (realize a bs ω) →
          A j = Construction.bSigma (run.sigma n)) ∧
        (¬ IsStopped p run n (good p kit run n) x (realize a bs ω) →
          IsCGData V c ∧ IsCoarseGrainedMatrix V c (A j))) ∧
      LoewnerLE ((contrSide p n / p.S.r (n + 1)) ^ d • ∑ j ∈ contrTiles p n, A j)
        ((1 + p.S.eps (n + 1) / 40) • Construction.bSigma (run.sigma (n + 1)))
  have hcube (y : Fin d → ℤ) : P {ω | ¬ E y ω} ≤ ENNReal.ofReal q := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hs0 : 0 ≤ p.S.eps (n + 1) / (400 * d) := div_nonneg hε' (by positivity)
    have hN : 0 < (p.S.bigL n ^ (1 / 4 : ℝ) / 5) ^ d := by
      have h : 0 < p.S.bigL n := by
        unfold ScaleParameters.bigL
        exact div_pos hT hr
      positivity
    have hcard : (p.S.bigL n ^ (1 / 4 : ℝ) / 5) ^ d ≤
        ((p.S.r (n + 1) / contrSide p n) / 5) ^ d := by
      refine pow_le_pow_left₀ ?_ (div_le_div_of_nonneg_right hquarter (by norm_num)) _
      refine div_nonneg (Real.rpow_nonneg ?_ _) (by norm_num)
      exact div_nonneg hT.le hr.le
    have hdev := measure_average_deviation_le p n (P := P) hEnv hscale hgap hsize y
      (fun j => Z (tileSite p n y j))
      (fun j i k => by
        have h := hZm (tileSite p n y j) i k
        rwa [latticePoint_tileSite] at h)
      (σ := run.sigma (n + 1)) (ε := p.S.eps n) (s := p.S.eps (n + 1) / (400 * d))
      (N := (p.S.bigL n ^ (1 / 4 : ℝ) / 5) ^ d) hε hs0 hN hcard
      (fun j => hbound (tileSite p n y j))
    rw [← hq] at hdev
    have hsub : ∀ᵐ ω ∂P, (¬ E y ω) → ¬ ∀ k l : Fin d ⊕ Fin d,
        |(∑ j ∈ contrTiles p n, (sM (run.sigma (n + 1)) (Z (tileSite p n y j) ω) k l -
          ∫ ω', sM (run.sigma (n + 1)) (Z (tileSite p n y j) ω') k l ∂P)) /
          ((contrTiles p n).card : ℝ)| ≤ p.S.eps (n + 1) / (400 * d) := by
      filter_upwards [hReal] with ω hω hE hdevω
      apply hE
      refine ⟨fun j => Z (tileSite p n y j) ω, fun j _ => ?_, ?_⟩
      · intro x V c
        have hx : x = latticePoint (tileSite p n y j) := (latticePoint_tileSite p n y j).symm
        have hZj := hZ (tileSite p n y j) ω hω
        rw [← hx] at hZj
        refine ⟨hZj.1, fun hs => ⟨?_, hZj.2 hs⟩⟩
        exact isCGData_cubeCoeff_of_induction hRun hInd hLam hω x (contrSide p n)
      · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((contrTiles p n).card : ℝ) := ⟨_, rfl⟩
        have hc0 : 0 < c := by
          rw [hc, card_contrTiles_eq]
          exact pow_pos (div_pos hT hH) _
        have hcoef : (contrSide p n / p.S.r (n + 1)) ^ d = c⁻¹ := by
          rw [hc, card_contrTiles_eq, ← inv_pow, inv_div]
        rw [hcoef]
        let M (j : Fin d → ℤ) : Mat2 d :=
          Matrix.of fun i k => ∫ ω', Z (tileSite p n y j) ω' i k ∂P
        have hEbar : LoewnerLE (c⁻¹ • ∑ j ∈ contrTiles p n, M j)
            ((1 + (p.S.eps (n + 1) / 64 + p.S.eps (n + 1) / 400)) •
              Construction.bSigma (run.sigma (n + 1))) := by
          intro v
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
            dotProduct_sum, inv_mul_le_iff₀ hc0]
          refine (Finset.sum_le_sum fun j _ => (hmean (tileSite p n y j)).2 v).trans_eq ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← hc]
        have hsMint (j : Fin d → ℤ) (k l : Fin d ⊕ Fin d) :
            sM (run.sigma (n + 1)) (M j) k l =
              ∫ ω', sM (run.sigma (n + 1)) (Z (tileSite p n y j) ω') k l ∂P := by
          change bscale (run.sigma (n + 1)) k * (∫ ω', Z (tileSite p n y j) ω' k l ∂P) *
              bscale (run.sigma (n + 1)) l =
            ∫ ω', bscale (run.sigma (n + 1)) k * Z (tileSite p n y j) ω' k l *
              bscale (run.sigma (n + 1)) l ∂P
          rw [integral_mul_const, integral_const_mul]
        have hsMsum (F : (Fin d → ℤ) → Mat2 d) (k l : Fin d ⊕ Fin d) :
            sM (run.sigma (n + 1)) (c⁻¹ • ∑ j ∈ contrTiles p n, F j) k l =
              c⁻¹ * ∑ j ∈ contrTiles p n, sM (run.sigma (n + 1)) (F j) k l := by
          simp only [sM, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
            Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        have h := loewnerLE_of_sM_entries hσ' hs0 hEbar
          (A := c⁻¹ • ∑ j ∈ contrTiles p n, Z (tileSite p n y j) ω) (fun k l => by
            rw [hsMsum, hsMsum, ← mul_sub, ← Finset.sum_sub_distrib]
            simp only [hsMint]
            rw [← div_eq_inv_mul, hc]
            exact hdevω k l)
        refine loewnerLE_trans h (loewnerLE_smul_bSigma_mono hσ' ?_)
        have e : 2 * (d : ℝ) * (p.S.eps (n + 1) / (400 * d)) = p.S.eps (n + 1) / 200 := by
          field_simp
          ring
        rw [e]
        linarith only [hε']
    exact (measure_mono_ae hsub).trans hdev
  -- the union bound
  have hTcast : (((3 : ℕ) ^ p.S.m (n + 1) : ℕ) : ℝ) = p.S.r (n + 1) := by
    unfold ScaleParameters.r
    push_cast
    rfl
  have hunion := measure_contraction_parents_failure_le P z
    (T := 3 ^ p.S.m (n + 1)) (by positivity) E (ENNReal.ofReal q)
    (fun y _ => hcube y)
  rw [hTcast] at hunion
  refine hunion.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) htail)
  rw [hq, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hTcast]

end IsotropicDrift.Construction.ContrMean

end
