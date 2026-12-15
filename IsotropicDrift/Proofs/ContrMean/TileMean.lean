/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrMean.TileData
public import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
public import IsotropicDrift.Foundations.LABlocks.SigmaStar
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.RunExists.Perm
import IsotropicDrift.Proofs.RunExists.MatrixData
import IsotropicDrift.Foundations.CoarseGrained.Inversion
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockScalar
import IsotropicDrift.Foundations.CoarseGrainedPerm.Covariance
import IsotropicDrift.Foundations.CoarseGrainedPerm.ExpectedEquivariance
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Proofs.Cover.Stationary

/-! # The means of the stage tile matrices (Section 10, "by (A1), (H1) and the covariance")

The mean `E A(V; a_n^{∂V})` exists, does not depend on the integer centre of the cube `V`, and
for a centred cube it has scalar blocks and satisfies the swap bound. -/

public section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace IsotropicDrift.Construction.ContrMean

open Foundations

variable {d : ℕ}

section

variable {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → PDE.Vec d → PDE.Mat d}
  {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {run : Run d} {n : ℕ}

omit [IsProbabilityMeasure P] in
/-- The mean of the stage tile matrices is unique. -/
theorem stage_mean_unique {x : PDE.Vec d} {R : ℝ}
    (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω)) {Y Y' : Mat2 d}
    (h : IsMeanCoarseGrained P (cube x R) (fun ω => stageCoeff p run n x R (realize a bs ω)) Y)
    (h' : IsMeanCoarseGrained P (cube x R) (fun ω => stageCoeff p run n x R (realize a bs ω))
      Y') : Y = Y' := by
  obtain ⟨A, hA, -, rfl⟩ := h
  obtain ⟨A', hA', -, rfl⟩ := h'
  have hae : ∀ᵐ ω ∂P, A ω = A' ω := by
    filter_upwards [hReal, hA, hA'] with ω hω h1 h2
    have hData : IsCGData (cube x R) (stageCoeff p run n x R (realize a bs ω)) :=
      isCGData_cubeCoeff_of_induction hRun hInd hLam hω x R
    exact (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp h1 |>.unique
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp h2)
  ext i j
  exact integral_congr_ae (hae.mono fun ω h => by simp only [h])

/-- The stage tile matrices have a mean: an integrable version exists. -/
theorem stage_mean_exists (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hEnv : IsRandomEnvironment a bs)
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
    (x : PDE.Vec d) {R : ℝ} (hR : 0 < R) :
    ∃ Y : Mat2 d, IsMeanCoarseGrained P (cube x R)
      (fun ω => stageCoeff p run n x R (realize a bs ω)) Y := by
  obtain ⟨A, -, hAm, -, hA, -⟩ := exists_tile_field hRun hInd hLam hmeas x hR
  have hσ : 0 < run.sigma n := by
    have h := (abs_le.mp hInd.h3_sigma).1
    linarith only [h, p.K.cEff_le]
  have hAae : ∀ᵐ ω ∂P, IsCoarseGrainedMatrix (cube x R)
      (stageCoeff p run n x R (realize a bs ω)) (A ω) := hReal.mono hA
  have hInt (i j : Fin d ⊕ Fin d) : Integrable (fun ω => A ω i j) P := by
    have hm : Measurable fun ω => A ω i j :=
      (hAm i j).mono (Foundations.fieldSigma_le hEnv _ _) le_rfl
    refine Integrable.of_bound hm.aestronglyMeasurable
      (B * (run.sigma n + (run.sigma n)⁻¹)) ?_
    filter_upwards [hReal, hAae] with ω hω hMat
    have hData : IsCGData (cube x R) (stageCoeff p run n x R (realize a bs ω)) :=
      isCGData_cubeCoeff_of_induction hRun hInd hLam hω x R
    obtain ⟨-, -, μ, M, hE⟩ := isCGData_iff_exists_ellipticOn.mp hData
    have hcg := (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat
    have hlo := hB _ hω x R hR (A ω) hMat
    rw [Real.norm_eq_abs]
    refine existsrun_abs_apply_le hcg.1 (coarseGrained_quadratic_nonneg hE hcg)
      (fun k => ?_) i j
    have hk := hlo (Pi.single k 1)
    simp only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply,
      Matrix.smul_apply, smul_eq_mul] at hk
    exact hk.trans (mul_le_mul_of_nonneg_left (existsrun_bSigma_diag_le hσ k) hB0)
  exact ⟨_, A, hAae, hInt, rfl⟩

omit [IsProbabilityMeasure P] in
/-- The stage mean matrices are positive semidefinite. -/
theorem stage_mean_quadratic_nonneg (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {x : PDE.Vec d} {R : ℝ} {Y : Mat2 d}
    (h : IsMeanCoarseGrained P (cube x R) (fun ω => stageCoeff p run n x R (realize a bs ω)) Y)
    (v : Vec2 d) : 0 ≤ v ⬝ᵥ Y *ᵥ v := by
  obtain ⟨A, hA, hInt, rfl⟩ := h
  change 0 ≤ v ⬝ᵥ expectedMatrix A P *ᵥ v
  rw [quadratic_expectedMatrix A hInt]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hReal, hA] with ω hω hMat
  have hData : IsCGData (cube x R) (stageCoeff p run n x R (realize a bs ω)) :=
    isCGData_cubeCoeff_of_induction hRun hInd hLam hω x R
  obtain ⟨-, -, μ, M, hE⟩ := isCGData_iff_exists_ellipticOn.mp hData
  exact coarseGrained_quadratic_nonneg hE
    ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat) v

omit [IsProbabilityMeasure P] in
/-- Stationarity: the stage mean does not change under an integer translation of the cube
(Section 10). -/
theorem stage_mean_shift (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hEnv : IsRandomEnvironment a bs) (hSt : Stationarity P a bs)
    (hmeas : ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ hData : (∀ ω : RealSpace d p.Lam, IsCGData (cube x R) (stageCoeff p run n x R ω.val)),
      Measurable[realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube x R))]
        (fun ω : RealSpace d p.Lam => coarseGrainedMatrix (cube x R)
          (stageCoeff p run n x R ω.val) (hData ω)))
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    (z : Fin d → ℤ) (x : PDE.Vec d) {R : ℝ} (hR : 0 < R) {Y : Mat2 d}
    (h : IsMeanCoarseGrained P (cube (x + latticePoint z) R)
      (fun ω => stageCoeff p run n (x + latticePoint z) R (realize a bs ω)) Y) :
    IsMeanCoarseGrained P (cube x R) (fun ω => stageCoeff p run n x R (realize a bs ω)) Y := by
  obtain ⟨A, hA, hInt, hY⟩ := h
  obtain ⟨A₀, Φ, hA₀m, hΦ, hA₀, hΦf⟩ := exists_tile_field hRun hInd hLam hmeas x hR
  let ξ (ω : Ω) := restrictField (Set.univ : Set (PDE.Vec d)) (a ω) (fun m => bs m ω)
  let ξz (ω : Ω) := restrictField (Set.univ : Set (PDE.Vec d))
    ((realize a bs ω).shift z).a ((realize a bs ω).shift z).b
  have hξ : Measurable ξ := measurable_restrictField hEnv Set.univ
  have hξz : Measurable ξz := by
    have hp : Measurable (fun q : Ω × PDE.Vec d => (q.1, q.2 + latticePoint z)) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    have henv' : IsRandomEnvironment (fun ω x => a ω (x + latticePoint z))
        (fun m ω x => bs m ω (x + latticePoint z)) :=
      ⟨hEnv.1.comp hp, fun m => (hEnv.2 m).comp hp⟩
    exact measurable_restrictField henv' Set.univ
  have hlaw : P.map ξz = P.map ξ := hSt z
  have h0 : A₀ =ᵐ[P] fun ω => Φ (ξ ω) := by
    filter_upwards [hReal] with ω hω
    have hData : IsCGData (cube x R) (stageCoeff p run n x R (realize a bs ω)) :=
      isCGData_cubeCoeff_of_induction hRun hInd hLam hω x R
    have h1 := hΦf ⟨_, hω⟩
    exact ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (hA₀ ω hω)).unique
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp h1)
  have hz : A =ᵐ[P] fun ω => Φ (ξz ω) := by
    filter_upwards [hReal, hA] with ω hω hMat
    have hω' := Cover.inRealizationSpace_shift hω z
    have h1 : IsCoarseGrainedMatrix (cube x R)
        (stageCoeff p run n x R ((realize a bs ω).shift z)) (A ω) :=
      isCoarseGrainedMatrix_shift hRun hInd hLam hω z x R hMat
    have h2 := hΦf ⟨_, hω'⟩
    exact ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp h1).unique
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp h2)
  have hInt0 (i j : Fin d ⊕ Fin d) : Integrable (fun ω => Φ (ξ ω) i j) P := by
    have hm : AEStronglyMeasurable (fun s => Φ s i j) (P.map ξ) :=
      (hΦ i j).aestronglyMeasurable
    refine (integrable_map_measure hm hξ.aemeasurable).mp ?_
    rw [← hlaw]
    refine (integrable_map_measure (hΦ i j).aestronglyMeasurable hξz.aemeasurable).mpr ?_
    exact (hInt i j).congr (hz.mono fun ω h => by simp only [Function.comp_apply, h])
  have hsame := expectedMatrix_comp_eq_of_map_eq hξ.aemeasurable hξz.aemeasurable hlaw hΦ
  have hA₀int (i j : Fin d ⊕ Fin d) : Integrable (fun ω => A₀ ω i j) P :=
    (hInt0 i j).congr (h0.mono fun ω h => by simp only [h])
  refine ⟨A₀, hReal.mono hA₀, hA₀int, ?_⟩
  rw [hY]
  have e1 : (Matrix.of fun i j => ∫ ω, A ω i j ∂P) = expectedMatrix (fun ω => Φ (ξz ω)) P := by
    ext i j
    exact integral_congr_ae (hz.mono fun ω h => by simp only [h])
  have e2 : (Matrix.of fun i j => ∫ ω, A₀ ω i j ∂P) = expectedMatrix (fun ω => Φ (ξ ω)) P := by
    ext i j
    exact integral_congr_ae (h0.mono fun ω h => by simp only [h])
  rw [e1, e2, hsame]

/-- For a centred cube the stage mean is symmetric, satisfies the swap bound, is positive
definite and has scalar blocks (Section 10, by (A4) and the covariance of `d.face`). -/
theorem stage_mean_centred (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hEnv : IsRandomEnvironment a bs) (hSym : SignedPermutationSymmetry P a bs)
    (hmeas : ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ hData : (∀ ω : RealSpace d p.Lam, IsCGData (cube x R) (stageCoeff p run n x R ω.val)),
      Measurable[realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube x R))]
        (fun ω : RealSpace d p.Lam => coarseGrainedMatrix (cube x R)
          (stageCoeff p run n x R ω.val) (hData ω)))
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {R : ℝ} (hR : 0 < R) {Y : Mat2 d}
    (h : IsMeanCoarseGrained P (cube 0 R) (fun ω => stageCoeff p run n 0 R (realize a bs ω)) Y) :
    SwapBound Y ∧ Y.PosDef ∧ ∃ α μ β : ℝ, Y = scalarBlocks α β μ := by
  obtain ⟨A₀, Φ, hA₀m, hΦ, hA₀, hΦf⟩ := exists_tile_field hRun hInd hLam hmeas (0 : PDE.Vec d) hR
  obtain ⟨A, hA, hInt, rfl⟩ := h
  let Q := cube (0 : PDE.Vec d) R
  have hQ := PoincareForms.isOpenBoundedConvexDomain_cube (0 : PDE.Vec d) R
  have hne : Q.Nonempty := by
    change (cube (0 : PDE.Vec d) R).Nonempty
    rw [PoincareForms.cube_eq_metric_ball _ hR]
    exact ⟨0, Metric.mem_ball_self (half_pos hR)⟩
  have hData (ω : RealSpace d p.Lam) : IsCGData Q (stageCoeff p run n 0 R ω.val) :=
    isCGData_cubeCoeff_of_induction hRun hInd hLam ω.property 0 R
  have hCG : ∀ᵐ ω ∂P, (∃ μ M : ℝ, EllipticOn Q (stageCoeff p run n 0 R (realize a bs ω)) μ M) ∧
      IsCoarseGrained Q (stageCoeff p run n 0 R (realize a bs ω)) (A ω) := by
    filter_upwards [hReal, hA] with ω hω hMat
    exact ⟨(isCGData_iff_exists_ellipticOn.mp (hData ⟨_, hω⟩)).2.2,
      (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat⟩
  obtain ⟨hsymm, hpsd, hswap⟩ := expected_coarseGrained_swapBound hQ.isOpen
    hQ.isBoundedDomain.isBounded hne hCG hInt
  have hpos := hswap.posDef hsymm hpsd
  let ξ (ω : Ω) := restrictField (Set.univ : Set (PDE.Vec d)) (a ω) (fun m => bs m ω)
  have hξ : Measurable ξ := measurable_restrictField hEnv Set.univ
  have hAΦ : A =ᵐ[P] fun ω => Φ (ξ ω) := by
    filter_upwards [hReal, hA] with ω hω hMat
    have h1 := hΦf ⟨_, hω⟩
    exact ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat).unique
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp h1)
  have hinv (O : PDE.Mat d) (hO : Homogenization.IsSignedPermutationMatrix O) :
      diagBlock Oᵀ * expectedMatrix A P * diagBlock O = expectedMatrix A P := by
    let ξR (ω : Ω) := restrictField (Set.univ : Set (PDE.Vec d))
      ((realize a bs ω).perm O).a ((realize a bs ω).perm O).b
    have hξR : Measurable ξR := by
      have henvR : IsRandomEnvironment (fun ω => ((realize a bs ω).perm O).a)
          (fun m ω => ((realize a bs ω).perm O).b m) := by
        have hmv : Continuous fun x : PDE.Vec d => O *ᵥ x :=
          continuous_const.matrix_mulVec continuous_id
        have hq : Measurable fun q : Ω × PDE.Vec d => (q.1, O *ᵥ q.2) :=
          measurable_fst.prodMk (hmv.measurable.comp measurable_snd)
        refine ⟨?_, fun m => ?_⟩
        · refine Measurable.of_eval_matrix _ fun i j => ?_
          change Measurable fun q : Ω × PDE.Vec d =>
            ∑ k, (∑ l, Oᵀ i l * a q.1 (O *ᵥ q.2) l k) * O k j
          exact Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun l _ =>
            measurable_const.mul ((hEnv.1.eval_matrix (i := l) (j := k)).comp hq)).mul_const _
        · refine Measurable.of_eval fun i => ?_
          change Measurable fun q : Ω × PDE.Vec d => ∑ l, Oᵀ i l * bs m q.1 (O *ᵥ q.2) l
          exact Finset.measurable_sum _ fun l _ =>
            measurable_const.mul ((measurable_pi_apply l).comp ((hEnv.2 m).comp hq))
      exact measurable_restrictField henvR Set.univ
    have hlaw : P.map ξR = P.map ξ := hSym O hO
    have hcov : ∀ᵐ ω ∂P, Φ (ξR ω) = diagBlock Oᵀ * A ω * diagBlock O := by
      filter_upwards [hReal, hA] with ω hω hMat
      have hω' := existsrun_inRealizationSpace_perm hω hO
      have h1 := hΦf ⟨_, hω'⟩
      have h2 := ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat).orthogonal
        (R := O) hO.transpose_mul_self
      have hc : stageCoeff p run n 0 R ((realize a bs ω).perm O) =
          fun x => Oᵀ * stageCoeff p run n 0 R (realize a bs ω) (O *ᵥ x) * O :=
        existsrun_cubeCoeff_perm (p := p) hInd.h1_state.2.2
          (stage_generation_le hInd hω) hO (run.sigma n) R
      have himg : (fun x => Oᵀ *ᵥ x) '' Q = Q := existsrun_mulVec_image_centredCube hO R
      rw [himg, ← hc] at h2
      exact ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp h1).unique h2
    have hsame := expectedMatrix_comp_eq_of_map_eq hξ.aemeasurable hξR.aemeasurable hlaw hΦ
    have e0 : expectedMatrix (fun ω => Φ (ξ ω)) P = expectedMatrix A P := by
      ext i j
      exact integral_congr_ae (hAΦ.mono fun ω h => by simp only [h])
    calc diagBlock Oᵀ * expectedMatrix A P * diagBlock O
        = expectedMatrix (fun ω => diagBlock Oᵀ * A ω * diagBlock O) P :=
          (expectedMatrix_mul_mul _ _ hInt).symm
      _ = expectedMatrix (fun ω => Φ (ξR ω)) P := by
          ext i j
          exact integral_congr_ae (hcov.mono fun ω h => by simp only [h])
      _ = expectedMatrix A P := hsame.trans e0
  obtain ⟨α, μ, β, hX⟩ := blockScalar_of_signedPermutation_invariant _ hsymm hinv
  exact ⟨hswap, hpos, α, μ, β, hX⟩

end

end IsotropicDrift.Construction.ContrMean

end
