/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.RunExists.Perm
import IsotropicDrift.Proofs.RunExists.LabelWidth
import IsotropicDrift.Proofs.RunExists.MatrixData
import IsotropicDrift.Proofs.CloseHarmonic.CubeEnergy
import IsotropicDrift.Proofs.ContrLocality.HoleLocality
import IsotropicDrift.Proofs.ContrLocality.PendingMeasurable
import IsotropicDrift.Proofs.ContrLocality.TileMatrix
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.ContractionStep2.Realization
import IsotropicDrift.Foundations.CoarseGrained.Inversion
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockScalar
import IsotropicDrift.Foundations.CoarseGrainedPerm.Covariance
import IsotropicDrift.Foundations.CoarseGrainedPerm.ExpectedEquivariance
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Existence of the next reference scalar (Section 3, Section 4, Section 10)

Under `𝒮(n)` the matrices `𝐀(T□₀; a_n^{∂(T□₀)})`, `T = r_{n+1}`, are measurable, bounded and
their mean is invariant under signed permutations. Hence the mean has positive scalar diagonal
blocks, and `σ_{n+1}` exists.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

universe u

variable {d : ℕ}

/-- A function on the realization space which is `F_m(W)`-measurable factors measurably through
the local integrals of the whole realization. -/
private theorem existsrun_factor {Lam : ℝ} {m : ℕ} {W : Set (PDE.Vec d)}
    {f : RealSpace d Lam → Mat2 d} (hf : Measurable[realSigmaOn Lam m W] f) :
    ∃ Φ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) → Mat2 d,
      (∀ i j, Measurable fun s => Φ s i j) ∧
        ∀ ω : RealSpace d Lam, Φ (restrictField Set.univ ω.1.a ω.1.b) = f ω := by
  let res (s : BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d))
      (E : BoundedBorel W) : PDE.Mat d × (Fin (m + 1) → PDE.Vec d) :=
    ((s ⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩).1,
      fun k => (s ⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩).2 k)
  have hres : Measurable res := by
    refine Measurable.of_eval fun E => Measurable.prodMk (measurable_pi_apply _).fst ?_
    exact Measurable.of_eval fun k => (measurable_pi_apply k.val).comp
      (measurable_pi_apply (⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩ :
        BoundedBorel (Set.univ : Set (PDE.Vec d)))).snd
  let T (ω : RealSpace d Lam) := res (restrictField Set.univ ω.1.a ω.1.b)
  have hcomap : realSigmaOn Lam m W = MeasurableSpace.comap T inferInstance := by
    unfold realSigmaOn realSigma
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [hcomap] at hf
  let : MeasurableSpace (RealSpace d Lam) := MeasurableSpace.comap T inferInstance
  have hentry (i j : Fin d ⊕ Fin d) : ∃ g : _ → ℝ, Measurable g ∧
      (fun ω => f ω i j) = g ∘ T :=
    Measurable.exists_eq_measurable_comp (f := T)
      ((hf.eval_matrix (i := i) (j := j)))
  choose g hg hfg using hentry
  refine ⟨fun s => Matrix.of fun i j => g i j (res s), fun i j => (hg i j).comp hres,
    fun ω => ?_⟩
  ext i j
  exact (congrFun (hfg i j) ω).symm

/-- The next reference scalar exists under `𝒮(n)` (Section 3, Section 4, Section 10). -/
theorem existsrun_stepReference (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∃ σ : ℝ, IsMeanReferenceScalar P (cube 0 (p.S.r (n + 1)))
        (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω)) (X ω)
          (run.sigma n) (cube 0 (p.S.r (n + 1)))) σ := by
  obtain ⟨B, hB, hbound⟩ := stage_cube_energy_bound_closed hd
  have hscales := ForHierarchyScales.and (existsrun_label_width (d := d))
    (ForHierarchyScales.and (pendingMaterial_local hd)
      (ForHierarchyScales.and (measurableSet_mem_pendingMaterial.{0} hd) hbound))
  have htriv : ForConstructionsK (d := d) fun _ _ _ _ _ _ => True := by
    intro κ
    unfold EventuallyDim EventuallyScales
    simp
  refine ForConstructionsK.of_env htriv _ hscales ?_
  intro κ p kit Ω _ P _ a bs _ _ hη hη' hL1 hL2 henv _ hell hscale hsym _
    ⟨hwidth, hlocal, hpend, hbound⟩ _ run n hRun hInd
  have hReal := ae_realize_mem_of_pos (by omega : 0 < d) hη.le henv hell hscale
  have hL : p.Lam ≤ 1 + p.K.c0 := hL2.trans (add_le_add_right hη'.le _)
  set T := p.S.r (n + 1) with hTdef
  have hT : 0 < T := by
    rw [hTdef]
    unfold ScaleParameters.r
    positivity
  let Q := cube (0 : PDE.Vec d) T
  have hQ := PoincareForms.isOpenBoundedConvexDomain_cube (0 : PDE.Vec d) T
  have hne : Q.Nonempty := by
    change (cube (0 : PDE.Vec d) T).Nonempty
    rw [PoincareForms.cube_eq_metric_ball _ hT]
    exact ⟨0, Metric.mem_ball_self (half_pos hT)⟩
  let c (ω : Realization d) : PDE.Vec d → PDE.Mat d :=
    cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n) Q
  have hData (ω : RealSpace d p.Lam) : IsCGData Q (c ω.1) :=
    isCGData_cubeCoeff_of_induction hRun hInd hL1 ω.property 0 T
  let f (ω : RealSpace d p.Lam) : Mat2 d := coarseGrainedMatrix Q (c ω.1) (hData ω)
  have hfm := measurable_tileMatrix hRun hInd hL1 (hwidth n) (hlocal n)
    (fun H Q => hpend n H Q) (0 : PDE.Vec d) hT hData
  obtain ⟨Φ, hΦ, hΦf⟩ := existsrun_factor (f := f) hfm
  have hf (ω : RealSpace d p.Lam) : IsCoarseGrainedMatrix Q (c ω.1) (f ω) :=
    (coarseGrainedMatrix_spec (hData ω)).1
  let ξ (ω : Ω) := restrictField (Set.univ : Set (PDE.Vec d)) (a ω) (fun m => bs m ω)
  have hξ : Measurable ξ := measurable_restrictField henv Set.univ
  let A (ω : Ω) : Mat2 d := Φ (ξ ω)
  have hAf (ω : Ω) (hω : InRealizationSpace p.Lam (realize a bs ω)) :
      A ω = f ⟨realize a bs ω, hω⟩ := hΦf ⟨realize a bs ω, hω⟩
  have hA : ∀ᵐ ω ∂P, IsCoarseGrainedMatrix Q (c (realize a bs ω)) (A ω) :=
    hReal.mono fun ω hω =>
      (hAf ω hω).symm ▸ hf ⟨realize a bs ω, hω⟩
  have hCG : ∀ᵐ ω ∂P, (∃ μ M : ℝ, EllipticOn Q (c (realize a bs ω)) μ M) ∧
      IsCoarseGrained Q (c (realize a bs ω)) (A ω) := by
    filter_upwards [hReal, hA] with ω hω hMat
    exact ⟨(isCGData_iff_exists_ellipticOn.mp (hData ⟨_, hω⟩)).2.2,
      (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat⟩
  have hσ : 0 < run.sigma n := by
    have h := (abs_le.mp hInd.h3_sigma).1
    linarith only [h, p.K.cEff_le]
  have hInt (i j : Fin d ⊕ Fin d) : Integrable (fun ω => A ω i j) P := by
    refine Integrable.of_bound ((hΦ i j).comp hξ).aestronglyMeasurable
      (B * (run.sigma n + (run.sigma n)⁻¹)) ?_
    filter_upwards [hReal, hA, hCG] with ω hω hMat hcg
    obtain ⟨⟨μ, M, hE⟩, hcg⟩ := hcg
    have hlo := hbound p.E p.η p.Lam hL1 hL P (realize a bs) kit run n hRun hInd
      (realize a bs ω) hω 0 T hT (A ω) hMat
    rw [Real.norm_eq_abs]
    refine existsrun_abs_apply_le hcg.1 (coarseGrained_quadratic_nonneg hE hcg)
      (fun k => ?_) i j
    have hk := hlo (Pi.single k 1)
    simp only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply,
      Matrix.smul_apply, smul_eq_mul] at hk
    exact hk.trans (mul_le_mul_of_nonneg_left (existsrun_bSigma_diag_le hσ k) hB)
  obtain ⟨hsymm, hpsd, hswap⟩ := expected_coarseGrained_swapBound hQ.isOpen
    hQ.isBoundedDomain.isBounded hne hCG hInt
  have hpos := hswap.posDef hsymm hpsd
  have hinv (R : PDE.Mat d) (hR : Homogenization.IsSignedPermutationMatrix R) :
      diagBlock Rᵀ * expectedMatrix A P * diagBlock R = expectedMatrix A P := by
    let ξR (ω : Ω) := restrictField (Set.univ : Set (PDE.Vec d))
      ((realize a bs ω).perm R).a ((realize a bs ω).perm R).b
    have hξR : AEMeasurable ξR P := by
      have h : Measurable ξR := by
        have henvR : IsRandomEnvironment (fun ω => ((realize a bs ω).perm R).a)
            (fun m ω => ((realize a bs ω).perm R).b m) := by
          have hmv : Continuous fun x : PDE.Vec d => R *ᵥ x :=
            continuous_const.matrix_mulVec continuous_id
          have hq : Measurable fun q : Ω × PDE.Vec d => (q.1, R *ᵥ q.2) :=
            measurable_fst.prodMk (hmv.measurable.comp measurable_snd)
          refine ⟨?_, fun m => ?_⟩
          · refine Measurable.of_eval_matrix _ fun i j => ?_
            change Measurable fun q : Ω × PDE.Vec d =>
              ∑ k, (∑ l, Rᵀ i l * a q.1 (R *ᵥ q.2) l k) * R k j
            exact Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun l _ =>
              measurable_const.mul ((henv.1.eval_matrix (i := l) (j := k)).comp hq)).mul_const _
          · refine Measurable.of_eval fun i => ?_
            change Measurable fun q : Ω × PDE.Vec d => ∑ l, Rᵀ i l * bs m q.1 (R *ᵥ q.2) l
            exact Finset.measurable_sum _ fun l _ =>
              measurable_const.mul ((measurable_pi_apply l).comp ((henv.2 m).comp hq))
        exact measurable_restrictField henvR Set.univ
      exact h.aemeasurable
    have hlaw : P.map ξR = P.map ξ := hsym R hR
    have hcov : ∀ᵐ ω ∂P, Φ (ξR ω) = diagBlock Rᵀ * A ω * diagBlock R := by
      filter_upwards [hReal, hA] with ω hω hMat
      have hω' := existsrun_inRealizationSpace_perm hω hR
      have h1 : Φ (ξR ω) = f ⟨_, hω'⟩ := hΦf ⟨_, hω'⟩
      have h2 := ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat).orthogonal
        (R := R) hR.transpose_mul_self
      have h3 := (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (hf ⟨_, hω'⟩)
      have hc : c ((realize a bs ω).perm R) =
          fun x => Rᵀ * c (realize a bs ω) (R *ᵥ x) * R :=
        existsrun_cubeCoeff_perm (p := p) hInd.h1_state.2.2
          (fun β hβ => ((hInd.h2 _ hω).1.1.1 β hβ).2.2) hR (run.sigma n) T
      have himg : (fun x => Rᵀ *ᵥ x) '' Q = Q := existsrun_mulVec_image_centredCube hR T
      rw [himg, ← hc] at h2
      rw [h1]
      exact h3.unique h2
    have hsame := expectedMatrix_comp_eq_of_map_eq hξ.aemeasurable hξR hlaw hΦ
    calc diagBlock Rᵀ * expectedMatrix A P * diagBlock R
        = expectedMatrix (fun ω => diagBlock Rᵀ * A ω * diagBlock R) P :=
          (expectedMatrix_mul_mul _ _ hInt).symm
      _ = expectedMatrix (fun ω => Φ (ξR ω)) P := by
          ext i j
          exact integral_congr_ae (hcov.mono fun ω h => (congrArg (· i j) (congrFun
            (congrArg (fun M : Mat2 d => (fun _ : Unit => M)) h) ())).symm)
      _ = expectedMatrix A P := hsame
  obtain ⟨ξ₁, μ, ξ₂, hX⟩ := blockScalar_of_signedPermutation_invariant _ hsymm hinv
  let i : Fin d := ⟨0, by omega⟩
  have h1 : 0 < ξ₁ := by
    have h := hpos.diag_pos (i := Sum.inl i)
    rw [hX] at h
    simpa using h
  have h2 : 0 < ξ₂ := by
    have h := hpos.diag_pos (i := Sum.inr i)
    rw [hX] at h
    simpa using h
  refine ⟨Real.sqrt (ξ₁ / ξ₂), expectedMatrix A P, ⟨A, hA, hInt, rfl⟩, ξ₁, ξ₂, h1, h2,
    ?_, ?_, rfl⟩
  · rw [hX]
    rfl
  · rw [hX]
    rfl

end IsotropicDrift.Construction

end
