/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrPremisesA.TileMatrices
public import IsotropicDrift.Proofs.ContrPremisesA.PermGlued
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Proofs.RunExists.MatrixData
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-!
# Integrability and symmetry of the mean of the glued coarse-grained matrix

`p.contraction.step`, Step 3(a) (Section 10): the coarse-grained matrix on the parent
cube `W` of the glued coefficient is a measurable function of the field, with bounded entries, and
its expectation is invariant under the conjugation by signed permutations.
-/

public section

open MeasureTheory ProbabilityTheory Set Matrix

namespace IsotropicDrift.Construction

open Foundations Foundations.ContractionClaim

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {p : ConstructionParams d} {kit : Kit d}
  {P : Measure Ω} {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
  {run : Run d} {n : ℕ}

/-- The coarse-grained matrix of the glued coefficient is a measurable function of the
whole-field datum. -/
theorem exists_glued_matrix_factor
    (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hwidth : ∀ H, IsAdmissibleHierarchy p.S n H → ∀ β ∈ H,
      p.K.rSep * β.radius ≤ p.S.r n ∧ β.radius ≤ p.S.r n)
    (hlocal : ∀ H, IsAdmissibleHierarchy p.S n H → ∀ (Pend : Set (PendingEntry d))
      (V : Set (PDE.Vec d)), ∀ u ∈ V, (u ∈ pendingMaterial (holeSet H) Pend ↔
        u ∈ pendingMaterial (holeSet (labelsMeeting (thicken (3 * p.S.r n) V) H))
          (pendingMeeting (thicken (3 * p.S.r n) V) Pend)))
    (hpend : ∀ {Ω : Type} [MeasurableSpace Ω]
      (H : Ω → Set (Label d)) (Q : Ω → Set (PendingEntry d)),
      (∀ ω, IsAdmissibleHierarchy p.S n (H ω)) → (∀ ω, (H ω).Finite) →
      (∀ E : Set (Label d), MeasurableSet E → Measurable fun ω => (H ω ∩ E).encard) →
      (∀ E : Set (PendingEntry d), MeasurableSet E → Measurable fun ω => (Q ω ∩ E).encard) →
      MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ pendingMaterial (holeSet (H q.1)) (Q q.1)})
    {ι : Type*} [Fintype ι] (z : ι → PDE.Vec d) {R : ℝ} (hR : 0 < R) {w : PDE.Vec d} {ℓ : ℝ}
    (hsub : ∀ i, cube (z i) R ⊆ cube w ℓ)
    (hCG : ∀ ω : RealSpace d p.Lam, IsCGData (cube w ℓ) (gluedTileCoeff p run n z R ω.1)) :
    ∃ Φ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) → Mat2 d,
      (∀ i j, Measurable fun s => Φ s i j) ∧
        ∀ ω : RealSpace d p.Lam, Φ (restrictField Set.univ ω.1.a ω.1.b) =
          coarseGrainedMatrix (cube w ℓ) (gluedTileCoeff p run n z R ω.1) (hCG ω) := by
  obtain ⟨G, hGm, hGae⟩ := exists_glued_representative hRun hInd hLam hwidth hlocal hpend z hR hsub
  have hQ := PoincareForms.isOpenBoundedConvexDomain_cube w ℓ
  have hfm : Measurable[realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube w ℓ))]
      (fun ω : RealSpace d p.Lam => coarseGrainedMatrix (cube w ℓ)
        (gluedTileCoeff p run n z R ω.1) (hCG ω)) := by
    let : MeasurableSpace (RealSpace d p.Lam) :=
      realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube w ℓ))
    exact measurable_coarseGrainedMatrix_of_rep hQ.isOpen hQ.isBoundedDomain.isBounded hCG hGm
      (fun ω => ae_restrict_of_ae (hGae ω))
  refine exists_univ_factor_mat2 (U := thicken (15 * p.S.r n) (cube w ℓ))
    (m := p.S.m n) (f := fun ω => coarseGrainedMatrix (cube w ℓ)
      (gluedTileCoeff p run n z R ω.1) (hCG ω)) fun i j => ?_
  let : MeasurableSpace (RealSpace d p.Lam) :=
    realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube w ℓ))
  exact hfm.eval_matrix (i := i) (j := j)

/-- The coarse-grained matrix of the glued coefficient is integrable. -/
theorem glued_integrable [IsFiniteMeasure P]
    (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hwidth : ∀ H, IsAdmissibleHierarchy p.S n H → ∀ β ∈ H,
      p.K.rSep * β.radius ≤ p.S.r n ∧ β.radius ≤ p.S.r n)
    (hlocal : ∀ H, IsAdmissibleHierarchy p.S n H → ∀ (Pend : Set (PendingEntry d))
      (V : Set (PDE.Vec d)), ∀ u ∈ V, (u ∈ pendingMaterial (holeSet H) Pend ↔
        u ∈ pendingMaterial (holeSet (labelsMeeting (thicken (3 * p.S.r n) V) H))
          (pendingMeeting (thicken (3 * p.S.r n) V) Pend)))
    (hpend : ∀ {Ω : Type} [MeasurableSpace Ω]
      (H : Ω → Set (Label d)) (Q : Ω → Set (PendingEntry d)),
      (∀ ω, IsAdmissibleHierarchy p.S n (H ω)) → (∀ ω, (H ω).Finite) →
      (∀ E : Set (Label d), MeasurableSet E → Measurable fun ω => (H ω ∩ E).encard) →
      (∀ E : Set (PendingEntry d), MeasurableSet E → Measurable fun ω => (Q ω ∩ E).encard) →
      MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ pendingMaterial (holeSet (H q.1)) (Q q.1)})
    (hEnv : IsRandomEnvironment a bs)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    (hσ : 0 < run.sigma n) {B : ℝ} (hB0 : 0 ≤ B) (δ : ℝ) (hδ : 0 ≤ δ)
    (hB : ∀ ω, InRealizationSpace p.Lam ω → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R) (tileCoeff p run n x R ω) A →
        LoewnerLE A (B • bSigma (run.sigma n)))
    (hglue : ∀ ω, InRealizationSpace p.Lam ω → ∀ (y : PDE.Vec d) (L R : ℝ), 0 < L →
      p.S.r n ≤ R → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → PDE.Vec d),
      (∀ i, cube (z i) R ⊆ cube y L) →
      Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)) →
      volume (cube y L \ ⋃ i, cube (z i) R) = 0 →
      ∃ (c : PDE.Vec d → PDE.Mat d) (A B' : Mat2 d),
        (∀ i, EqOn (tileCoeff p run n (z i) R ω) c (cube (z i) R)) ∧
        IsCGData (cube y L) (tileCoeff p run n y L ω) ∧ IsCGData (cube y L) c ∧
        IsCoarseGrainedMatrix (cube y L) (tileCoeff p run n y L ω) A ∧
        IsCoarseGrainedMatrix (cube y L) c B' ∧
        ∀ v : Vec2 d, |v ⬝ᵥ (A - B') *ᵥ v| ≤ δ * (v ⬝ᵥ bSigma (run.sigma n) *ᵥ v))
    {R : ℝ} (hrR : p.S.r n ≤ R) (q : ℕ)
    (hCG : ∀ ω : RealSpace d p.Lam, IsCGData (cube 0 (((2 * q + 1 : ℕ) : ℝ) * R))
      (gluedTileCoeff p run n (childCenter 0 R q) R ω.1))
    {A : Ω → Mat2 d}
    (hA : ∀ᵐ ω ∂P, IsCoarseGrainedMatrix (cube 0 (((2 * q + 1 : ℕ) : ℝ) * R))
      (gluedTileCoeff p run n (childCenter 0 R q) R (realize a bs ω)) (A ω))
    (i j : Fin d ⊕ Fin d) : Integrable (fun ω => A ω i j) P := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hR : 0 < R := hr.trans_le hrR
  have hℓ : 0 < ((2 * q + 1 : ℕ) : ℝ) * R := by positivity
  obtain ⟨hsub, hdisj, hfull⟩ := child_grid_tiles (0 : PDE.Vec d) hR q
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_glued_matrix_factor hRun hInd hLam hwidth hlocal hpend
    (childCenter 0 R q) hR hsub hCG
  have hξ : Measurable fun ω => restrictField (Set.univ : Set (PDE.Vec d)) (a ω)
      (fun m => bs m ω) := Foundations.measurable_restrictField hEnv Set.univ
  have hm : Measurable fun ω => Φ (restrictField (Set.univ : Set (PDE.Vec d)) (a ω)
      (fun m => bs m ω)) i j := (hΦ i j).comp hξ
  have hAeq : (fun ω => A ω i j) =ᵐ[P] fun ω => Φ (restrictField (Set.univ : Set (PDE.Vec d))
      (a ω) (fun m => bs m ω)) i j := by
    filter_upwards [hReal, hA] with ω hω hMat
    have h1 := hΦe ⟨_, hω⟩
    change Φ (restrictField Set.univ (a ω) (fun m => bs m ω)) = _ at h1
    rw [h1]
    exact congrArg (fun M => M i j) (((Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat).unique
      ((Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec _).1))
  refine Integrable.of_bound (hm.aestronglyMeasurable.congr hAeq.symm)
    ((B + δ) * (run.sigma n + (run.sigma n)⁻¹)) ?_
  filter_upwards [hReal, hA] with ω hω hMat
  rw [Real.norm_eq_abs]
  exact gluedCG_entry_bound hσ hB0 δ hδ hB hω (hglue _ hω) hℓ hrR (childCenter 0 R q) hsub hdisj
    (by simpa using hfull) hMat i j

/-- The mean of the coarse-grained matrix of the glued coefficient is invariant under the
conjugation by signed permutations (A4 and the covariance of the stage tiles). -/
theorem glued_expected_conj [IsProbabilityMeasure P]
    (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hwidth : ∀ H, IsAdmissibleHierarchy p.S n H → ∀ β ∈ H,
      p.K.rSep * β.radius ≤ p.S.r n ∧ β.radius ≤ p.S.r n)
    (hlocal : ∀ H, IsAdmissibleHierarchy p.S n H → ∀ (Pend : Set (PendingEntry d))
      (V : Set (PDE.Vec d)), ∀ u ∈ V, (u ∈ pendingMaterial (holeSet H) Pend ↔
        u ∈ pendingMaterial (holeSet (labelsMeeting (thicken (3 * p.S.r n) V) H))
          (pendingMeeting (thicken (3 * p.S.r n) V) Pend)))
    (hpend : ∀ {Ω : Type} [MeasurableSpace Ω]
      (H : Ω → Set (Label d)) (Q : Ω → Set (PendingEntry d)),
      (∀ ω, IsAdmissibleHierarchy p.S n (H ω)) → (∀ ω, (H ω).Finite) →
      (∀ E : Set (Label d), MeasurableSet E → Measurable fun ω => (H ω ∩ E).encard) →
      (∀ E : Set (PendingEntry d), MeasurableSet E → Measurable fun ω => (Q ω ∩ E).encard) →
      MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ pendingMaterial (holeSet (H q.1)) (Q q.1)})
    (hEnv : IsRandomEnvironment a bs) (hSym : SignedPermutationSymmetry P a bs)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {R : ℝ} (hrR : p.S.r n ≤ R) (q : ℕ)
    (hCG : ∀ ω : RealSpace d p.Lam, IsCGData (cube 0 (((2 * q + 1 : ℕ) : ℝ) * R))
      (gluedTileCoeff p run n (childCenter 0 R q) R ω.1))
    {A : Ω → Mat2 d}
    (hA : ∀ᵐ ω ∂P, IsCoarseGrainedMatrix (cube 0 (((2 * q + 1 : ℕ) : ℝ) * R))
      (gluedTileCoeff p run n (childCenter 0 R q) R (realize a bs ω)) (A ω))
    (hInt : ∀ i j, Integrable (fun ω => A ω i j) P)
    {O : PDE.Mat d} (hO : Homogenization.IsSignedPermutationMatrix O) :
    diagBlock Oᵀ * expectedMatrix A P * diagBlock O = expectedMatrix A P := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hR : 0 < R := hr.trans_le hrR
  obtain ⟨hsub, -, -⟩ := child_grid_tiles (0 : PDE.Vec d) hR q
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_glued_matrix_factor hRun hInd hLam hwidth hlocal hpend
    (childCenter 0 R q) hR hsub hCG
  exact expectedMatrix_conj_of_factor hEnv hSym hReal (g := gluedTileCoeff p run n (childCenter 0 R q) R)
    hCG hΦ hΦe hO (fun ω hω => gluedTileCoeff_perm hInd hω hO hR q)
    (existsrun_mulVec_image_centredCube hO _) hA hInt

end IsotropicDrift.Construction

end
