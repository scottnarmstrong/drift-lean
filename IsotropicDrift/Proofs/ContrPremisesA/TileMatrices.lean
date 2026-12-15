/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrPremisesA.ChildData
public import IsotropicDrift.Proofs.ContrPremisesA.GluedBounds
public import IsotropicDrift.Proofs.ContrPremisesA.GluedMeans
public import IsotropicDrift.Foundations.CoarseGrainedMeas.Restriction
public import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.ContrPremisesA.EnvLaw
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import IsotropicDrift.Proofs.RunExists.MatrixData
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry

/-!
# The coarse-grained matrices of the stage tiles as random matrices

`p.contraction.step`, Step 3 (Section 10): the coarse-grained matrix of a
cube is a fixed measurable functional of the centred datum of the coefficient. Hence the
coarse-grained matrices of the stage tiles are integrable, have the same mean at every integer
centre, and the mean at the origin is invariant under the conjugation by signed permutations.
-/

public section

open MeasureTheory ProbabilityTheory Set Matrix

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

theorem tileMat_bounded {R : ℝ} :
    Bornology.IsBounded (cube (0 : PDE.Vec d) R) :=
  (PoincareForms.isOpenBoundedConvexDomain_cube (0 : PDE.Vec d) R).isBoundedDomain.isBounded

/-- The coarse-graining functional of the centred datum of a cube of side `R`. -/
@[expose] noncomputable def tileFunctional (R : ℝ) :
    (BoundedBorel (cube (0 : PDE.Vec d) R) → PDE.Mat d × (ℕ → PDE.Vec d)) → Mat2 d :=
  coarseGrainedFromLocalRestriction (PoincareForms.isOpen_cube (0 : PDE.Vec d) R) tileMat_bounded

theorem measurable_tileFunctional (R : ℝ) :
    Measurable (tileFunctional (d := d) R) :=
  measurable_coarseGrainedFromLocalRestriction _ _

/-- A coarse-grained matrix of a coefficient on a cube is the functional of its centred datum. -/
theorem coarseGrained_eq_tileFunctional {R : ℝ} (hR : 0 < R) {y : PDE.Vec d}
    {C : PDE.Vec d → PDE.Mat d} (h : IsCGData (cube y R) C) {A : Mat2 d}
    (hA : IsCoarseGrainedMatrix (cube y R) C A) :
    A = tileFunctional R (centeredCoefficientDatum y R C) := by
  have hb := isCGData_centered_child y hR h
  obtain ⟨_, _, μ, M, he⟩ := isCGData_iff_exists_ellipticOn.mp hb
  have h1 : A = coarseGrainedMatrix (cube y R) C h :=
    ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hA).unique
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec h).1)
  rw [h1, coarseGrainedMatrix_eq_centered_child y hR h]
  exact ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec hb).1).unique
    (isCoarseGrained_coarseGrainedFromLocalRestriction _ _ he _)

section Tile

variable {Ω : Type*} [MeasurableSpace Ω] {p : ConstructionParams d} {kit : Kit d}
  {P : Measure Ω} {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
  {run : Run d} {n : ℕ}

/-- A coarse-grained matrix of the stage tile is the functional of its datum. -/
theorem tileCG_eq_functional
    (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) {R : ℝ} (hR : 0 < R)
    (y : PDE.Vec d) {A : Mat2 d}
    (hA : IsCoarseGrainedMatrix (cube y R) (tileCoeff p run n y R ω) A) :
    A = tileFunctional R (tileDatum p run n y R ω) :=
  coarseGrained_eq_tileFunctional hR (isCGData_cubeCoeff_of_induction hRun hInd hLam hω y R) hA

/-- The coarse-grained matrices of a stage tile are integrable. -/
theorem tileCG_integrable [IsFiniteMeasure P]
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
    (hσ : 0 < run.sigma n) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ω, InRealizationSpace p.Lam ω → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R) (tileCoeff p run n x R ω) A →
        LoewnerLE A (B • bSigma (run.sigma n)))
    {R : ℝ} (hR : 0 < R) (y : PDE.Vec d) {A : Ω → Mat2 d}
    (hA : ∀ᵐ ω ∂P, IsCoarseGrainedMatrix (cube y R) (tileCoeff p run n y R (realize a bs ω))
      (A ω)) (i j : Fin d ⊕ Fin d) :
    Integrable (fun ω => A ω i j) P := by
  obtain ⟨-, Ψ, -, hΨ, -, hΨe⟩ := exists_tile_datum_factors hRun hInd hLam hwidth hlocal hpend y hR
  have hξ : Measurable fun ω => restrictField (Set.univ : Set (PDE.Vec d)) (a ω)
      (fun m => bs m ω) := Foundations.measurable_restrictField hEnv Set.univ
  have hm : Measurable fun ω => tileFunctional R (Ψ (restrictField (Set.univ : Set (PDE.Vec d))
      (a ω) (fun m => bs m ω))) i j :=
    (((measurable_tileFunctional R).comp hΨ).comp hξ).eval_matrix
  have hAeq : (fun ω => A ω i j) =ᵐ[P] fun ω => tileFunctional R (Ψ (restrictField
      (Set.univ : Set (PDE.Vec d)) (a ω) (fun m => bs m ω))) i j := by
    filter_upwards [hReal, hA] with ω hω hMat
    have h1 := tileCG_eq_functional hRun hInd hLam hω hR y hMat
    have h2 := hΨe ⟨_, hω⟩
    change Ψ (restrictField Set.univ (a ω) (fun m => bs m ω)) =
      centeredCoefficientDatum y R (tileCoeff p run n y R (realize a bs ω)) at h2
    rw [h2]
    exact congrArg (fun M => M i j) h1
  refine Integrable.of_bound (hm.aestronglyMeasurable.congr hAeq.symm)
    (B * (run.sigma n + (run.sigma n)⁻¹)) ?_
  filter_upwards [hReal, hA] with ω hω hMat
  rw [Real.norm_eq_abs]
  exact tileCG_entry_bound hRun hInd hLam hσ hB0 hB hω y hR hMat i j

/-- The mean of the coarse-grained matrix of the stage tile does not depend on the integer centre
(stationarity and (H1)). -/
theorem tileCG_expected_shift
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
    (hEnv : IsRandomEnvironment a bs) (hSt : Stationarity P a bs)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {R : ℝ} (hR : 0 < R) (w : Fin d → ℤ) {A A₀ : Ω → Mat2 d}
    (hA : ∀ᵐ ω ∂P, IsCoarseGrainedMatrix (cube (latticePoint w) R)
      (tileCoeff p run n (latticePoint w) R (realize a bs ω)) (A ω))
    (hA₀ : ∀ᵐ ω ∂P, IsCoarseGrainedMatrix (cube 0 R)
      (tileCoeff p run n 0 R (realize a bs ω)) (A₀ ω)) :
    expectedMatrix A P = expectedMatrix A₀ P := by
  have h := (identDistrib_tileDatum hRun hInd hLam hwidth hlocal hpend hEnv hSt hReal hR w).comp
    (measurable_tileFunctional R)
  ext i j
  have h' := (h.comp (measurable_id.eval_matrix (i := i) (j := j))).integral_eq
  refine Eq.trans (integral_congr_ae ?_) (h'.trans (integral_congr_ae ?_))
  · filter_upwards [hReal, hA] with ω hω hMat
    exact congrArg (fun M => M i j) (tileCG_eq_functional hRun hInd hLam hω hR _ hMat)
  · filter_upwards [hReal, hA₀] with ω hω hMat
    exact (congrArg (fun M => M i j) (tileCG_eq_functional hRun hInd hLam hω hR _ hMat)).symm

/-- The mean of the coarse-grained matrix of the centred stage tile is invariant under the
conjugation by signed permutations (A4). -/
theorem tileCG_expected_conj [IsProbabilityMeasure P]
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
    {R : ℝ} (hR : 0 < R) {A₀ : Ω → Mat2 d}
    (hA₀ : ∀ᵐ ω ∂P, IsCoarseGrainedMatrix (cube 0 R)
      (tileCoeff p run n 0 R (realize a bs ω)) (A₀ ω))
    (hInt : ∀ i j, Integrable (fun ω => A₀ ω i j) P)
    {O : PDE.Mat d} (hO : Homogenization.IsSignedPermutationMatrix O) :
    diagBlock Oᵀ * expectedMatrix A₀ P * diagBlock O = expectedMatrix A₀ P := by
  obtain ⟨-, Ψ, -, hΨ, -, hΨe⟩ := exists_tile_datum_factors hRun hInd hLam hwidth hlocal hpend
    (0 : PDE.Vec d) hR
  have hCG (ω : RealSpace d p.Lam) : IsCGData (cube (0 : PDE.Vec d) R)
      ((fun ω' => tileCoeff p run n 0 R ω') ω.1) :=
    isCGData_cubeCoeff_of_induction hRun hInd hLam ω.property 0 R
  refine expectedMatrix_conj_of_factor hEnv hSym hReal hCG
    (Φ := fun s => tileFunctional R (Ψ s))
    (fun i j => ((measurable_tileFunctional R).comp hΨ).eval_matrix) (fun ω => ?_) hO
    (fun ω hω => ?_) (existsrun_mulVec_image_centredCube hO R) hA₀ hInt
  · have h2 := hΨe ω
    change tileFunctional R (Ψ (restrictField Set.univ ω.1.a ω.1.b)) = _
    rw [h2]
    exact (coarseGrained_eq_tileFunctional hR (hCG ω) (coarseGrainedMatrix_spec _).1).symm
  · have := tileCoeff_perm hInd hω hO (0 : PDE.Vec d) R
    rwa [Matrix.mulVec_zero] at this

end Tile

end IsotropicDrift.Construction

end
