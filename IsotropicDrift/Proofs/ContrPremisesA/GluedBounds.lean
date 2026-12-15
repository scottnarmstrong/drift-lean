/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrPremisesA.GluedRep
public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.MeanMatrix
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.RunExists.MatrixData
import IsotropicDrift.Foundations.CoarseGrained.Inversion
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Bounds on the coarse-grained matrices of the stage tiles and of the glued coefficient

`p.contraction.step`, Steps 2 and 3 (Section 10): the coarse-grained
matrices of the stage tiles are at most `B · B_σ` and are positive semidefinite, hence have
bounded entries; the same holds for the glued coefficient, by the gluing comparison.
-/

public section

open MeasureTheory Set Matrix

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- Coarse-grained matrices only see the coefficient up to null sets. -/
theorem isCoarseGrainedMatrix_congr_ae' {U : Set (PDE.Vec d)} (hU : MeasurableSet U)
    {c c' : PDE.Vec d → PDE.Mat d} (h : ∀ᵐ x ∂volume, x ∈ U → c x = c' x) {A : Mat2 d}
    (hA : IsCoarseGrainedMatrix U c A) : IsCoarseGrainedMatrix U c' A := by
  refine ⟨hA.1, fun p q => ?_⟩
  have hE (X Y : PDE.Vec d → PDE.Vec d) : cgEnergy U c X Y = cgEnergy U c' X Y := by
    unfold cgEnergy
    apply setAverage_congr_fun hU
    exact h.mono fun x hx hxU => by rw [hx hxU]
  simpa only [← hE] using hA.2 p q

/-- Entries of a positive semidefinite symmetric matrix below `C B_σ` are at most
`C (σ + σ⁻¹)`. -/
theorem entry_bound_of_loewner {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) {A : Mat2 d}
    (hsym : A.IsSymm) (hpsd : ∀ v, 0 ≤ v ⬝ᵥ A *ᵥ v)
    (hle : LoewnerLE A (C • bSigma σ)) (i j : Fin d ⊕ Fin d) :
    |A i j| ≤ C * (σ + σ⁻¹) := by
  refine existsrun_abs_apply_le hsym hpsd (fun k => ?_) i j
  have hk := hle (Pi.single k 1)
  simp only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply,
    Matrix.smul_apply, smul_eq_mul] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left (existsrun_bSigma_diag_le hσ k) hC)

/-- The entries of a coarse-grained matrix of a stage tile are bounded. -/
theorem tileCG_entry_bound {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
    (hLam : 1 ≤ p.Lam) (hσ : 0 < run.sigma n) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ω, InRealizationSpace p.Lam ω → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R) (tileCoeff p run n x R ω) A →
        LoewnerLE A (B • bSigma (run.sigma n)))
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (x : PDE.Vec d) {R : ℝ} (hR : 0 < R)
    {A : Mat2 d} (hA : IsCoarseGrainedMatrix (cube x R) (tileCoeff p run n x R ω) A)
    (i j : Fin d ⊕ Fin d) : |A i j| ≤ B * (run.sigma n + (run.sigma n)⁻¹) := by
  have hData : IsCGData (cube x R) (tileCoeff p run n x R ω) :=
    isCGData_cubeCoeff_of_induction hRun hInd hLam hω x R
  obtain ⟨-, -, μ, M, hE⟩ := isCGData_iff_exists_ellipticOn.mp hData
  have hcg := (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hA
  exact entry_bound_of_loewner hσ hB0 hcg.1 (coarseGrained_quadratic_nonneg hE hcg)
    (hB ω hω x R hR A hA) i j

/-- The entries of the coarse-grained matrix of the glued coefficient are bounded, by the gluing
comparison and the bound on the stage tiles. -/
theorem gluedCG_entry_bound {p : ConstructionParams d} {run : Run d} {n : ℕ}
    (hσ : 0 < run.sigma n) {B : ℝ} (hB0 : 0 ≤ B) (δ : ℝ) (hδ : 0 ≤ δ)
    (hB : ∀ ω, InRealizationSpace p.Lam ω → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R) (tileCoeff p run n x R ω) A →
        LoewnerLE A (B • bSigma (run.sigma n)))
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω)
    (hglue : ∀ (y : PDE.Vec d) (L R : ℝ), 0 < L →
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
    {y : PDE.Vec d} {L R : ℝ} (hL : 0 < L) (hrR : p.S.r n ≤ R)
    {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → PDE.Vec d)
    (hsub : ∀ i, cube (z i) R ⊆ cube y L)
    (hdisj : Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)))
    (hfull : volume (cube y L \ ⋃ i, cube (z i) R) = 0)
    {A : Mat2 d} (hA : IsCoarseGrainedMatrix (cube y L) (gluedTileCoeff p run n z R ω) A)
    (i j : Fin d ⊕ Fin d) : |A i j| ≤ (B + δ) * (run.sigma n + (run.sigma n)⁻¹) := by
  obtain ⟨c, A₁, B', hmatch, -, hcc, hA₁, hB', hcmp⟩ := hglue y L R hL hrR z hsub hdisj hfull
  have hae : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ cube y L →
      c x = gluedTileCoeff p run n z R ω x := by
    have hmem : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ cube y L →
        x ∈ ⋃ j, cube (z j) R := by
      refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) hfull)
      simp only [mem_ofPred_eq, Classical.not_imp] at hx
      exact hx
    filter_upwards [hmem] with x hx hxW
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hx hxW)
    unfold gluedTileCoeff
    rw [Finset.sum_eq_single j, Set.indicator_of_mem hj, ← hmatch j hj]
    · intro k _ hk
      exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hdisj hk) h hj) _
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hopen := (Foundations.PoincareForms.isOpen_cube y L).measurableSet
  have hB'' := isCoarseGrainedMatrix_congr_ae' hopen hae hB'
  have e1 : B' = A := ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hB'').unique
    ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hA)
  subst e1
  obtain ⟨-, -, μ, M, hE⟩ := isCGData_iff_exists_ellipticOn.mp hcc
  have hcg := (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hB'
  have hle : LoewnerLE B' ((B + δ) • bSigma (run.sigma n)) := by
    intro v
    have h1 := hB ω hω y L hL A₁ hA₁ v
    have h2 := neg_le_of_abs_le (hcmp v)
    rw [sub_mulVec, dotProduct_sub] at h2
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, add_mul]
    linarith only [h1, h2]
  exact entry_bound_of_loewner hσ (by linarith only [hB0, hδ]) hcg.1
    (coarseGrained_quadratic_nonneg hE hcg) hle i j

end IsotropicDrift.Construction

end
