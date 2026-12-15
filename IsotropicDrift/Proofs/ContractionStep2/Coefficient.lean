/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Holes.ComponentTopology
import PDEFoundation.Ambient.CoefficientField
import PDEFoundation.Ambient.EllipticNormalization
import Mathlib.Analysis.Matrix.Normed

/-! # Qualitative ellipticity of the stage cube coefficient (Section 10) -/

public section

open PDE Matrix Set MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem isOpen_hole_carrier {H : Set (Label d)} {D : Hole d}
    (hD : D ∈ holeSet H) : IsOpen D.carrier := by
  obtain ⟨x, _, hx⟩ := hD.1
  rw [← hx]
  apply IsOpen.connectedComponentIn
  exact isOpen_biUnion fun B _ => eBall_isOpen B.center B.radius

private theorem isOpen_pendingMaterial (p : ConstructionParams d) (st : State d) :
    IsOpen (pendingMaterial (holes p st.labels) st.pending) := by
  unfold pendingMaterial region
  exact isOpen_biUnion fun e _ => (eBall_isOpen e.baseCenter e.baseRadius).union
    (isOpen_biUnion fun _ hD => isOpen_iUnion fun _ => isOpen_hole_carrier hD)

private theorem norm_matVecMul_le_matrix_bound (A : Mat d) (v : Vec d) :
    vecEuclideanNorm (matVecMul A v) ≤
      (Real.sqrt d * ((d : ℝ) * ‖A‖)) * vecEuclideanNorm v := by
  change vecEuclideanNorm (A *ᵥ v) ≤ _
  have hn : ‖A *ᵥ v‖ ≤ (d : ℝ) * (‖A‖ * ‖v‖) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    change ‖∑ j, A i j * v j‖ ≤ _
    calc
      _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin d, (‖A‖ * ‖v‖) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i))
          (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ Real.sqrt d * ‖A *ᵥ v‖ := vecEuclideanNorm_le_sqrt_natCast_mul_norm _
    _ ≤ Real.sqrt d * ((d : ℝ) * (‖A‖ * ‖v‖)) :=
      mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
    _ = (Real.sqrt d * ((d : ℝ) * ‖A‖)) * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_vecEuclideanNorm v) (by positivity)

private theorem isCGData_gaugedCoeff {Q : Set (Vec d)} (hQ : IsOpen Q)
    (hQb : Bornology.IsBounded Q) {Lam : ℝ} (hLam : 1 ≤ Lam) {ω : Realization d}
    (hω : InRealizationSpace Lam ω) {f : FieldPair d}
    (hρ : Continuous f.rho) (hh : Continuous f.h)
    (hpos : ∀ x, 0 < f.rho x) (hskew : ∀ x, (f.h x)ᵀ = -f.h x) :
    IsCGData Q (gaugedCoeff ω.a f.rho f.h) := by
  have hμ : volume.restrict Q ≤ (volume : Measure (Vec d)) := Measure.restrict_le_self
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hcm : AEStronglyMeasurable (gaugedCoeff ω.a f.rho f.h) (volume.restrict Q) :=
    (hρ.aestronglyMeasurable.smul (hω.1.mono_measure hμ)).sub hh.measurable.aestronglyMeasurable
  refine ⟨hQ, hQb, hcm, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hQb.isCompact_closure.exists_bound_of_continuousOn hρ.continuousOn
    obtain ⟨N, hN⟩ := hQb.isCompact_closure.exists_bound_of_continuousOn hh.continuousOn
    refine ⟨M * Lam + Real.sqrt d * ((d : ℝ) * N), ?_⟩
    filter_upwards [ae_restrict_mem hQ.measurableSet, ae_mono hμ hω.2.1] with x hx hxe
    intro v
    have heal : IsEllipticMatrix 1 Lam (ω.a x) := ⟨one_pos, hLam,
      fun ξ => by simpa only [one_mul] using (hxe ξ).1, fun ξ => (hxe ξ).2⟩
    have hau := vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix heal v
    have hMv := hM x (subset_closure hx)
    have hNv := hN x (subset_closure hx)
    change vecEuclideanNorm ((f.rho x • ω.a x - f.h x) *ᵥ v) ≤ _
    rw [sub_mulVec, smul_mulVec, sub_eq_add_neg]
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    rw [vecEuclideanNorm_neg, vecEuclideanNorm_smul, ← Real.norm_eq_abs, add_mul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left hau (norm_nonneg _)).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hMv (zero_le_one.trans hLam)) (vecEuclideanNorm_nonneg _)))
      ((norm_matVecMul_le_matrix_bound _ _).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNv (Nat.cast_nonneg d))
          (Real.sqrt_nonneg _))
          (vecEuclideanNorm_nonneg _))
  · by_cases hne : (closure Q).Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hQb.isCompact_closure.exists_isMinOn hne hρ.continuousOn
      refine ⟨f.rho x₀, hpos x₀, ?_⟩
      filter_upwards [ae_restrict_mem hQ.measurableSet, ae_mono hμ hω.2.1] with x hx hxe
      intro v
      have hhzero : vecDot v (matVecMul (f.h x) v) = 0 := by
        have h := vecDot_symmPart_matVecMul (f.h x) v
        rw [symmPart_eq_smul_add_transpose] at h
        change vecDot v (matVecMul ((1 / 2 : ℝ) • (f.h x + (f.h x)ᵀ)) v) = _ at h
        rw [hskew x, add_neg_cancel, smul_zero] at h
        simpa [matVecMul, vecDot] using h.symm
      rw [vecDot_symmPart_matVecMul]
      change f.rho x₀ * vecNormSq v ≤ vecDot v ((f.rho x • ω.a x - f.h x) *ᵥ v)
      change f.rho x₀ * vecNormSq v ≤ v ⬝ᵥ ((f.rho x • ω.a x - f.h x) *ᵥ v)
      rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      change f.rho x₀ * vecNormSq v ≤
        f.rho x * vecDot v (matVecMul (ω.a x) v) - vecDot v (matVecMul (f.h x) v)
      rw [hhzero, sub_zero]
      exact (mul_le_mul_of_nonneg_right (hx₀ (subset_closure hx)) (vecNormSq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hxe v).1 (hpos x).le)
    · refine ⟨1, one_pos, ?_⟩
      filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
      exact (hne ⟨x, subset_closure hx⟩).elim

open scoped Classical in
private theorem isCGData_scalar_patch {Q F : Set (Vec d)} {a : Vec d → Mat d} {σ : ℝ}
    (ha : IsCGData Q a) (hF : MeasurableSet F) (hσ : 0 < σ) :
    IsCGData Q (F.piecewise (fun _ => σ • (1 : Mat d)) a) := by
  classical
  obtain ⟨hQ, hQb, hm, ⟨M, hM⟩, μ, hμ, hell⟩ := ha
  refine ⟨hQ, hQb, aestronglyMeasurable_const.piecewise hF (hm.mono_measure Measure.restrict_le_self), ⟨max σ M, ?_⟩,
    min σ μ, lt_min hσ hμ, ?_⟩
  · filter_upwards [hM] with x hx
    intro v
    by_cases h : x ∈ F
    · rw [piecewise_eq_of_mem _ _ _ h]
      change vecEuclideanNorm ((σ • (1 : Mat d)) *ᵥ v) ≤ _
      rw [smul_mulVec, one_mulVec, vecEuclideanNorm_smul, abs_of_pos hσ]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _)
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact (hx v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (vecEuclideanNorm_nonneg _))
  · filter_upwards [hell] with x hx
    intro v
    by_cases h : x ∈ F
    · rw [piecewise_eq_of_mem _ _ _ h, Foundations.symmPart_smul_one]
      change min σ μ * vecNormSq v ≤ vecDot v ((σ • (1 : Mat d)) *ᵥ v)
      rw [smul_mulVec, one_mulVec]
      change min σ μ * vecNormSq v ≤ v ⬝ᵥ (σ • v)
      rw [dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (vecNormSq_nonneg _)
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (vecNormSq_nonneg _)).trans (hx v)

/-- Positive continuous density and continuous skew gauge preserve qualitative
ellipticity on a bounded cube, including both scalar replacements. -/
theorem isCGData_cubeCoeff (p : ConstructionParams d) {ω : Realization d} {st : State d}
    {σ : ℝ} (x : Vec d) (R : ℝ) (hLam : 1 ≤ p.Lam)
    (hω : InRealizationSpace p.Lam ω) (hσ : 0 < σ)
    (hρ : Continuous st.fields.rho) (hh : Continuous st.fields.h)
    (hpos : ∀ x, 0 < st.fields.rho x) (hskew : ∀ x, (st.fields.h x)ᵀ = -st.fields.h x) :
    IsCGData (cube x R) (cubeCoeff p.K (holes p st.labels) st ω σ (cube x R)) := by
  classical
  let Q := cube x R
  have hQ := Foundations.PoincareForms.isOpenBoundedConvexDomain_cube x R
  have hbase := isCGData_gaugedCoeff hQ.isOpen hQ.isBoundedDomain.isBounded hLam hω
    hρ hh hpos hskew
  have hpend := isCGData_scalar_patch hbase (isOpen_pendingMaterial p st).measurableSet hσ
  have hface : IsOpen (⋃ β ∈ st.labels,
      ⋃ (_ : (eBall β.center (p.K.rSep * β.radius) ∩ frontier Q).Nonempty),
        Q ∩ eBall β.center (4 * (cRad d * β.radius))) :=
    isOpen_biUnion fun β _ => isOpen_iUnion fun _ =>
      hQ.isOpen.inter (eBall_isOpen _ _)
  exact isCGData_scalar_patch hpend hface.measurableSet hσ

/-- The induction hypothesis supplies positive reference scalar and qualitative
ellipticity for every cube of the stage coefficient. -/
theorem isCGData_cubeCoeff_of_induction {Ω : Type*} [MeasurableSpace Ω]
    {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω}
    {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
    (hLam : 1 ≤ p.Lam) {ω : Realization d} (hω : InRealizationSpace p.Lam ω)
    (x : Vec d) (R : ℝ) :
    IsCGData (cube x R)
      (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n) (cube x R)) := by
  obtain ⟨hρ, hh, _⟩ := hRun.state_representative n le_rfl ω
  obtain ⟨_, _, hpos, hskew, _⟩ := hInd.h3 ω hω
  have hσ : 0 < run.sigma n := by
    have h := (abs_le.mp hInd.h3_sigma).1
    have hc := p.K.cEff_le
    linarith only [h, hc]
  exact isCGData_cubeCoeff p x R hLam hω hσ hρ hh hpos hskew

end IsotropicDrift.Construction
