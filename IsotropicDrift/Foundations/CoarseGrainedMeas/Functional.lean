/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.FieldSigma
public import IsotropicDrift.Foundations.CoarseGrainedMore.Measurability
import IsotropicDrift.Foundations.CoarseGrainedMeas.Reconstruction
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Coarse-grained matrices as functions of local coefficient integrals

Reconstruct the coefficient from local integrals and evaluate the variational formula
on a fixed countable dense set of trial fields. Polarization gives the matrix entries.
-/

public section

open MeasureTheory Matrix Set TopologicalSpace
open scoped ENNReal

namespace IsotropicDrift.Foundations

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

variable {d : ℕ} {U : Set (PDE.Vec d)}

private noncomputable def recovered (hU : IsOpen U) (s : BoundedBorel U → PDE.Mat d)
    (x : PDE.Vec d) : PDE.Mat d :=
  Matrix.of fun i j => recoverScalar hU.measurableSet (fun E => s E i j) x

private theorem measurable_recovered (hU : IsOpen U) :
    Measurable fun z : (BoundedBorel U → PDE.Mat d) × PDE.Vec d =>
      recovered hU z.1 z.2 := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  exact (measurable_recoverScalar hU.measurableSet).comp
    ((Measurable.of_eval fun E : BoundedBorel U =>
      ((measurable_pi_apply E).comp measurable_fst).eval_matrix (i := i) (j := j)).prodMk
        measurable_snd)

private theorem integrableOn_coefficient [IsFiniteMeasure (volume.restrict U)]
    {a : PDE.Vec d → PDE.Mat d} {μ M : ℝ} (h : EllipticOn U a μ M) (i j : Fin d) :
    IntegrableOn (fun x => a x i j) U := by
  refine Integrable.of_bound ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable
    h.aestronglyMeasurable) M ?_
  filter_upwards [h.bound] with x hx
  rw [Real.norm_eq_abs]
  exact abs_apply_le_of_norm_matVecMul_le hx i j

private noncomputable def coefficientIntegrals (a : PDE.Vec d → PDE.Mat d)
    (E : BoundedBorel U) : PDE.Mat d :=
  Matrix.of fun i j => ∫ x in E.1, a x i j

private theorem recovered_ae [IsFiniteMeasure (volume.restrict U)] (hU : IsOpen U)
    {a : PDE.Vec d → PDE.Mat d} {μ M : ℝ} (h : EllipticOn U a μ M) :
    recovered hU (coefficientIntegrals a)
      =ᵐ[volume.restrict U] a := by
  have he := ae_all_iff.2 (fun i : Fin d => ae_all_iff.2 (fun j : Fin d =>
    recoverScalar_integrals_ae hU (integrableOn_coefficient h i j)))
  filter_upwards [he] with x hx
  exact Matrix.ext hx

variable [IsFiniteMeasure (volume.restrict U)]

private noncomputable def sampledEnergy (hU : IsOpen U) (P : Fin d ⊕ Fin d → ℝ)
    (t : correctionSpace hU) (s : BoundedBorel U → PDE.Mat d) : ℝ :=
  let X := constDoubled P + (t : DoubledL2 U)
  (volume.real U)⁻¹ * ∫ x in U,
    (fun α => (X α : PDE.Vec d → ℝ) x) ⬝ᵥ
      (blockMatrix (recovered hU s x) *ᵥ fun α => (X α : PDE.Vec d → ℝ) x)

private theorem measurable_sampledEnergy (hU : IsOpen U) (P : Fin d ⊕ Fin d → ℝ)
    (t : correctionSpace hU) : Measurable (sampledEnergy hU P t) := by
  let X := constDoubled P + (t : DoubledL2 U)
  have hB := measurable_blockMatrix.comp (measurable_recovered hU)
  have hW : ∀ α, Measurable fun z : (BoundedBorel U → PDE.Mat d) × PDE.Vec d =>
      (X α : PDE.Vec d → ℝ) z.2 :=
    fun α => (Lp.stronglyMeasurable (X α)).measurable.comp measurable_snd
  have hm : Measurable fun z : (BoundedBorel U → PDE.Mat d) × PDE.Vec d =>
      (fun α => (X α : PDE.Vec d → ℝ) z.2) ⬝ᵥ
        (blockMatrix (recovered hU z.1 z.2) *ᵥ fun α => (X α : PDE.Vec d → ℝ) z.2) := by
    simp only [dotProduct, mulVec]
    exact Finset.measurable_sum _ fun α _ => (hW α).mul
      (Finset.measurable_sum _ fun β _ => (hB.eval_matrix (i := α) (j := β)).mul (hW β))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)).measurable.const_mul _

private theorem sampledEnergy_eq_form (hU : IsOpen U) {a : PDE.Vec d → PDE.Mat d}
    {μ M : ℝ} (h : EllipticOn U a μ M) (P : Fin d ⊕ Fin d → ℝ) (t : correctionSpace hU) :
    sampledEnergy hU P t (coefficientIntegrals a) =
      (volume.real U)⁻¹ * h.form (constDoubled P + (t : DoubledL2 U)) (constDoubled P + (t : DoubledL2 U)) := by
  let X := constDoubled P + (t : DoubledL2 U)
  have hform := h.form_apply (X := X) (Y := X)
    (Z := fun x α => (X α : PDE.Vec d → ℝ) x)
    (W := fun x α => (X α : PDE.Vec d → ℝ) x)
    (fun _ => Filter.EventuallyEq.rfl) (fun _ => Filter.EventuallyEq.rfl)
  unfold sampledEnergy
  change _ = (volume.real U)⁻¹ * h.form X X
  rw [hform]
  dsimp only
  congr 1
  apply integral_congr_ae
  filter_upwards [recovered_ae hU h] with x hx
  rw [hx]

private theorem continuous_sampledEnergy (hU : IsOpen U) {a : PDE.Vec d → PDE.Mat d}
    {μ M : ℝ} (h : EllipticOn U a μ M) (P : Fin d ⊕ Fin d → ℝ) :
    Continuous fun t : correctionSpace hU =>
      sampledEnergy hU P t (coefficientIntegrals a) := by
  simp_rw [sampledEnergy_eq_form hU h P]
  have hk : Continuous fun t : correctionSpace hU => constDoubled (U := U) P + (t : DoubledL2 U) :=
    continuous_const.add continuous_subtype_val
  exact continuous_const.mul ((h.form.continuous.comp hk).clm_apply hk)

private theorem sampledEnergy_range (hU : IsOpen U) {a : PDE.Vec d → PDE.Mat d}
    {μ M : ℝ} (h : EllipticOn U a μ M) (p q : PDE.Vec d) :
    Set.range (fun t : correctionSpace hU => (1 / 2 : ℝ) *
      sampledEnergy hU (Sum.elim p q) t (coefficientIntegrals a)) =
      cgEnergies U a p q := by
  ext e
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨hpot, hsol⟩ := mem_correctionSpace.1 t.property
    obtain ⟨φ, hφ⟩ := hpot
    let g : PDE.Vec d → PDE.Vec d := fun x i => (t.val (Sum.inr i) : PDE.Vec d → ℝ) x
    refine ⟨φ, g, isSolenoidalZero_of_mem hsol, ?_⟩
    dsimp only
    rw [sampledEnergy_eq_form hU h]
    have hV := admissible_ae_eq' p q (t : DoubledL2 U) φ g hφ
      (fun _ => Filter.EventuallyEq.rfl)
    exact (setAverage_energy' h (constDoubled (Sum.elim p q) + (t : DoubledL2 U))
      (fun x => Sum.elim (p + φ.grad x) (q + g x)) hV).symm
  · rintro ⟨φ, g, hg, rfl⟩
    let v : DoubledL2 U := WithLp.toLp 2 (Sum.elim
      (fun i => (φ.toH1Function.gradMemL2 i).toLp _) (fun i => (hg.1 i).toLp _))
    have hv : v ∈ correctionSpace hU :=
      mem_correctionSpace.2 ⟨toLp_mem_potentialL2 hU φ, toLp_mem_solenoidalL2 hg⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    dsimp only
    rw [sampledEnergy_eq_form hU h]
    have hV := admissible_ae_eq' p q v φ g (fun i => (φ.toH1Function.gradMemL2 i).coeFn_toLp)
      (fun i => (hg.1 i).coeFn_toLp)
    exact (setAverage_energy' h (constDoubled (Sum.elim p q) + v)
      (fun x => Sum.elim (p + φ.grad x) (q + g x)) hV).symm

private noncomputable def sampledQuadratic (hU : IsOpen U) (P : Fin d ⊕ Fin d → ℝ)
    (s : BoundedBorel U → PDE.Mat d) : ℝ :=
  ⨅ n, sampledEnergy hU P (denseSeq (correctionSpace hU) n) s

private theorem measurable_sampledQuadratic (hU : IsOpen U) (P : Fin d ⊕ Fin d → ℝ) :
    Measurable (sampledQuadratic hU P) :=
  Measurable.iInf fun n => measurable_sampledEnergy hU P (denseSeq _ n)

private theorem sampledQuadratic_eq (hU : IsOpen U) {a : PDE.Vec d → PDE.Mat d}
    {μ M : ℝ} (h : EllipticOn U a μ M) {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hA : IsCoarseGrained U a A) (P : Fin d ⊕ Fin d → ℝ) :
    sampledQuadratic hU P (coefficientIntegrals a) =
      P ⬝ᵥ (A *ᵥ P) := by
  let F := fun t : correctionSpace hU =>
    sampledEnergy hU P t (coefficientIntegrals a)
  have hr := sampledEnergy_range hU h (P ∘ Sum.inl) (P ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at hr
  have hL := hA.2 (P ∘ Sum.inl) (P ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr, ← hr] at hL
  have hmin : IsLeast (Set.range F) (P ⬝ᵥ (A *ᵥ P)) := by
    obtain ⟨⟨t, ht⟩, hle⟩ := hL
    refine ⟨⟨t, by linarith only [ht]⟩, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hs := hle (show (1 / 2 : ℝ) * F s ∈
      Set.range (fun t => (1 / 2 : ℝ) * F t) from ⟨s, rfl⟩)
    linarith only [hs]
  let D := Set.range (denseSeq (correctionSpace hU))
  have hDense : Dense D := denseRange_denseSeq _
  have hcont : Continuous F := continuous_sampledEnergy hU h P
  change (⨅ n, F (denseSeq (correctionSpace hU) n)) = _
  rw [← hmin.csInf_eq]
  change (⨅ n, F (denseSeq (correctionSpace hU) n)) = ⨅ t, F t
  rw [← hDense.ciInf' hcont]
  change sInf (Set.range (fun n => F (denseSeq (correctionSpace hU) n))) =
    sInf (Set.range (fun t : D => F t))
  apply congrArg sInf
  ext e
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨⟨_, ⟨n, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨t, n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩

omit [IsFiniteMeasure (volume.restrict U)] in
/-- Coarse-graining from the coefficient integrals on the bounded Borel subsets of the domain. -/
noncomputable def coarseGrainedFromIntegrals (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (s : BoundedBorel U → PDE.Mat d) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  letI := isFiniteMeasure_restrict.2 (hUb.measure_lt_top (μ := volume)).ne
  Matrix.of fun i j =>
    let e : Fin d ⊕ Fin d → (Fin d ⊕ Fin d → ℝ) := fun k => Pi.single k 1
    (sampledQuadratic hU (e i + e j) s -
      sampledQuadratic hU (e i) s - sampledQuadratic hU (e j) s) / 2

omit [IsFiniteMeasure (volume.restrict U)] in
theorem measurable_coarseGrainedFromIntegrals (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    Measurable (coarseGrainedFromIntegrals hU hUb) := by
  have := isFiniteMeasure_restrict.2 (hUb.measure_lt_top (μ := volume)).ne
  refine Measurable.of_eval_matrix _ fun i j => ?_
  unfold coarseGrainedFromIntegrals
  simp only [of_apply]
  exact (((measurable_sampledQuadratic hU _).sub (measurable_sampledQuadratic hU _)).sub
    (measurable_sampledQuadratic hU _)).div_const _

omit [IsFiniteMeasure (volume.restrict U)] in
theorem isCoarseGrained_coarseGrainedFromIntegrals (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {a : PDE.Vec d → PDE.Mat d} {μ M : ℝ} (h : EllipticOn U a μ M) :
    IsCoarseGrained U a
      (coarseGrainedFromIntegrals hU hUb (fun E => Matrix.of fun i j => ∫ x in E.1, a x i j)) := by
  change IsCoarseGrained U a (coarseGrainedFromIntegrals hU hUb (coefficientIntegrals a))
  have := isFiniteMeasure_restrict.2 (hUb.measure_lt_top (μ := volume)).ne
  obtain ⟨A, hA⟩ := exists_isCoarseGrained hU hUb h
  convert hA using 1
  ext i j
  unfold coarseGrainedFromIntegrals
  simp only [of_apply, sampledQuadratic_eq hU h hA, mulVec_add, dotProduct_add, add_dotProduct,
    mulVec_single_one, single_one_dotProduct, col_apply]
  rw [show A j i = A i j from hA.1.apply i j]
  ring

end IsotropicDrift.Foundations
