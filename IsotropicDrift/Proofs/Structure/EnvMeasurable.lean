/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment

/-!
# Measurability of the realization space (Section 6)

For a random environment `(a, b₀, b₁, …)` the set of samples whose realization lies in the realization
space `Ω` of `d.local` is measurable: the ellipticity condition is tested on a countable dense set
of vectors, and the local integrability of the drifts on the balls `B_N`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace IsotropicDrift.Construction.StructureInternal

variable {d : ℕ}

private theorem measurable_vecDot_inv (ξ : PDE.Vec d) :
    Measurable (fun M : PDE.Mat d => PDE.vecDot ξ (PDE.matVecMul M⁻¹ ξ)) := by
  have hinv : Measurable (fun M : PDE.Mat d => M⁻¹) := by
    have h : (fun M : PDE.Mat d => M⁻¹) = fun M => Ring.inverse M.det • M.adjugate :=
      funext fun M => Matrix.inv_def M
    rw [h]
    have h1 : Measurable (fun M : PDE.Mat d => Ring.inverse M.det) := by
      simp only [Ring.inverse_eq_inv']
      exact (continuous_id.matrix_det.measurable).inv
    have h2 : Measurable (fun M : PDE.Mat d => M.adjugate) :=
      continuous_id.matrix_adjugate.measurable
    exact h1.smul h2
  unfold PDE.vecDot PDE.matVecMul
  refine Finset.measurable_sum _ fun i _ => (measurable_const).mul ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hinv)).mul measurable_const

private theorem measurable_vecDot_mul (ξ : PDE.Vec d) :
    Measurable (fun M : PDE.Mat d => PDE.vecDot ξ (PDE.matVecMul M ξ)) := by
  have hid : Measurable (fun M : PDE.Mat d => M) := measurable_id
  unfold PDE.vecDot PDE.matVecMul
  refine Finset.measurable_sum _ fun i _ => (measurable_const).mul ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hid)).mul measurable_const

/-- The two ellipticity inequalities of `d.local`, for one vector. -/
private def Ell (Lam : ℝ) (M : PDE.Mat d) (ξ : PDE.Vec d) : Prop :=
  PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul M ξ) ∧
    Lam⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul M⁻¹ ξ)

private theorem isClosed_ell (Lam : ℝ) (M : PDE.Mat d) : IsClosed {ξ : PDE.Vec d | Ell Lam M ξ} := by
  have hc : Continuous (fun ξ : PDE.Vec d => PDE.vecNormSq ξ) := by
    unfold PDE.vecNormSq PDE.vecDot; fun_prop
  have h1 : Continuous (fun ξ : PDE.Vec d => PDE.vecDot ξ (PDE.matVecMul M ξ)) := by
    unfold PDE.vecDot PDE.matVecMul; fun_prop
  have h2 : Continuous (fun ξ : PDE.Vec d => PDE.vecDot ξ (PDE.matVecMul M⁻¹ ξ)) := by
    unfold PDE.vecDot PDE.matVecMul; fun_prop
  exact (isClosed_le hc h1).inter (isClosed_le (continuous_const.mul hc) h2)

private theorem measurableSet_ell_fail {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → PDE.Vec d → PDE.Mat d} (ha : Measurable (Function.uncurry a)) (Lam : ℝ)
    (ξ : PDE.Vec d) : MeasurableSet {p : Ω × PDE.Vec d | ¬ Ell Lam (a p.1 p.2) ξ} := by
  have hm : Measurable (fun p : Ω × PDE.Vec d => a p.1 p.2) := ha
  have h1 := (measurable_vecDot_mul ξ).comp hm
  have h2 := (measurable_vecDot_inv ξ).comp hm
  have : {p : Ω × PDE.Vec d | ¬ Ell Lam (a p.1 p.2) ξ} =
      {p | ¬ (PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a p.1 p.2) ξ))} ∪
      {p | ¬ (Lam⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a p.1 p.2)⁻¹ ξ))} := by
    ext p
    simp only [Ell, not_and_or, mem_ofPred_eq, mem_union]
  rw [this]
  exact (measurableSet_le measurable_const h1).compl.union
    (measurableSet_le measurable_const h2).compl

/-- The set of samples with the ellipticity bounds almost everywhere is measurable. -/
private theorem measurableSet_ell {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → PDE.Vec d → PDE.Mat d} (ha : Measurable (Function.uncurry a)) (Lam : ℝ) :
    MeasurableSet {ω : Ω | ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ ξ, Ell Lam (a ω x) ξ} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (PDE.Vec d)
  let E : Set (Ω × PDE.Vec d) := ⋃ ξ ∈ D, {p | ¬ Ell Lam (a p.1 p.2) ξ}
  have hE : MeasurableSet E :=
    MeasurableSet.biUnion hDc fun ξ _ => measurableSet_ell_fail ha Lam ξ
  have hmeas : Measurable fun ω : Ω => (volume : Measure (PDE.Vec d)) (Prod.mk ω ⁻¹' E) :=
    measurable_measure_prodMk_left hE
  have hset : {ω : Ω | ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ ξ, Ell Lam (a ω x) ξ} =
      (fun ω : Ω => (volume : Measure (PDE.Vec d)) (Prod.mk ω ⁻¹' E)) ⁻¹' {0} := by
    ext ω
    have hx : ∀ x : PDE.Vec d, (∀ ξ, Ell Lam (a ω x) ξ) ↔ x ∉ Prod.mk ω ⁻¹' E := by
      intro x
      have hiff : x ∈ Prod.mk ω ⁻¹' E ↔ ∃ ξ ∈ D, ¬ Ell Lam (a ω x) ξ := by
        simp only [E, mem_preimage, mem_iUnion, exists_prop, mem_ofPred_eq]
      rw [hiff]
      push Not
      refine ⟨fun h ξ _ => h ξ, fun h ξ => ?_⟩
      have hcl := isClosed_ell Lam (a ω x)
      have hsub : D ⊆ {ξ | Ell Lam (a ω x) ξ} := fun ξ hξ => h ξ hξ
      have := closure_minimal hsub hcl
      rw [hDd.closure_eq] at this
      exact this (mem_univ ξ)
    have hset' : {x : PDE.Vec d | ¬ ∀ ξ, Ell Lam (a ω x) ξ} = Prod.mk ω ⁻¹' E := by
      ext x
      simp only [mem_ofPred_eq, hx x, not_not]
    rw [mem_ofPred_eq, mem_preimage, mem_singleton_iff, ae_iff, hset']
  rw [hset]
  exact hmeas (measurableSet_singleton 0)

private theorem measurable_eLpNorm_section {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {f : Ω → X → ℝ} (hf : Measurable (Function.uncurry f)) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (μ : Measure X) [SFinite μ] : Measurable fun ω => eLpNorm (f ω) p μ := by
  have h : ∀ ω, eLpNorm (f ω) p μ = (∫⁻ x, ‖f ω x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
    fun ω => eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt
      ((hf.comp measurable_prodMk_left).aestronglyMeasurable)
  simp_rw [h]
  have hm : Measurable (fun q : Ω × X => ‖f q.1 q.2‖ₑ ^ p.toReal) :=
    (hf.enorm).pow_const _
  exact (hm.lintegral_prod_right').pow_const _

/-- The drifts are locally `L^{2d}` for a measurable set of samples. -/
private theorem measurableSet_drift {Ω : Type*} [MeasurableSpace Ω] {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    (hd : 0 < d) (hb : ∀ m, Measurable (Function.uncurry (bs m))) :
    MeasurableSet {ω : Ω | ∀ m : ℕ, ∀ K : Set (PDE.Vec d), IsCompact K → ∀ i : Fin d,
      MemLp (fun x => bs m ω x i) (2 * d : ℕ) (volume.restrict K)} := by
  have hp0 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 2 * d ≠ 0 by omega)
  have hpt : ((2 * d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hset : {ω : Ω | ∀ m : ℕ, ∀ K : Set (PDE.Vec d), IsCompact K → ∀ i : Fin d,
      MemLp (fun x => bs m ω x i) (2 * d : ℕ) (volume.restrict K)} =
      {ω : Ω | ∀ (m N : ℕ) (i : Fin d), eLpNorm (fun x => bs m ω x i) (2 * d : ℕ)
        (volume.restrict (Metric.closedBall (0 : PDE.Vec d) (N : ℝ))) < ⊤} := by
    ext ω
    simp only [mem_ofPred_eq, MemLp]
    constructor
    · intro h m N i
      exact h m _ (isCompact_closedBall _ _) i
    · intro h m K hK i
      obtain ⟨N, hN⟩ := hK.isBounded.subset_closedBall (0 : PDE.Vec d)
      obtain ⟨n, hn⟩ := exists_nat_ge N
      refine lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)) (h m n i)
      exact hN.trans (Metric.closedBall_subset_closedBall hn)
  rw [hset]
  have hmeas : ∀ (m N : ℕ) (i : Fin d), Measurable fun ω => eLpNorm (fun x => bs m ω x i)
      (2 * d : ℕ) (volume.restrict (Metric.closedBall (0 : PDE.Vec d) (N : ℝ))) := fun m N i =>
    measurable_eLpNorm_section (f := fun ω x => bs m ω x i)
      ((measurable_pi_apply i).comp (hb m)) hp0 hpt _
  have : {ω : Ω | ∀ (m N : ℕ) (i : Fin d), eLpNorm (fun x => bs m ω x i) (2 * d : ℕ)
        (volume.restrict (Metric.closedBall (0 : PDE.Vec d) (N : ℝ))) < ⊤} =
      ⋂ m : ℕ, ⋂ N : ℕ, ⋂ i : Fin d, {ω | eLpNorm (fun x => bs m ω x i) (2 * d : ℕ)
        (volume.restrict (Metric.closedBall (0 : PDE.Vec d) (N : ℝ))) < ⊤} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun m : ℕ => MeasurableSet.iInter fun N : ℕ => MeasurableSet.iInter fun i : Fin d =>
    measurableSet_lt (hmeas m N i) measurable_const

/-- The realization space is measurable in the sampling space. -/
theorem measurableSet_inRealizationSpace {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    (hd : 0 < d) (henv : IsRandomEnvironment a bs) (Lam : ℝ) :
    MeasurableSet {ω : Ω | InRealizationSpace Lam (realize a bs ω)} := by
  have h1 : ∀ ω, AEStronglyMeasurable (a ω) volume := fun ω => by
    have hm : Measurable fun x : PDE.Vec d => fun i j : Fin d => a ω x i j :=
      Measurable.of_eval fun i => Measurable.of_eval fun j =>
        ((henv.1.eval_matrix (i := i) (j := j)).comp measurable_prodMk_left)
    have ho : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → PDE.Mat d) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    exact ho.comp_aestronglyMeasurable hm.aestronglyMeasurable
  have : {ω : Ω | InRealizationSpace Lam (realize a bs ω)} =
      {ω : Ω | ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ ξ, Ell Lam (a ω x) ξ} ∩
      {ω : Ω | ∀ m : ℕ, ∀ K : Set (PDE.Vec d), IsCompact K → ∀ i : Fin d,
        MemLp (fun x => bs m ω x i) (2 * d : ℕ) (volume.restrict K)} := by
    ext ω
    simp only [InRealizationSpace, realize, Ell, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨h1 ω, h.1, h.2⟩⟩
  rw [this]
  exact (measurableSet_ell henv.1 Lam).inter (measurableSet_drift hd henv.2)

end IsotropicDrift.Construction.StructureInternal

end
