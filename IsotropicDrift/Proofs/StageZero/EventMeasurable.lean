/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.CoarseGrainedMeas.FrozenMatrix
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMeas.Reconstruction
import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
import Mathlib.Analysis.Matrix.Order
import IsotropicDrift.Foundations.DriftLimit.CubeNorm
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import PDEFoundation.Ambient.EllipticNormalization
import Mathlib.Topology.Semicontinuity.Basic

/-! # Local measurability of the stage-zero event -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.PoincareForms

variable {d : ℕ}

private theorem lowerSemicontinuous_cube_integral {μ : Measure (PDE.Vec d)} {r : ℝ}
    (hr : 0 < r) {f : PDE.Vec d → ℝ≥0∞} (hf : Measurable f) :
    LowerSemicontinuous (fun x => ∫⁻ y in cube x r, f y ∂μ) := by
  simp_rw [← lintegral_indicator (isOpen_cube _ _).measurableSet]
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro x
  refine (lintegral_mono fun y => ?_).trans (lintegral_liminf_le fun i =>
    hf.indicator (isOpen_cube i r).measurableSet)
  by_cases hy : y ∈ cube x r
  · have hm : ∀ᶠ i in 𝓝 x, y ∈ cube i r := by
      simp only [cube_eq_metric_ball _ hr, Metric.mem_ball] at hy ⊢
      exact ((continuous_const.dist continuous_id).tendsto x).eventually_lt_const hy
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hm] with i hi
    rw [indicator_of_mem hy, indicator_of_mem hi]
  · rw [indicator_of_notMem hy]
    exact bot_le

private theorem lowerSemicontinuous_cube_avg (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    {f : PDE.Vec d → ℝ} (hf : Measurable f) :
    LowerSemicontinuous (fun x => avgLpNorm (2 * d : ℕ) (cube x r) f) := by
  let q : ℝ≥0∞ := (2 * d : ℕ)
  let μ : Measure (PDE.Vec d) := (ENNReal.ofReal r ^ d)⁻¹ • volume
  have he (x : PDE.Vec d) : avgLpNorm q (cube x r) f =
      (∫⁻ y in cube x r, ‖f y‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
    unfold avgLpNorm
    rw [DriftLimit.volume_cube, ← Measure.restrict_smul]
    exact eLpNorm_eq_lintegral_rpow_enorm_toReal (DriftLimit.exponent_ne_zero hd)
      (ENNReal.natCast_ne_top _) hf.aestronglyMeasurable
  change LowerSemicontinuous (fun x => avgLpNorm q (cube x r) f)
  simp_rw [he]
  refine ENNReal.continuous_rpow_const.comp_lowerSemicontinuous
    (lowerSemicontinuous_cube_integral hr (hf.enorm.pow_const _)) ?_
  exact fun _ _ hab => ENNReal.rpow_le_rpow hab (by
    rw [show q.toReal = 2 * (d : ℝ) from DriftLimit.exponent_toReal d]
    positivity)

private theorem measurable_local_drift_norms (hd : 0 < d) {Lam : ℝ} (m : ℕ)
    {r : ℝ} (hr : 0 < r) {U : Set (PDE.Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (t : ℝ≥0∞) :
    MeasurableSet[realSigmaOn Lam m U]
      {ω : RealSpace d Lam | ∀ x : PDE.Vec d, cube x r ⊆ U →
        ENNReal.ofReal r * avgLpNorm (2 * d : ℕ) (cube x r)
          (fun y => PDE.vecEuclideanNorm (ω.1.b m y)) ≤ t} := by
  classical
  let Ω := RealSpace d Lam
  let _ : MeasurableSpace Ω := realSigmaOn Lam m U
  let b (ω : Ω) := ω.1.b m
  let datum (i : Fin d) (ω : Ω) (E : BoundedBorel U) := ∫ x in E.1, b ω x i
  have hdata (i : Fin d) : Measurable (datum i) := by
    let ξ := fun (ω : Ω) (E : BoundedBorel U) =>
      ((restrictField U ω.1.a ω.1.b E).1, fun k : Fin (m + 1) =>
        (restrictField U ω.1.a ω.1.b E).2 k)
    have hξ : Measurable ξ := by
      change Measurable[realSigmaOn Lam m U] ξ
      rw [show realSigmaOn Lam m U = MeasurableSpace.comap ξ inferInstance from
        MeasurableSpace.comap_comp]
      exact comap_measurable ξ
    exact Measurable.of_eval fun E => (measurable_pi_apply i).comp
      ((measurable_pi_apply (Fin.last m)).comp (measurable_snd.comp ((measurable_pi_apply E).comp hξ)))
  let f (ω : Ω) (x : PDE.Vec d) : PDE.Vec d :=
    fun i => recoverScalar hU.measurableSet (datum i ω) x
  have hf : Measurable (Function.uncurry f) :=
    Measurable.of_eval fun i => (measurable_recoverScalar hU.measurableSet).comp
      (((hdata i).comp measurable_fst).prodMk measurable_snd)
  have heq (ω : Ω) : f ω =ᵐ[volume.restrict U] b ω := by
    suffices h : ∀ i : Fin d, (fun x => f ω x i) =ᵐ[volume.restrict U] (fun x => b ω x i) by
      exact (ae_all_iff.mpr h).mono (fun _ hx => funext hx)
    intro i
    have hK := hUb.isCompact_closure
    have hLp := ω.2.2.2 m (closure U) hK i
    have : IsFiniteMeasure (volume.restrict (closure U)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact recoverScalar_integrals_ae hU
      (IntegrableOn.mono_set (hLp.integrable (DriftLimit.exponent_one_le hd)) subset_closure)
  let J := {x : PDE.Vec d // cube x r ⊆ U}
  let H (ω : Ω) (x : PDE.Vec d) := ENNReal.ofReal r *
    avgLpNorm (2 * d : ℕ) (cube x r) (fun y => PDE.vecEuclideanNorm (f ω y))
  have hsub (ω : Ω) (x : J) : H ω x.1 =
      ENNReal.ofReal r * avgLpNorm (2 * d : ℕ) (cube x.1 r)
        (fun y => PDE.vecEuclideanNorm (b ω y)) := by
    refine congrArg (ENNReal.ofReal r * ·) (eLpNorm_congr_ae ?_)
    exact ((heq ω).filter_mono (ae_mono (Measure.restrict_mono_set volume x.2))).mono
      (fun _ hx => congrArg PDE.vecEuclideanNorm hx) |>.filter_mono
        (Measure.ae_smul_measure_le _)
  have hH (x : PDE.Vec d) : Measurable (fun ω : Ω => H ω x) :=
    measurable_const.mul (DriftLimit.measurable_avgLpNorm_sections
      (v := fun ω y => PDE.vecEuclideanNorm (f ω y)) (PDE.continuous_vecEuclideanNorm.measurable.comp hf) hd _)
  have hclosed (ω : Ω) : IsClosed {x : J | H ω x.1 ≤ t} := by
    have hv : Measurable (fun y => PDE.vecEuclideanNorm (f ω y)) :=
      PDE.continuous_vecEuclideanNorm.measurable.comp (hf.comp measurable_prodMk_left)
    have hsemi : LowerSemicontinuous (H ω) :=
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
        (lowerSemicontinuous_cube_avg hd hr hv) (fun _ _ hle => mul_le_mul_right hle _)
    exact (hsemi.comp continuous_subtype_val).isClosed_preimage t
  let G (ω : Ω) (x : PDE.Vec d) := ENNReal.ofReal r *
    avgLpNorm (2 * d : ℕ) (cube x r) (fun y => PDE.vecEuclideanNorm (b ω y))
  change MeasurableSet {ω : Ω | ∀ x, cube x r ⊆ U → G ω x ≤ t}
  have he : {ω : Ω | ∀ x, cube x r ⊆ U → G ω x ≤ t} = {ω : Ω | ∀ x : J, H ω x.1 ≤ t} := by
    ext ω
    change (∀ x, cube x r ⊆ U → G ω x ≤ t) ↔ (∀ x : J, H ω x.1 ≤ t)
    exact ⟨fun h x => (hsub ω x).trans_le (h x.1 x.2),
      fun h x hx => (hsub ω ⟨x, hx⟩).symm.trans_le (h ⟨x, hx⟩)⟩
  rw [he]
  cases isEmpty_or_nonempty J
  · have he' : {ω : Ω | ∀ x : J, H ω x.1 ≤ t} = univ :=
      eq_univ_of_forall fun _ x => isEmptyElim x
    rw [he']
    exact MeasurableSet.univ
  · let v := TopologicalSpace.denseSeq J
    have he' : {ω : Ω | ∀ x : J, H ω x.1 ≤ t} = ⋂ n : ℕ, {ω : Ω | H ω (v n).1 ≤ t} := by
      ext ω
      rw [mem_iInter]
      refine ⟨fun h n => h (v n), fun h x => ?_⟩
      have hh := (hclosed ω).closure_subset_iff.mpr (show range v ⊆ {x : J | H ω x.1 ≤ t} from
        fun y hy => by obtain ⟨n, rfl⟩ := hy; exact h n)
      rw [(TopologicalSpace.denseRange_denseSeq J).closure_range] at hh
      exact hh (mem_univ x)
    exact he'.symm ▸ MeasurableSet.iInter fun n => measurableSet_le (hH _) measurable_const

private theorem realSpace_cgData {Lam : ℝ} (hLam : 1 ≤ Lam)
    (x : PDE.Vec d) (r : ℝ) (ω : RealSpace d Lam) :
    IsCGData (cube x r) ω.1.a := by
  have hU := isOpenBoundedConvexDomain_cube x r
  refine isCGData_iff_exists_ellipticOn.mpr
    ⟨hU.isOpen, hU.isBoundedDomain.isBounded, 1, Lam,
      ω.2.1.mono_measure Measure.restrict_le_self, one_pos, ?_, ?_⟩
  · exact (ω.2.2.1.filter_mono (ae_mono Measure.restrict_le_self)).mono fun y hy =>
      PDE.vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix
        ⟨one_pos, hLam, fun v => by simpa only [one_mul] using (hy v).1, fun v => (hy v).2⟩
  · exact (ω.2.2.1.filter_mono (ae_mono Measure.restrict_le_self)).mono fun y hy v => by
      rw [PDE.vecDot_symmPart_matVecMul, one_mul]
      exact (hy v).1

private theorem measurable_local_excess {Lam : ℝ} (hLam : 1 ≤ Lam) (m : ℕ)
    (x : PDE.Vec d) (r σ ε : ℝ) :
    MeasurableSet[realSigmaOn Lam m (cube x r)]
      {ω : RealSpace d Lam | ExcessAtMost (cube x r) ω.1.a σ ε} := by
  let Q := cube x r
  let hQ := isOpenBoundedConvexDomain_cube x r
  let h (ω : RealSpace d Lam) := realSpace_cgData hLam x r ω
  let A (ω : RealSpace d Lam) := coarseGrainedMatrix Q ω.1.a (h ω)
  have hA : Measurable[realSigmaOn Lam m Q] A := by
    rw [show realSigmaOn Lam m Q = fieldSigma (fun ω : RealSpace d Lam => ω.1.a)
      (fun k ω => ω.1.b k) m Q from MeasurableSpace.comap_comp]
    exact measurable_coarseGrainedMatrix_fieldSigma m hQ.isOpen hQ.isBoundedDomain.isBounded h
  let B := bSigmaInvSqrt (d := d) σ
  let L : Mat2 d → Mat2 d := fun M => (1 + ε) • (1 : Mat2 d) - B * M * B
  by_cases hε : 0 ≤ ε
  · have he : {ω : RealSpace d Lam | ExcessAtMost Q ω.1.a σ ε} =
        {ω : RealSpace d Lam | (L (A ω)).PosSemidef} := by
      ext ω
      have hSpec := coarseGrainedMatrix_spec (h ω)
      have hAs : (A ω).IsSymm := ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hSpec.1).1
      have hBs := isSymm_bSigmaInvSqrt (d := d) σ
      have hSym : (B * A ω * B).IsSymm := by
        unfold Matrix.IsSymm
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hBs.eq, hAs.eq, Matrix.mul_assoc]
      have hiff : matrixExcess (A ω) σ ≤ ε ↔ (L (A ω)).PosSemidef := by
        unfold matrixExcess
        rw [max_le_iff, and_iff_left hε, sub_le_iff_le_add, add_comm ε 1]
        exact lambdaMax_le_iff_of_nonneg hSym (by linarith only [hε])
      change ExcessAtMost Q ω.1.a σ ε ↔ (L (A ω)).PosSemidef
      constructor
      · rintro ⟨_, M, hM, hle⟩
        have heq : M = A ω := hSpec.2 M hM
        rw [heq] at hle
        exact hiff.mp hle
      · exact fun hle => ⟨h ω, A ω, hSpec.1, hiff.mpr hle⟩
    rw [he]
    have hL : Continuous L := by
      unfold L
      exact continuous_const.sub ((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const)
    exact (hL.measurable.comp hA) Matrix.posSemidef_is_closed.measurableSet
  · have he : {ω : RealSpace d Lam | ExcessAtMost Q ω.1.a σ ε} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ω ⟨_, M, _, hM⟩
      exact hε ((le_max_right _ 0).trans hM)
    rw [he]
    let _ : MeasurableSpace (RealSpace d Lam) := realSigmaOn Lam m Q
    exact MeasurableSet.empty

/-- The good events are measurable at level `m₀` with reach `30 r₀` (Section 10). -/
theorem stage_zero_events_local (hd : 0 < d) (p : ConstructionParams d) (hLam : 1 ≤ p.Lam)
    (kit : Kit d) (run : Run d) :
    IsLocalEvents p.Lam (p.S.m 0) (30 * p.S.r 0) (good p kit run 0) := by
  rw [good_zero]
  intro z
  let r := p.S.r 0
  let U := cube (latticePoint z) (4 * r)
  have hr : 0 < r := by unfold r ScaleParameters.r; positivity
  let hU := isOpenBoundedConvexDomain_cube (latticePoint z) (4 * r)
  have hwin : U ⊆ cube (latticePoint z) (2 * (30 * r)) :=
    DriftLimit.cube_subset_cube _ (by linarith only [hr])
  refine realSigmaOn_mono_region (m := p.S.m 0) hwin _ ?_
  have hEx : MeasurableSet[realSigmaOn p.Lam (p.S.m 0) U]
      {ω : RealSpace d p.Lam | ∀ k : ℕ, k ≤ 2 → ∀ y : Fin d → ℤ,
        cube (latticePoint y) (p.rShifted (2 - k)) ⊆ U →
        ExcessAtMost (cube (latticePoint y) (p.rShifted (2 - k))) ω.1.a
          (run.sigma 0) (p.epsLadder 0 k)} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    refine MeasurableSet.iInter fun y => MeasurableSet.iInter fun hy => ?_
    exact realSigmaOn_mono_region hy _
      (measurable_local_excess hLam _ _ _ _ _)
  exact hEx.inter (measurable_local_drift_norms hd _ hr hU.isOpen hU.isBoundedDomain.isBounded _)

end IsotropicDrift.Construction

end
