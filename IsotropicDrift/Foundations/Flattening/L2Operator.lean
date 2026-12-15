/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.RawOperators
public import PDEFoundation.Sobolev.H1.GraphPairing
import PDEFoundation.Measure.BallMaximalStrongNorm

/-!
# L² realization of the segment integral

The ballwise integral defines a bounded linear map on equivalence classes.
Both its input and its zero-extended output are on the ambient domain.
-/

public section

open Filter MeasureTheory Set PDE PDE.Trudinger
open scoped ENNReal

namespace IsotropicDrift.Foundations.Flattening

open Bogovskii

/-- The uncentered maximal function used to dominate the centered estimates. -/
@[expose] noncomputable def l2FieldMajorant {d : ℕ} (U : Set (Vec d)) (Y : Vec d → Vec d) :
    Vec d → ℝ≥0∞ :=
  uncenteredBallMaximal (U.indicator fun y => vecEuclideanNorm (Y y))

/-- A Euclidean vector norm in the ambient L² space gives a maximal L² majorant. -/
theorem exists_l2FieldMajorant_bound (d : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ {U : Set (Vec d)}, MeasurableSet U →
      ∀ (F : HilbertVectorLp U 2),
        MemLp (l2FieldMajorant U fun y => (F y).toVec) 2 volume ∧
        eLpNorm (l2FieldMajorant U fun y => (F y).toVec) 2 volume ≤ ENNReal.ofReal H * ‖F‖ₑ := by
  let H := 2 * (((3 : ℝ) ^ d * 2 / (2 - 1)) ^ (1 / 2 : ℝ))
  refine ⟨H, by dsimp [H]; positivity, ?_⟩
  intro U hU F
  let g := U.indicator fun y => vecEuclideanNorm ((F y).toVec)
  have hF : MemLp (fun y => vecEuclideanNorm ((F y).toVec)) 2 (volumeOn U) := by
    simpa only [HilbertVec.norm_eq_vecEuclideanNorm] using (Lp.memLp F).norm
  have hg : MemLp g 2 volume := (memLp_indicator_iff_restrict hU).mpr hF
  have hn : eLpNorm g 2 volume = ‖F‖ₑ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hU, Lp.enorm_def]
    exact eLpNorm_congr_norm_ae hF.aestronglyMeasurable (Lp.aestronglyMeasurable F) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), HilbertVec.norm_eq_vecEuclideanNorm])
  have h : eLpNorm (uncenteredBallMaximal g) 2 volume ≤ ENNReal.ofReal H * ‖F‖ₑ := by
    rw [← hn]
    simpa only [ENNReal.ofReal_ofNat] using eLpNorm_uncenteredBallMaximal_le g (by norm_num : 1 < (2 : ℝ))
      (by simpa only [ENNReal.ofReal_ofNat] using hg)
  refine ⟨?_, h⟩
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)

/-- Build an L² linear operator from a bounded representative formula. -/
@[expose] noncomputable def liftL2Operator {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Lp E 2 μ → X → F)
    (hmem : ∀ u, MemLp (T u) 2 μ)
    (hsub : ∀ u v, T (u - v) =ᵐ[μ] T u - T v)
    (hsmul : ∀ (a : ℝ) u, T (a • u) =ᵐ[μ] a • T u)
    {K : ℝ} (hbound : ∀ u, eLpNorm (T u) 2 μ ≤ ENNReal.ofReal K * ‖u‖ₑ) :
    Lp E 2 μ →L[ℝ] Lp F 2 μ := by
  let S (u : Lp E 2 μ) := (hmem u).toLp (T u)
  have hs (u v : Lp E 2 μ) : S (u - v) = S u - S v := by
    apply Lp.ext
    filter_upwards [(hmem (u - v)).coeFn_toLp, (hmem u).coeFn_toLp, (hmem v).coeFn_toLp,
      Lp.coeFn_sub (S u) (S v), hsub u v] with x huv hu hv he ht
    change S (u - v) x = T (u - v) x at huv
    simp only [Pi.sub_apply] at he ht
    rw [huv, he, ht, hu, hv]
  let L : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := S
      map_add' := fun u v => by
        have hu := hs (u + v) v
        rw [add_sub_cancel_right, eq_sub_iff_add_eq] at hu
        exact hu.symm
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [(hmem (a • u)).coeFn_toLp, (hmem u).coeFn_toLp,
          Lp.coeFn_smul a (S u), hsmul a u] with x hau hu he ht
        change S (a • u) x = T (a • u) x at hau
        change S (a • u) x = (a • S u) x
        simp only [Pi.smul_apply] at he ht
        rw [hau, he, ht, hu] }
  refine L.mkContinuous (max K 0) fun u => ?_
  change ‖S u‖ ≤ max K 0 * ‖u‖
  rw [Lp.norm_toLp]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) (hbound u)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal', toReal_enorm] at h

/-- The L² operator has the specified representative. -/
theorem liftL2Operator_apply_ae {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Lp E 2 μ → X → F)
    (hmem : ∀ u, MemLp (T u) 2 μ)
    (hsub : ∀ u v, T (u - v) =ᵐ[μ] T u - T v)
    (hsmul : ∀ (a : ℝ) u, T (a • u) =ᵐ[μ] a • T u)
    {K : ℝ} (hbound : ∀ u, eLpNorm (T u) 2 μ ≤ ENNReal.ofReal K * ‖u‖ₑ)
    (u : Lp E 2 μ) :
    ⇑(liftL2Operator T hmem hsub hsmul hbound u) =ᵐ[μ] T u :=
  (hmem u).coeFn_toLp

/-- The native representative of a Hilbert-valued L² field has L² Euclidean magnitude. -/
theorem fieldMagnitude_memLp {d : ℕ} {U : Set (Vec d)} (F : HilbertVectorLp U 2) :
    MemLp (fun y => vecEuclideanNorm ((F y).toVec)) 2 (volumeOn U) := by
  simpa only [HilbertVec.norm_eq_vecEuclideanNorm] using (Lp.memLp F).norm

/-- The native representative of an L² field is a.e. measurable. -/
theorem field_aemeasurable {d : ℕ} {U : Set (Vec d)} (F : HilbertVectorLp U 2) :
    AEMeasurable (fun y => (F y).toVec) (volumeOn U) :=
  Internal.toHilbert.symm.continuous.measurable.comp_aemeasurable
    (Lp.aestronglyMeasurable F).aemeasurable

private theorem segment_input_integrable {d : ℕ} {U : Set (Vec d)}
    (F : HilbertVectorLp U 2) (c : Vec d) {r : ℝ} (hr : 0 < r)
    (hLU : euclideanBall c r ⊆ U) :
    IntegrableOn (fun y => vecEuclideanNorm ((F y).toVec)) (euclideanBall c r) := by
  let : IsFiniteMeasure (volumeOn (euclideanBall c r)) := isFiniteMeasure_volumeOn_euclideanBall c hr.le
  exact ((fieldMagnitude_memLp F).mono_measure (Measure.restrict_mono_set volume hLU)).integrable (by norm_num)

private theorem indicator_magnitude_le {d : ℕ} {U L : Set (Vec d)} (hLU : L ⊆ U)
    (Y : Vec d → Vec d) (x : Vec d) :
    |(L.indicator fun y => vecEuclideanNorm (Y y)) x| ≤
      |(U.indicator fun y => vecEuclideanNorm (Y y)) x| := by
  by_cases hx : x ∈ L
  · rw [indicator_of_mem hx, indicator_of_mem (hLU hx)]
  · rw [indicator_of_notMem hx, abs_zero]
    exact abs_nonneg _

/-- The segment average on an interior ball, as an L² operator with
zero-extended output. Its representative is fixed by the integral formula. -/
theorem exists_segmentL2Operator {d : ℕ} (hd : 2 ≤ d) {U : Set (Vec d)}
    (hU : MeasurableSet U) (c : Vec d) {r : ℝ} (hr : 0 < r) (hLU : euclideanBall c r ⊆ U) :
    ∃ D : HilbertVectorLp U 2 →L[ℝ] ScalarLp U 2,
      ∀ F : HilbertVectorLp U 2, ⇑(D F) =ᵐ[volumeOn U]
        (euclideanBall c r).indicator (segmentPotential (euclideanBall c r) (euclideanBall c r)
          fun y => (F y).toVec) := by
  let L := euclideanBall c r
  let hL := isOpenBoundedConvexDomain_euclideanBall c hr
  let T (F : HilbertVectorLp U 2) := L.indicator (segmentPotential L L fun y => (F y).toVec)
  let N (F : HilbertVectorLp U 2) := fun y => (F y).toVec
  have hm (F : HilbertVectorLp U 2) : AEMeasurable (N F) (volumeOn L) :=
    (field_aemeasurable F).mono_ac (Measure.restrict_mono_set volume hLU).absolutelyContinuous
  obtain ⟨H, hH, hmajor⟩ := exists_l2FieldMajorant_bound d
  obtain ⟨K, hK, hseg⟩ := exists_segmentPotential_ball_bound d hd
  have hmeas (F : HilbertVectorLp U 2) : AEStronglyMeasurable (T F) (volumeOn U) :=
    ((measurable_segmentPotential_of_aemeasurable hL.measurableSet (hm F)).indicator
      hL.measurableSet).aestronglyMeasurable
  have hbound (F : HilbertVectorLp U 2) :
      eLpNorm (T F) 2 (volumeOn U) ≤ ENNReal.ofReal (K * r * H) * ‖F‖ₑ := by
    have hpt (x : Vec d) : ‖T F x‖ₑ ≤ ENNReal.ofReal (K * r) * l2FieldMajorant U (N F) x := by
      by_cases hx : x ∈ L
      · rw [show T F x = segmentPotential L L (N F) x from indicator_of_mem hx _]
        exact (hseg c hr (hm F) x hx).trans (mul_le_mul_right
          ((centeredBallMaximal_mono_ae (ae_of_all _ (indicator_magnitude_le hLU (N F))) x).trans
            (centeredBallMaximal_le_uncentered _ x)) _)
      · rw [show T F x = 0 from indicator_of_notMem hx _, enorm_zero]
        exact zero_le
    have hmul := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (hmeas F)
      (g := l2FieldMajorant U (N F))
      (ae_of_all _ fun x => by simpa only [enorm_eq_self] using hpt x)
    refine hmul.trans ((mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hmajor hU F).2) _).trans_eq ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg hK.le hr.le), mul_assoc]
  have hmem (F : HilbertVectorLp U 2) : MemLp (T F) 2 (volumeOn U) :=
    (hbound F).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)
  have hsub (F G : HilbertVectorLp U 2) : T (F - G) =ᵐ[volumeOn U] T F - T G := by
    have hFG : N (F - G) =ᵐ[volumeOn L] N F - N G := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hLU) (Lp.coeFn_sub F G)] with x hx
      change ((F - G) x).toVec = (F x).toVec - (G x).toVec
      rw [hx]
      rfl
    have heq := segmentPotential_sub_ae_of_aemeasurable (by omega)
      hL.measurableSet hL.measurableSet hL Subset.rfl Subset.rfl
      (hasEuclideanDiameterLE_euclideanBall c hr) (by positivity) (hm F) (hm G)
      (segment_input_integrable F c hr hLU) (segment_input_integrable G c hr hLU)
    have hre : (volumeOn U).restrict L = volumeOn L :=
      Measure.restrict_restrict_of_subset hLU
    have hdif := (ae_restrict_iff' hL.measurableSet).mp (hre.symm ▸ heq)
    filter_upwards [hdif] with x h
    by_cases hx : x ∈ L
    · simp only [T, indicator_of_mem hx, Pi.sub_apply]
      rw [segmentPotential_congr_ae hL.measurableSet hFG]
      exact h hx
    · simp only [T, indicator_of_notMem hx, Pi.sub_apply, sub_zero]
  have hsmul (a : ℝ) (F : HilbertVectorLp U 2) : T (a • F) =ᵐ[volumeOn U] a • T F := by
    have hF : N (a • F) =ᵐ[volumeOn L] a • N F := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hLU) (Lp.coeFn_smul a F)] with x hx
      change ((a • F) x).toVec = a • (F x).toVec
      rw [hx]
      rfl
    apply ae_of_all
    intro x
    by_cases hx : x ∈ L
    · simp only [T, indicator_of_mem hx, Pi.smul_apply]
      rw [segmentPotential_congr_ae hL.measurableSet hF, segmentPotential_smul, Pi.smul_apply]
    · simp only [T, indicator_of_notMem hx, Pi.smul_apply, smul_zero]
  exact ⟨liftL2Operator T hmem hsub hsmul hbound,
    liftL2Operator_apply_ae T hmem hsub hsmul hbound⟩


end IsotropicDrift.Foundations.Flattening
