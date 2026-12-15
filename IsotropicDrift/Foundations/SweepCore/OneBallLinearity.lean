/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.GenerationCorrection
import IsotropicDrift.Foundations.SweepCore.SourceLinearity
import IsotropicDrift.Foundations.SweepCore.ResponseLinearity
import IsotropicDrift.Foundations.SweepCore.KernelLinearity
import IsotropicDrift.Foundations.SweepCore.LocalResponse
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Linearity of a sweep step on one ball

At fixed ball and parent region the current and its skew potential in
Section 8 are linear in the incoming solenoidal field.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham Bogovskii IsotropicDrift.Construction

variable {d n : ℕ}

private theorem cutoffDivergence_add_smul (η : Vec d → ℝ) (F G : Vec d → Vec d) (a : ℝ) :
    cutoffDivergence η (F + a • G) = cutoffDivergence η F + a • cutoffDivergence η G := by
  funext x
  unfold cutoffDivergence
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]

/-- At fixed ball and parent density, the response field is linear up
to ambient a.e. equality. -/
theorem sweepBallCurrent_add_smul (hd : 2 ≤ d) {c : Vec d} {b R : ℝ} (hb : 0 < b)
    (hR : b < R) {Ω Z : Set (Vec d)} (hΩ : MeasurableSet Ω) (hZ : MeasurableSet Z)
    (hZU : Z ⊆ euclideanBall c R) {F G : Vec d → Vec d}
    (hFm : Measurable F) (hGm : Measurable G)
    (hF : VecMemLp (2 * d : ℕ) (euclideanBall c R) F)
    (hG : VecMemLp (2 * d : ℕ) (euclideanBall c R) G)
    (hFs : IsDivFreeOn (euclideanBall c R) F) (hGs : IsDivFreeOn (euclideanBall c R) G) (a : ℝ) :
    sweepBallCurrent c b R Ω Z (F + a • G) =ᵐ[volume]
      (fun x => sweepBallCurrent c b R Ω Z F x + a • sweepBallCurrent c b R Ω Z G x) := by
  let U := euclideanBall c R
  let η := sweepCollar c b R
  let s := cutoffDivergence η F
  let t := cutoffDivergence η G
  let P : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)
  have hP : (2 : ℝ≥0∞) ≤ P := by dsimp [P]; exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hp := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hP
  have hR₀ := hb.trans hR
  have hU := measurableSet_euclideanBall c R
  have hu := (volume_euclideanBall_ne_top c hR₀.le).lt_top
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hu.ne
  have hs₀ : ∀ x ∉ U, s x = 0 := (sweepCollar_data c hb hR hFm hFs).2.1
  have ht₀ : ∀ x ∉ U, t x = 0 := (sweepCollar_data c hb hR hGm hGs).2.1
  have hs : MemLp s P (volumeOn U) := ((sweepCollar_data_bound c hb hR hFm hFs U P hF).1).restrict _
  have ht : MemLp t P (volumeOn U) := ((sweepCollar_data_bound c hb hR hGm hGs U P hG).1).restrict _
  have hsg := (sweepBallSource_memLp hΩ hU hZ hZU hu hs hs₀).1.mono_exponent hP
  have htg := (sweepBallSource_memLp hΩ hU hZ hZU hu ht ht₀).1.mono_exponent hP
  have hw := sweepNeumannResponse_add_smul hR₀ hsg htg a
  change sweepNeumannResponse c R (sweepBallSource U Ω Z s + a • sweepBallSource U Ω Z t)
    =ᵐ[volume] (fun x => sweepBallGradient c b R Ω Z F x +
      a • sweepBallGradient c b R Ω Z G x) at hw
  have hwe : (sweepBallGradient c b R Ω Z (F + a • G)) =ᵐ[volume]
    (fun x => sweepBallGradient c b R Ω Z F x + a • sweepBallGradient c b R Ω Z G x) := by
    refine Filter.EventuallyEq.trans ?_ hw
    apply Filter.EventuallyEq.of_eq
    unfold sweepBallGradient
    rw [cutoffDivergence_add_smul, sweepBallSource_add_smul hU hΩ hu hp hs ht]
  filter_upwards [hwe] with x hxw
  by_cases hx : x ∈ U
  · have hve := sweepParentResponse_add_smul hd hR₀ hΩ hZ hZU hs ht hs₀ ht₀ a hx
    unfold sweepBallCurrent
    change U.indicator (fun x => η x • (F + a • G) x + sweepBallGradient c b R Ω Z (F + a • G) x -
      sweepParentResponse U Ω Z (cutoffDivergence η (F + a • G)) x) x = _
    simp only [indicator_of_mem hx, indicator_of_mem (show x ∈ euclideanBall c R from hx)]
    rw [cutoffDivergence_add_smul, hve, hxw]
    simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (η x) a _]
    rw [smul_sub, smul_add]
    abel
  · unfold sweepBallCurrent
    simp only [indicator_of_notMem (show x ∉ euclideanBall c R from hx), smul_zero, add_zero]

private theorem round_sweepHomotopy_add_smul (hd : 2 ≤ d) {c : Vec d} {R : ℝ}
    (hR : 0 < R) {F G : Vec d → Vec d} (hF : VecMemLp (2 * d : ℕ) (euclideanBall c R) F)
    (hG : VecMemLp (2 * d : ℕ) (euclideanBall c R) G) (a : ℝ) :
    let θ := scaledRoundDensity c R (NewtonGreen.radialMollifier (d := d) (1 / 8))
    roundHomotopy c R θ (F + a • G) =
      fun x => roundHomotopy c R θ F x + a • roundHomotopy c R θ G x := by
  intro θ
  funext x
  by_cases hx : x ∈ euclideanBall c R
  · ext i j
    exact integral_skew_add_smul (roundHomotopyKernel θ x)
      (fun i j => (integrable_sweepHomotopyKernel_mul hd hR hx (hF j) i).2)
      (fun i j => (integrable_sweepHomotopyKernel_mul hd hR hx (hG j) i).2) a i j
  · obtain ⟨hm, hc, hS, h1⟩ := sweep_radialDensity_spec d
    have hS' : tsupport (NewtonGreen.radialMollifier (d := d) (1 / 8)) ⊆ euclideanBall 0 1 :=
      hS.trans (euclideanBall_mono (by norm_num) (by norm_num))
    have hθs := (scaledRoundDensity_properties c hR hm hc hS' h1).2.2.1
    have hθ₀ : ∀ y ∉ euclideanBall c R, θ y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport (fun h => hy (hθs h))
    simp only [roundHomotopy_eq_zero_of_notMem_ball hR hθ₀ hx, smul_zero, add_zero]

/-- The selected one-label responses obey clause (iv)'s linear law. -/
theorem sweepLabel_add_smul (hd : 2 ≤ d) {Bs : Set (LBall d)}
    (hGeom : AttachedClauseI (varthetaD d) Bs) {B : LBall d} (hB : B ∈ Bs) (hb : 0 < B.radius)
    {F G : Vec d → Vec d} (hFm : Measurable F) (hGm : Measurable G)
    (hF : VecMemLp (2 * d : ℕ) (sweepBall n B.toLabel) F)
    (hG : VecMemLp (2 * d : ℕ) (sweepBall n B.toLabel) G)
    (hFs : IsDivFreeOn (sweepBall n B.toLabel) F) (hGs : IsDivFreeOn (sweepBall n B.toLabel) G)
    (a : ℝ) :
    let A := higherUnion Bs B.label.generation
    let H := sweepLabelCurrent n B.toLabel A
    let Q := sweepLabelPotential n B.toLabel A
    (H (F + a • G) =ᵐ[volume] (fun x => H F x + a • H G x)) ∧
      Q (F + a • G) = fun x => Q F x + a • Q G x := by
  intro A H Q
  obtain ⟨_, _, hBall⟩ := exists_sweep_label_correction hd
  obtain ⟨hR, hU, h⟩ := hBall n Bs hGeom B hB hb
  let R := sweepRadius n B.toLabel
  let U := euclideanBall B.center R
  let Ω := U ∩ A
  let Z := sweepCenters Ω ∩ U
  have hUm := measurableSet_euclideanBall B.center R
  have hA : IsOpen A := by
    apply isOpen_iUnion
    intro β
    apply isOpen_iUnion
    intro _
    exact isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const
  have hΩm : MeasurableSet Ω := hUm.inter hA.measurableSet
  have hZm : MeasurableSet Z := (isClosed_sweepCenters Ω).measurableSet.inter hUm
  have hH : H (F + a • G) =ᵐ[volume] (fun x => H F x + a • H G x) :=
    sweepBallCurrent_add_smul hd hb hR hΩm hZm inter_subset_right hFm hGm
      (hU ▸ hF) (hU ▸ hG) (hU ▸ hFs) (hU ▸ hGs) a
  refine ⟨hH, ?_⟩
  have hLF : VecMemLp (2 * d : ℕ) U (H F) :=
    fun i => ((h hFm hF hFs).1 i).mono_measure (Measure.restrict_mono_set _ (subset_univ _))
  have hLG : VecMemLp (2 * d : ℕ) U (H G) :=
    fun i => ((h hGm hG hGs).1 i).mono_measure (Measure.restrict_mono_set _ (subset_univ _))
  let θ := scaledRoundDensity B.center R (NewtonGreen.radialMollifier (d := d) (1 / 8))
  have he : roundHomotopy B.center R θ (H (F + a • G)) =
      roundHomotopy B.center R θ (H F + a • H G) := by
    funext x
    ext i j
    unfold roundHomotopy
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hH] with y hy
    rw [hy]
    rfl
  change roundHomotopy B.center R θ (H (F + a • G)) = _
  rw [he]
  exact round_sweepHomotopy_add_smul hd (hb.trans hR) hLF hLG a

end IsotropicDrift.Foundations.SweepCore
