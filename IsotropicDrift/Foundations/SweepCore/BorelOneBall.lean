/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.GenerationCorrection
public import IsotropicDrift.Foundations.SweepCore.BorelKernels
public import IsotropicDrift.Foundations.SweepCore.BorelNeumann
import IsotropicDrift.Foundations.SweepCore.BorelOpenGeometry

/-!
# Joint measurability of the one-ball correction

The swept ball and the higher-generation region are allowed to depend
measurably on the data. Then the cutoff, the source split, the Neumann
solve, the segment current and the homotopy of Section 8 are jointly
Borel, which is the claim of Section 8 for a single ball.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {A : Type*} [MeasurableSpace A] {d : ℕ}

private theorem measurable_family_collar {c : A → Vec d} {b R : A → ℝ} (hc : Measurable c)
    (hb : Measurable b) (hR : Measurable R) :
    Measurable (fun q : A × Vec d => sweepCollar (c q.1) (b q.1) (R q.1) q.2) := by
  have hc' : Measurable fun q : A × Vec d => c q.1 := hc.comp measurable_fst
  have hb' : Measurable fun q : A × Vec d => b q.1 := hb.comp measurable_fst
  have hR' : Measurable fun q : A × Vec d => R q.1 := hR.comp measurable_fst
  have hn : Measurable (fun x : Vec d => vecNormSq x) :=
    (continuous_finsetSum Finset.univ fun k _ =>
      (continuous_apply k).mul (continuous_apply k)).measurable
  let r : A × Vec d → ℝ := fun q => b q.1 + (R q.1 - b q.1) / 4
  let s : A × Vec d → ℝ := fun q =>
    (r q + (b q.1 + 3 * (R q.1 - b q.1) / 4)) / 2
  have hr : Measurable r := hb'.add ((hR'.sub hb').div_const _)
  have hs : Measurable s :=
    (hr.add (hb'.add (((hR'.sub hb').const_mul _).div_const _))).div_const _
  have harg : Measurable fun q : A × Vec d =>
      (s q ^ 2 - vecNormSq (q.2 - c q.1)) / (s q ^ 2 - r q ^ 2) :=
    ((hs.pow_const 2).sub (hn.comp (measurable_snd.sub hc'))).div
      ((hs.pow_const 2).sub (hr.pow_const 2))
  exact smoothTransitionProfile.smooth.continuous.measurable.comp harg

private theorem differentiable_collar (c : Vec d) (b R : ℝ) :
    Differentiable ℝ (sweepCollar c b R) := by
  have h : Differentiable ℝ smoothTransitionProfile :=
    smoothTransitionProfile.smooth.differentiable (by simp)
  have hq : Differentiable ℝ (fun x : Vec d => euclideanSqDist x c) :=
    (contDiff_euclideanSqDist_left c).differentiable (by simp)
  exact h.comp (((differentiable_const _).sub hq).mul_const _)

private theorem measurable_family_collarSource {c : A → Vec d} {b R : A → ℝ} (hc : Measurable c)
    (hb : Measurable b) (hR : Measurable R) {F : A × Vec d → Vec d} (hF : Measurable F) :
    Measurable (fun q : A × Vec d => cutoffDivergence (sweepCollar (c q.1) (b q.1) (R q.1))
      (fun y => F (q.1, y)) q.2) := by
  refine Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp hF).mul ?_
  exact measurable_family_fderiv_apply
    (g := fun q : A × Vec d => sweepCollar (c q.1) (b q.1) (R q.1) q.2)
    (measurable_family_collar hc hb hR) (fun a => differentiable_collar (c a) (b a) (R a))
    (basisVec i)

/-- The current on one solve ball (Section 8) has a jointly measurable
representative when its data are jointly measurable. -/
theorem exists_joint_sweepBallCurrent {c : A → Vec d} {b R : A → ℝ} (hc : Measurable c)
    (hb : Measurable b) (hR : Measurable R) {Ω Z : A → Set (Vec d)} (hΩo : ∀ a, IsOpen (Ω a))
    (hΩ : MeasurableSet {q : A × Vec d | q.2 ∈ Ω q.1})
    (hZ : MeasurableSet {q : A × Vec d | q.2 ∈ Z q.1})
    {F : A × Vec d → Vec d} (hF : Measurable F) :
    ∃ H : A × Vec d → Vec d, Measurable H ∧ ∀ a, (fun x => H (a, x)) =ᵐ[volume]
      sweepBallCurrent (c a) (b a) (R a) (Ω a) (Z a) (fun x => F (a, x)) := by
  classical
  have hU : MeasurableSet {q : A × Vec d | q.2 ∈ euclideanBall (c q.1) (R q.1)} :=
    measurableSet_roundBall_family hc hR
  let s : A × Vec d → ℝ := fun q => cutoffDivergence (sweepCollar (c q.1) (b q.1) (R q.1))
    (fun y => F (q.1, y)) q.2
  have hs : Measurable s := measurable_family_collarSource hc hb hR hF
  have hempty : MeasurableSet {a : A | Ω a = ∅} := by
    have he : {a : A | Ω a = ∅} = {a | volume (Ω a) = 0} := by
      ext a
      exact ((hΩo a).measure_eq_zero_iff volume).symm
    rw [he]
    exact measurableSet_eq_fun (measurable_volume_family hΩ) measurable_const
  have hempty' : MeasurableSet {q : A × Vec d | Ω q.1 = ∅} := hempty.preimage measurable_fst
  have hz : Measurable fun q : A × Vec d => sweepCenterDensity (Z q.1) q.2 := by
    have hv : Measurable fun q : A × Vec d => (volume (Z q.1)).toReal⁻¹ :=
      ((measurable_volume_family hZ).ennreal_toReal.inv).comp measurable_fst
    exact hv.indicator hZ
  let g₀ : A × Vec d → ℝ := {q : A × Vec d | q.2 ∈ euclideanBall (c q.1)
      (R q.1) \ Ω q.1}.indicator s
  have hg₀ : Measurable g₀ := hs.indicator (hU.diff hΩ)
  have hI : Measurable fun a => ∫ y in euclideanBall (c a) (R a), g₀ (a, y) :=
    measurable_setIntegral_family hU hg₀
  let g : A × Vec d → ℝ := fun q => if Ω q.1 = ∅ then s q else
    g₀ q - (∫ y in euclideanBall (c q.1) (R q.1), g₀ (q.1, y)) * sweepCenterDensity (Z q.1) q.2
  have hg : Measurable g :=
    Measurable.ite hempty' hs (hg₀.sub ((hI.comp measurable_fst).mul hz))
  have hgEq (a : A) : (fun x => g (a, x)) = sweepBallSource (euclideanBall (c a) (R a)) (Ω a) (Z a)
      (fun x => s (a, x)) := by
    unfold sweepBallSource
    by_cases h : Ω a = ∅
    · rw [ite_eq_left h]
      funext x
      exact ite_eq_left h
    · rw [ite_eq_right h]
      funext x
      exact ite_eq_right h
  obtain ⟨w, hw, hwEq⟩ := exists_joint_sweepNeumannResponse hc hR hg
  let v : A × Vec d → Vec d := fun q => if Ω q.1 = ∅ then 0 else
    bogovskiiCurrent (fun y => sweepCenterDensity (Z q.1) y)
      (fun y => s (q.1, y) - g (q.1, y)) q.2
  have hv : Measurable v :=
    Measurable.ite hempty' measurable_const
      (measurable_family_bogovskiiCurrent (θ := fun q => sweepCenterDensity (Z q.1) q.2)
        (f := fun q => s q - g q) hz (hs.sub hg))
  have hvEq (a : A) : (fun x => v (a, x)) = sweepParentResponse (euclideanBall (c a) (R a)) (Ω a)
      (Z a) (fun x => s (a, x)) := by
    unfold sweepParentResponse
    by_cases h : Ω a = ∅
    · rw [ite_eq_left h]
      funext x
      exact ite_eq_left h
    · rw [ite_eq_right h, ← hgEq a]
      funext x
      exact ite_eq_right h
  let H₀ : A × Vec d → Vec d := fun q =>
    sweepCollar (c q.1) (b q.1) (R q.1) q.2 • F q + w q - v q
  have hH₀ : Measurable H₀ := (((measurable_family_collar hc hb hR).smul hF).add hw).sub hv
  refine ⟨{q : A × Vec d | q.2 ∈ euclideanBall (c q.1) (R q.1)}.indicator H₀,
    hH₀.indicator hU, fun a => ?_⟩
  filter_upwards [hwEq a] with x hx
  have hwx : w (a, x) = sweepBallGradient (c a) (b a) (R a) (Ω a) (Z a) (fun x => F (a, x)) x := by
    rw [hx, hgEq a]
    rfl
  have hvx : v (a, x) = sweepParentResponse (euclideanBall (c a) (R a)) (Ω a) (Z a)
      (cutoffDivergence (sweepCollar (c a) (b a) (R a)) (fun x => F (a, x))) x :=
    congrFun (hvEq a) x
  unfold sweepBallCurrent
  by_cases hxU : x ∈ euclideanBall (c a) (R a)
  · have hq : (a, x) ∈ {q : A × Vec d | q.2 ∈ euclideanBall (c q.1) (R q.1)} := hxU
    rw [indicator_of_mem hq, indicator_of_mem hxU]
    change sweepCollar (c a) (b a) (R a) x • F (a, x) + w (a, x) - v (a, x) = _
    rw [hwx, hvx]
  · have hq : (a, x) ∉ {q : A × Vec d | q.2 ∈ euclideanBall (c q.1) (R q.1)} := hxU
    rw [indicator_of_notMem hq, indicator_of_notMem hxU]

/-- The radius of the sweep ball is a Borel function of the label. -/
theorem measurable_sweepRadius_family (n : ℕ) {β : A → Label d}
    (hr : Measurable fun a => (β a).radius) (hg : Measurable fun a => (β a).generation) :
    Measurable (fun a => sweepRadius n (β a)) := by
  unfold sweepRadius
  exact Measurable.ite (hg (measurableSet_singleton (n + 1))) (hr.const_mul _) (hr.const_mul _)

/-- The one-ball current of Section 8 on a measurably varying label, with a
measurably varying higher-generation region, has a jointly measurable
representative. -/
theorem exists_joint_sweepLabelCurrent (n : ℕ) {β : A → Label d}
    (hc : Measurable fun a => (β a).center) (hr : Measurable fun a => (β a).radius)
    (hg : Measurable fun a => (β a).generation) {S : A → Set (Vec d)} (hS : ∀ a, IsOpen (S a))
    (hSm : MeasurableSet {q : A × Vec d | q.2 ∈ S q.1}) {F : A × Vec d → Vec d}
    (hF : Measurable F) :
    ∃ H : A × Vec d → Vec d, Measurable H ∧ ∀ a, (fun x => H (a, x)) =ᵐ[volume]
      sweepLabelCurrent n (β a) (S a) (fun x => F (a, x)) := by
  have hR := measurable_sweepRadius_family n hr hg
  have hU : MeasurableSet
      {q : A × Vec d | q.2 ∈ euclideanBall (β q.1).center (sweepRadius n (β q.1))} :=
    measurableSet_roundBall_family hc hR
  let Ω (a : A) := euclideanBall (β a).center (sweepRadius n (β a)) ∩ S a
  have hΩo (a : A) : IsOpen (Ω a) := (isOpen_euclideanBall _ _).inter (hS a)
  have hΩ : MeasurableSet {q : A × Vec d | q.2 ∈ Ω q.1} := hU.inter hSm
  have hZ : MeasurableSet {q : A × Vec d | q.2 ∈ sweepCenters (Ω q.1) ∩
      euclideanBall (β q.1).center (sweepRadius n (β q.1))} :=
    (measurableSet_sweepCenters_family hΩo hΩ).inter hU
  exact exists_joint_sweepBallCurrent hc hr hR hΩo hΩ hZ hF

/-- The homotopy potential of Section 8 depends only on the class of the
one-ball current, so a representative gives it everywhere. -/
theorem sweepLabelPotential_eq_of_current (n : ℕ) (β : Label d) (S : Set (Vec d))
    {F H : Vec d → Vec d} (h : H =ᵐ[volume] sweepLabelCurrent n β S F) (x : Vec d) :
    sweepLabelPotential n β S F x =
      Bogovskii.roundHomotopy β.center (sweepRadius n β)
        (Bogovskii.scaledRoundDensity β.center (sweepRadius n β)
          (NewtonGreen.radialMollifier (d := d) (1 / 8))) H x := by
  unfold sweepLabelPotential
  ext i j
  unfold Bogovskii.roundHomotopy
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with y hy
  rw [hy]

/-- The one-ball potential is jointly measurable. -/
theorem measurable_sweepLabelPotential_family (n : ℕ) {β : A → Label d}
    (hc : Measurable fun a => (β a).center) (hr : Measurable fun a => (β a).radius)
    (hg : Measurable fun a => (β a).generation) (S : A → Set (Vec d)) (F : A → Vec d → Vec d)
    {H : A × Vec d → Vec d} (hH : Measurable H)
    (he : ∀ a, (fun x => H (a, x)) =ᵐ[volume] sweepLabelCurrent n (β a) (S a) (F a))
    (i j : Fin d) :
    Measurable (fun q : A × Vec d => sweepLabelPotential n (β q.1) (S q.1) (F q.1) q.2 i j) := by
  have hR := measurable_sweepRadius_family n hr hg
  have h := measurable_family_roundHomotopy hc hR
    (θ := fun q : A × Vec d => Bogovskii.scaledRoundDensity (β q.1).center
      (sweepRadius n (β q.1)) (NewtonGreen.radialMollifier (d := d) (1 / 8)) q.2)
    (measurable_family_roundDensity hc hR) hH i j
  have heq : (fun q : A × Vec d => sweepLabelPotential n (β q.1) (S q.1) (F q.1) q.2 i j) =
      fun q => Bogovskii.roundHomotopy (β q.1).center (sweepRadius n (β q.1))
        (Bogovskii.scaledRoundDensity (β q.1).center (sweepRadius n (β q.1))
          (NewtonGreen.radialMollifier (d := d) (1 / 8))) (fun y => H (q.1, y)) q.2 i j :=
    funext fun q => congrFun (congrFun
      (sweepLabelPotential_eq_of_current n (β q.1) (S q.1) (he q.1) q.2) i) j
  rw [heq]
  exact h

end IsotropicDrift.Foundations.SweepCore

end
