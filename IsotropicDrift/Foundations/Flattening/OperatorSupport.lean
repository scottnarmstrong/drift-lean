/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.OperatorAssembly

/-!
# Locality of the flattening operators

A measurable testing region that contains every ball it meets is
preserved by both operators. The gradient operator also vanishes
on the union of all cores.
-/

public section

open Filter MeasureTheory Set PDE
open scoped BigOperators

namespace IsotropicDrift.Foundations.Flattening

/-- Vanishing almost everywhere off a set, with respect to an ambient measure. -/
@[expose] def VanishesOff {X F : Type*} [MeasurableSpace X] [Zero F]
    (μ : Measure X) (E : Set X) (f : X → F) : Prop :=
  ∀ᵐ x ∂μ, x ∉ E → f x = 0

theorem vanishesOff_indicator {X F : Type*} [MeasurableSpace X] [Zero F]
    {μ : Measure X} {E : Set X} {f g : X → F}
    (h : g =ᵐ[μ] E.indicator f) : VanishesOff μ E g :=
  h.mono fun _ hx nh => hx.trans (indicator_of_notMem nh _)

theorem indicator_eq_self_ae_of_vanishesOff {X F : Type*} [MeasurableSpace X] [Zero F]
    {μ : Measure X} {E : Set X} {f : X → F} (h : VanishesOff μ E f) :
    E.indicator f =ᵐ[μ] f := by
  filter_upwards [h] with x hx
  by_cases hE : x ∈ E
  · exact indicator_of_mem hE _
  · rw [indicator_of_notMem hE, hx hE]

/-- For a supported second entry, restricting the first entry does not affect the pairing. -/
theorem inner_eq_inner_indicator_of_vanishesOff {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure X} {E : Set X}
    {q qE Y : Lp F 2 μ}
    (hqE : ⇑qE =ᵐ[μ] E.indicator ⇑q) (hY : VanishesOff μ E ⇑Y) :
    inner ℝ q Y = inner ℝ qE Y :=
  (inner_indicatorL2 hqE (indicator_eq_self_ae_of_vanishesOff hY).symm).symm

namespace SamplingFamily

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ}
variable [Fintype ι] (A : SamplingFamily d ι Ω C₁)

/-- A testing set contains each sampling ball it meets. -/
@[expose] def ContainsMeetingBalls (E : Set (Vec d)) : Prop :=
  ∀ i, (E ∩ A.ball i).Nonempty → A.ball i ⊆ E

private theorem localOperators_vanishOff {E : Set (Vec d)} (hE : A.ContainsMeetingBalls E)
    (i : ι) {Y : Vec d → Vec d} (hY : VanishesOff (volumeOn Ω) E Y) :
    ∀ᵐ x ∂volumeOn Ω, x ∉ E → A.localGradient i Y x = 0 ∧ A.localValue i Y x = 0 := by
  by_cases h : (E ∩ A.ball i).Nonempty
  · exact ae_of_all _ fun x hx => A.localOperators_eq_zero_off_ball i Y (fun hL => hx (hE i h hL))
  · have h0 : Y =ᵐ[volumeOn (A.ball i)] 0 := by
      have ht := ae_mono (Measure.restrict_mono_set volume (A.ball_subset i)) hY
      filter_upwards [ht, ae_restrict_mem (measurableSet_euclideanBall (A.center i) (A.radius i))]
        with x hx hxL
      exact hx fun he => h ⟨x, he, hxL⟩
    exact (A.localOperators_eq_zero_of_input_eq_zero i Y h0).mono fun _ hx _ => hx

/-- The gradient and value operators both preserve a testing region. -/
theorem operators_vanishOff {E : Set (Vec d)} (hE : A.ContainsMeetingBalls E)
    {Y : Vec d → Vec d} (hY : VanishesOff (volumeOn Ω) E Y) :
    VanishesOff (volumeOn Ω) E (A.gradientOperator Y) ∧
      VanishesOff (volumeOn Ω) E (A.valueOperator Y) := by
  have hlocal := ae_all_iff.mpr (fun i => A.localOperators_vanishOff hE i hY)
  constructor
  · filter_upwards [hY, hlocal] with x hx hl hxE
    rw [← A.add_sum_localGradient, hx hxE, zero_add]
    exact Finset.sum_eq_zero fun i _ => (hl i hxE).1
  · filter_upwards [hlocal] with x hl hxE
    change ∑ i, A.localValue i Y x = 0
    exact Finset.sum_eq_zero fun i _ => (hl i hxE).2

theorem coreUnion_measurable : MeasurableSet A.coreUnion :=
  MeasurableSet.iUnion A.core_measurable

end SamplingFamily

end IsotropicDrift.Foundations.Flattening
