/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.BorelEnumeration
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Measurable label coordinates for locally finite configurations

The counts from Section 8 give an enumeration without
repetitions by splitting the centers into disjoint bounded shells.
-/

public section

open MeasureTheory Set
open scoped ENat

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d : ℕ}

private theorem measurable_label_tuple :
    Measurable (Label.toTuple (d := d)) := by
  apply Measurable.of_comap_le
  exact le_rfl

/-- The center is a Borel coordinate of a label. -/
theorem measurable_label_center : Measurable (Label.center (d := d)) :=
  measurable_fst.comp measurable_label_tuple

/-- The radius is a Borel coordinate of a label. -/
theorem measurable_label_radius : Measurable (Label.radius (d := d)) :=
  measurable_fst.comp (measurable_snd.comp measurable_label_tuple)

/-- The generation is a Borel coordinate of a label. -/
theorem measurable_label_generation : Measurable (Label.generation (d := d)) :=
  measurable_snd.comp (measurable_snd.comp measurable_label_tuple)

/-- Counts on the ball σ-algebra measurably enumerate any configuration
whose center restrictions are finite. The same enumeration works for
unbounded configurations since the center shells are disjoint. -/
theorem exists_measurable_label_enumeration {A : Type*} [MeasurableSpace A]
    (Bs : A → Set (Label d)) (hBs : Measurable[inferInstance, ballsSigma] Bs)
    (hFin : ∀ a (D : Set (Vec d)), Bornology.IsBounded D → {β ∈ Bs a | β.center ∈ D}.Finite) :
    ∃ (B : (ℕ × ℕ) → A → Label d) (valid : (ℕ × ℕ) → Set A),
      (∀ k, Measurable (B k)) ∧ (∀ k, MeasurableSet (valid k)) ∧
      (∀ a, Bs a = {b | ∃ k, a ∈ valid k ∧ B k a = b}) ∧
      (∀ a i j, a ∈ valid i → a ∈ valid j → B i a = B j a → i = j) := by
  let shell (m : ℕ) : Set (Label d) := {β | ‖β.center‖ ∈ Ico (m : ℝ) (m + 1)}
  have hShellm (m : ℕ) : MeasurableSet (shell m) :=
    measurable_label_center.norm measurableSet_Ico
  let D (m : ℕ) : Set (Vec d) := {x | ‖x‖ ∈ Ico (m : ℝ) (m + 1)}
  have hD (m : ℕ) : Bornology.IsBounded (D m) :=
    Metric.isBounded_closedBall.subset (fun x hx =>
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (show ‖x‖ <
          (m : ℝ) + 1 from hx.2).le))
  obtain ⟨e, he⟩ := exists_label_real_encoding d
  let : Nonempty (Label d) := ⟨⟨0, 0, 0⟩⟩
  have hh (m : ℕ) := exists_measurable_finite_enumeration he (fun a => Bs a ∩ shell m)
    (fun a => hFin a (D m) (hD m)) (by
      intro E hE
      have h := (measurable_ball_count ((hShellm m).inter hE)).comp hBs
      simpa only [inter_assoc, Function.comp_def] using h)
  choose labels active hm hv hs hinj using hh
  refine ⟨fun k => labels k.1 k.2, fun k => active k.1 k.2, fun k => hm k.1 k.2,
    fun k => hv k.1 k.2, ?_, ?_⟩
  · intro a
    ext b
    constructor
    · intro hb
      let m := ⌊‖b.center‖⌋₊
      have h₀ : (m : ℝ) ≤ ‖b.center‖ := Nat.floor_le (norm_nonneg _)
      have h₁ : ‖b.center‖ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h : b ∈ Bs a ∩ shell m := ⟨hb, h₀, h₁⟩
      rw [hs m a] at h
      obtain ⟨k, hk, hbk⟩ := h
      exact ⟨(m, k), hk, hbk⟩
    · rintro ⟨⟨m, k⟩, hk, hbk⟩
      have h : b ∈ Bs a ∩ shell m := by
        rw [hs m a]
        exact ⟨k, hk, hbk⟩
      exact h.1
  · rintro a ⟨m, i⟩ ⟨l, j⟩ hi hj heq
    have hm' : labels m i a ∈ Bs a ∩ shell m := by
      rw [hs m a]
      exact ⟨i, hi, rfl⟩
    have hl' : labels m i a ∈ Bs a ∩ shell l := by
      rw [hs l a]
      exact ⟨j, hj, heq.symm⟩
    have hml : m = l := by
      apply le_antisymm
      · have ht : (m : ℝ) < (l : ℝ) + 1 := hm'.2.1.trans_lt hl'.2.2
        have hNat : m < l + 1 := by exact_mod_cast ht
        omega
      · have ht : (l : ℝ) < (m : ℝ) + 1 := hl'.2.1.trans_lt hm'.2.2
        have hNat : l < m + 1 := by exact_mod_cast ht
        omega
    subst l
    exact congrArg (Prod.mk m) (hinj m a i j hi hj heq)

end IsotropicDrift.Foundations.SweepCore
