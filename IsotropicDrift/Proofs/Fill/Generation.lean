/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Label
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Composition by generation

All contributions of one generation use its incoming field. The same
composition applies to scalar and vector fields, and the pointwise
formulas reduce to a single update on each sampling ball.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {E : Type*} [AddCommGroup E]

/-- One simultaneous generation of updates, expressed as a sum of changes. -/
@[expose] noncomputable def fillGeneration (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) (j : ℕ) (w : Vec d → E) : Vec d → E :=
  fun x => w x + ∑ β ∈ I.filter (fun β => β.generation = j), (step β w x - w x)

/-- Apply the generations strictly below `j`, in increasing order. -/
@[expose] noncomputable def fillThrough (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) : ℕ → (Vec d → E) → Vec d → E
  | 0, w => w
  | j + 1, w => fillGeneration I step j (fillThrough I step j w)

theorem fillGeneration_eq_self (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) (j : ℕ) (w : Vec d → E) (x : Vec d)
    (h : ∀ β ∈ I, β.generation = j → step β w x = w x) :
    fillGeneration I step j w x = w x := by
  rw [fillGeneration, Finset.sum_eq_zero, add_zero]
  intro β hβ
  obtain ⟨hI, hj⟩ := Finset.mem_filter.mp hβ
  rw [h β hI hj, sub_self]

theorem fillGeneration_eq_step (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) (j : ℕ) (w : Vec d → E) (x : Vec d)
    (β : Label d) (hβ : β ∈ I) (hj : β.generation = j)
    (h : ∀ β' ∈ I, β'.generation = j → β' ≠ β → step β' w x = w x) :
    fillGeneration I step j w x = step β w x := by
  classical
  rw [fillGeneration, Finset.sum_eq_single β, add_sub_cancel]
  · intro β' hb hne
    obtain ⟨hI, hj'⟩ := Finset.mem_filter.mp hb
    rw [h β' hI hj' hne, sub_self]
  · exact fun he => (he (Finset.mem_filter.mpr ⟨hβ, hj⟩)).elim

/-- If no sampling ball in a generation contains the point, the generation
leaves its value unchanged. -/
theorem fillGeneration_eq_self_off_samples (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) (B : Label d → Set (Vec d))
    (hstep : ∀ β ∈ I, ∀ w x, x ∉ B β → step β w x = w x)
    (j : ℕ) (w : Vec d → E) (x : Vec d)
    (hx : ∀ β ∈ I, β.generation = j → x ∉ B β) :
    fillGeneration I step j w x = w x :=
  fillGeneration_eq_self I step j w x fun β hβ hj => hstep β hβ w x (hx β hβ hj)

/-- On a sampling ball each generation agrees with its single local step. -/
theorem fillGeneration_eq_step_on_sample (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) (B : Label d → Set (Vec d))
    (hstep : ∀ β ∈ I, ∀ w x, x ∉ B β → step β w x = w x)
    (hdisj : ∀ β ∈ I, ∀ β' ∈ I, β ≠ β' → β.generation = β'.generation → Disjoint (B β) (B β'))
    (w : Vec d → E) (β : Label d) (hβ : β ∈ I) {x : Vec d} (hx : x ∈ B β) :
    fillGeneration I step β.generation w x = step β w x := by
  apply fillGeneration_eq_step I step _ w x β hβ rfl
  intro β' hβ' hj' hne
  exact hstep β' hβ' w x fun hx' => Set.disjoint_left.mp
    (hdisj β' hβ' β hβ hne hj') hx' hx

/-- The composed update agrees with its input off the union of the update sets. -/
theorem fillThrough_eq_self_off_samples (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) (B : Label d → Set (Vec d))
    (hstep : ∀ β ∈ I, ∀ w x, x ∉ B β → step β w x = w x)
    (j : ℕ) (w : Vec d → E) (x : Vec d) (hx : ∀ β ∈ I, x ∉ B β) :
    fillThrough I step j w x = w x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [fillThrough, fillGeneration_eq_self_off_samples I step B hstep
      j _ x (fun β hβ _ => hx β hβ), ih]

/-- Earlier generations are unaffected by adding labels from later generations. -/
theorem fillThrough_congr (I J : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) (j : ℕ) (w : Vec d → E)
    (h : ∀ i < j, I.filter (fun β => β.generation = i) = J.filter (fun β => β.generation = i)) :
    fillThrough I step j w = fillThrough J step j w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hprev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    funext x
    rw [fillThrough, fillThrough, hprev, fillGeneration, fillGeneration, h j (Nat.lt_succ_self j)]

end IsotropicDrift.Construction

end
