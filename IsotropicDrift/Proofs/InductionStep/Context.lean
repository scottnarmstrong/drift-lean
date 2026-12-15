/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Harnack.Standing

/-!
# Facts about the parameters under the construction prefix (Appendix A)

Deterministic statements about the parameters hold under the prefix of the run statements; the
shell constant exceeds any threshold fixed before it; and the kit satisfies its specification
together with the standing conditions of Section 8.
-/

public section

open Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A `ForParameters` statement holds under the construction prefix. -/
theorem forConstructionsK_of_forParameters {Q : ConstructionParams d → Prop}
    (h : ForParameters Q) : ForConstructionsK fun p _ _ _ _ _ => Q p := by
  intro κ
  unfold ForParameters EventuallyDim EventuallyScales at h
  unfold EventuallyDim EventuallyScales
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro S hS Lam hL1 hL2 Ω _ P _ a bs _ _ _ _ _ kit _
  exact h S hS Lam hL1 hL2

/-- The shell constant of the construction exceeds a threshold chosen before it
(Section 13). -/
theorem forConstructionsK_cShell_ge (cS : ℝ) :
    ForConstructionsK (d := d) fun p _ _ _ _ _ => cS ≤ p.K.cShell := by
  intro κ
  unfold EventuallyDim EventuallyScales
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop cS] with cShell hc
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  intro K _ _ _ hK _ E _ _ _ α _ _
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  intro S _ Lam _ _ Ω _ P _ a bs _ _ _ _ _ kit _
  exact hK ▸ hc

/-- The kit satisfies its specification for constants `κ` whose standing conditions hold at the
parameters of the construction. -/
theorem forConstructionsK_standing (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ _ _ =>
      ∃ κ : KitConstants d, KitSpec κ p kit ∧ κ.Standing p := by
  intro κ
  have h := harnack_kit_standing hd κ
  unfold ForHierarchyScales EventuallyDim EventuallyScales at h
  unfold EventuallyDim EventuallyScales
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  filter_upwards [h] with _ h
  filter_upwards [h] with η h
  intro S hS Lam _ _ Ω _ P _ a bs _ _ _ _ _ kit hkit
  exact ⟨κ, hkit, h S hS E η Lam⟩

end IsotropicDrift.Construction

end
