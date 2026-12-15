/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.ComponentSweep
import IsotropicDrift.Foundations.SweepCore.Solenoidal

/-!
# Admissibility of intermediate fields

Each residual of the finite sweep in Section 8 remains measurable,
in the required Lebesgue space, and solenoidal on the observation domain.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ}

/-- The residual field at any checked generation has the regularity
and weak divergence used in the next solve of Section 8. -/
theorem sweepIterate_residual_spec (hd : 2 ≤ d) {Us Vs : Set (Label d)}
    (hU : IsHierarchy (n + 1) Us) (hUV : ballsSet Us ⊆ ballsSet Vs)
    (hGeom : AttachedClauseI (varthetaD d) (nominalList Us))
    (hContain : ∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs)
    (hSep : ∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
      Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius)))
    {c : Vec d} {R : ℝ} {J₀ : Vec d → Vec d} {VA : Set (Vec d)}
    (hAct : IsActiveUnion Us Vs c R J₀ VA) (hBound : Bornology.IsBounded VA)
    (x : Vec d) {V : Set (Vec d)} (hV : MeasurableSet V) (hAV : VA ⊆ V)
    {F : Vec d → Vec d} (hFm : Measurable F) (hF : VecMemLp (2 * d : ℕ) V F)
    (hFs : IsDivFreeOn V F) (m : ℕ) :
    let W := connectedComponentIn (sweepSet n Us VA) x
    let E := fun y => F y - (sweepIterate n Us VA W F m).1 y
    VecMemLp (2 * d : ℕ) V E ∧ IsDivFreeOn V E := by
  intro W E
  let P : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)
  have hp : 1 ≤ P := by dsimp [P]; exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hd₀ : 0 < d := by omega
  obtain ⟨_, _, hStage⟩ := exists_component_stage hd
  dsimp only [E]
  clear E
  induction m with
  | zero =>
    change VecMemLp P V (fun y => F y - 0) ∧ IsDivFreeOn V (fun y => F y - 0)
    simp only [sub_zero]
    exact ⟨hF, hFs⟩
  | succ m ih =>
    let S := (sweepIterate n Us VA W F m).1
    let Fm := fun y => F y - S y
    let j := 8 + (m + 1)
    have hm := hFm.sub (measurable_sweepIterate_current hd₀ hU hBound (W := W) hFm m)
    obtain ⟨_, hG, hGs, _⟩ := hStage n Us Vs hU hUV hGeom hContain hSep hAct hBound x j
      (by omega) hV hAV hm ih.1 ih.2
    let H := sweepStageCurrent n j Us VA W Fm
    have he : (fun y => F y - (sweepIterate n Us VA W F (m + 1)).1 y) = fun y => Fm y - H y := by
      funext y
      change F y - (S y + H y) = F y - S y - H y
      abel
    rw [he]
    exact ⟨fun i => (ih.1 i).sub ((hG i).mono_measure (Measure.restrict_mono_set _
        (subset_univ _))),
      isDivFreeOn_sub_ambient hp ih.1 hG ih.2 hGs⟩

end IsotropicDrift.Foundations.SweepCore
