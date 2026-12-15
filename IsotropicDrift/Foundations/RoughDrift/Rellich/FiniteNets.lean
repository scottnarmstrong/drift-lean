/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Finite nets of equicontinuous functions

Metric ingredients for Rellich compactness.
-/

public section

open Set

namespace IsotropicDrift.Foundations.RoughDrift.Rellich

/-- A uniformly bounded family with a common Lipschitz bound is totally bounded
on a compact domain. -/
theorem totallyBounded_range_of_lipschitz {ι X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {f : ι → BoundedContinuousFunction X ℝ} {C : ℝ}
    (hvalue : ∀ i x, ‖f i x‖ ≤ C)
    (hdist : ∀ i x y, dist (f i x) (f i y) ≤ C * dist x y) :
    TotallyBounded (range f) := by
  refine (BoundedContinuousFunction.arzela_ascoli (Icc (-C) C) isCompact_Icc _ ?_ ?_)
    |>.totallyBounded.subset subset_closure
  · rintro _ x ⟨i, rfl⟩
    exact abs_le.mp (hvalue i x)
  · refine Metric.equicontinuous_of_continuity_modulus (fun r => C * r) ?_ _ ?_
    · have h : Continuous (fun x : ℝ => C * x) := continuous_const.mul continuous_id
      simpa only [mul_zero] using h.tendsto 0
    · rintro x y ⟨_, i, rfl⟩
      exact hdist i x y

/-- A finite net for the approximating data gives a finite net for the original
family when distances are controlled up to an additive error. -/
theorem exists_finite_cover_of_dist_le {ι X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : ι → X} {g : ι → Y} (hg : TotallyBounded (range g))
    {ε e C : ℝ} (he : e < ε) (hC : 0 ≤ C)
    (hdist : ∀ i j, dist (f i) (f j) ≤ e + C * dist (g i) (g j)) :
    ∃ t : Set X, t.Finite ∧ range f ⊆ ⋃ y ∈ t, Metric.ball y ε := by
  classical
  let δ := (ε - e) / (C + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr he) (by linarith)
  obtain ⟨s, hsub, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hg δ hδ
  let idx : s → ι := fun x => Classical.choose (hsub x.property)
  have hidx (x : s) : g (idx x) = x := Classical.choose_spec (hsub x.property)
  let _ := hfin.fintype
  refine ⟨range (f ∘ idx), finite_range _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨x, hx, hix⟩ := mem_iUnion₂.mp (hcover (mem_range_self i))
  let j : s := ⟨x, hx⟩
  refine mem_iUnion₂.mpr ⟨f (idx j), mem_range_self j, ?_⟩
  have hxle : dist (g i) (g (idx ⟨x, hx⟩)) ≤ δ := by
    rw [hidx]
    exact (Metric.mem_ball.mp hix).le
  have hδeq : (C + 1) * δ = ε - e := by
    dsimp [δ]
    field_simp
  have hh := (hdist i (idx ⟨x, hx⟩)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hxle hC) e)
  exact Metric.mem_ball.mpr (by linarith)

end IsotropicDrift.Foundations.RoughDrift.Rellich
