/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.InwardDensity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Filter.Finite

/-!
# Density on domains cut out by transverse faces

At the corners in Section 4 of an earlier version, all incident face gradients
have positive pairing with a common direction. Inactive constraints stay
strict in a neighborhood. This gives the local inward translations used for
Sobolev density.
-/

public section

open PDE Set Metric Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {ι : Type*} [Finite ι]

private theorem line_lt_of_directional_deriv_pos
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {y e : Vec d} {t : ℝ} (ht : 0 < t)
    (hpos : ∀ s ∈ Icc 0 t, 0 < fderiv ℝ g (y + s • e) e) :
    g y < g (y + t • e) := by
  let k : ℝ → ℝ := fun s => g (y + s • e)
  have hc : Continuous k := hg.continuous.comp (by fun_prop)
  have hd (s : ℝ) : HasDerivAt k (fderiv ℝ g (y + s • e) e) s := by
    have hl : HasDerivAt (fun z : ℝ => y + z • e) e s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const e).const_add y
    exact ((hg.differentiable one_ne_zero (y + s • e)).hasFDerivAt.comp_hasDerivAt s hl)
  have hm : StrictMonoOn k (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hc.continuousOn fun s hs => ?_
    rw [(hd s).deriv]
    exact hpos s (interior_subset hs)
  have := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  simpa only [k, zero_smul, add_zero] using this

private theorem inward_translation_at_transverse_point
    {g : ι → Vec d → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i))
    {x e : Vec d} (hx : ∀ i, 0 ≤ g i x) (he : ∀ i, g i x = 0 → 0 < fderiv ℝ (g i) x e) :
    ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧ ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ {z | ∀ i, 0 ≤ g i z} ∩ V, ∀ t : ℝ, 0 < t → t < r →
        ∀ i, 0 < g i (y + t • e) := by
  classical
  let W (i : ι) : Set (Vec d) :=
    if g i x = 0 then {y | 0 < fderiv ℝ (g i) y e} else {y | 0 < g i y}
  have hWo (i : ι) : IsOpen (W i) := by
    dsimp only [W]
    split
    · exact isOpen_lt continuous_const (((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    · exact isOpen_lt continuous_const (hg i).continuous
  have hxW (i : ι) : x ∈ W i := by
    dsimp only [W]
    split
    · rename_i h
      exact he i h
    · rename_i h
      exact lt_of_le_of_ne (hx i) (Ne.symm h)
  have hWo' : IsOpen (⋂ i, W i) := isOpen_iInter_of_finite hWo
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hWo' x (mem_iInter.mpr hxW)
  have hEn : 0 < ‖e‖ + 1 := by positivity
  refine ⟨ball x (δ / 2), isOpen_ball, mem_ball_self (by positivity),
    (δ / 2) / (‖e‖ + 1), div_pos (by positivity) hEn, ?_⟩
  intro y hy t ht ht' i
  have hinside (s : ℝ) (hs : s ∈ Icc 0 t) : y + s • e ∈ W i := by
    apply mem_iInter.mp (hδW _) i
    rw [mem_ball]
    have hyδ : dist y x < δ / 2 := hy.2
    have hstep : dist (y + s • e) y = s * ‖e‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    have hsmall := (lt_div_iff₀ hEn).mp ht'
    calc
      dist (y + s • e) x ≤ dist (y + s • e) y + dist y x := dist_triangle _ _ _
      _ = s * ‖e‖ + dist y x := by rw [hstep]
      _ < δ := by
        linarith only [mul_le_mul_of_nonneg_right hs.2 (norm_nonneg e), hsmall, hyδ, ht]
  by_cases hz : g i x = 0
  · have hpos (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < fderiv ℝ (g i) (y + s • e) e := by
      simpa only [W, ite_eq_left hz, mem_ofPred_eq] using hinside s hs
    exact (hy.1 i).trans_lt (line_lt_of_directional_deriv_pos (hg i) ht hpos)
  · simpa only [W, ite_eq_right hz, mem_ofPred_eq] using hinside t (right_mem_Icc.mpr ht.le)

omit [Finite ι] in
private theorem nonneg_of_mem_closure_strict_faces
    {g : ι → Vec d → ℝ} (hg : ∀ i, Continuous (g i)) {x : Vec d}
    (hx : x ∈ closure {y | ∀ i, 0 < g i y}) (i : ι) : 0 ≤ g i x :=
  closure_minimal (fun _ hy => (hy i).le) (isClosed_le continuous_const (hg i)) hx

/-- A finite intersection of strict C¹ inequalities admits local inward
translations whenever the active face gradients have a common positive direction. -/
theorem local_inward_translation_of_transverse_faces
    {g : ι → Vec d → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hdir : ∀ x ∈ closure {y | ∀ i, 0 < g i y}, ∃ e : Vec d,
      ∀ i, g i x = 0 → 0 < fderiv ℝ (g i) x e) :
    ∀ x ∈ closure {y | ∀ i, 0 < g i y}, ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧
      ∃ (e : Vec d) (r : ℝ), 0 < r ∧
        ∀ y ∈ closure {z | ∀ i, 0 < g i z} ∩ V, ∀ t : ℝ, 0 < t → t < r →
          ∀ i, 0 < g i (y + t • e) := by
  intro x hx
  have hnon {y : Vec d} (hy : y ∈ closure {z | ∀ i, 0 < g i z}) :=
    nonneg_of_mem_closure_strict_faces (fun i => (hg i).continuous) hy
  obtain ⟨e, he⟩ := hdir x hx
  obtain ⟨V, hVo, hxV, r, hr, hin⟩ := inward_translation_at_transverse_point hg (hnon hx) he
  exact ⟨V, hVo, hxV, e, r, hr, fun y hy => hin y ⟨hnon hy.1, hy.2⟩⟩

/-- Replacing strict wall inequalities by weak ones gives the closure when
all weakly feasible points admit a common strictly inward direction. -/
theorem closure_strict_faces_eq_of_transverse_faces
    {g : ι → Vec d → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hdir : ∀ x, (∀ i, 0 ≤ g i x) → ∃ e : Vec d,
      ∀ i, g i x = 0 → 0 < fderiv ℝ (g i) x e) :
    closure {x | ∀ i, 0 < g i x} = {x | ∀ i, 0 ≤ g i x} := by
  apply Subset.antisymm (fun _ hx => nonneg_of_mem_closure_strict_faces
    (fun i => (hg i).continuous) hx)
  intro x hx
  obtain ⟨e, he⟩ := hdir x hx
  obtain ⟨V, _, hxV, r, hr, hin⟩ := inward_translation_at_transverse_point hg hx he
  have ht : Tendsto (fun t : ℝ => x + t • e) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • e) := by fun_prop
    have hh : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 (x + (0 : ℝ) • e)) :=
      hc.continuousAt
    rw [zero_smul, add_zero] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • e ∈ {y | ∀ i, 0 < g i y} := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0),
      nhdsWithin_le_nhds (eventually_lt_nhds hr)] with t ht ht'
    exact hin x ⟨hx, hxV⟩ t ht ht'
  exact mem_closure_of_tendsto ht hev

/-- Smooth Sobolev density for a bounded domain defined by finitely many C¹
inequalities with a common inward direction at each corner. -/
theorem approxW1p_of_transverse_faces {g : ι → Vec d → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hb : Bornology.IsBounded {x | ∀ i, 0 < g i x})
    (hdir : ∀ x ∈ closure {y | ∀ i, 0 < g i y}, ∃ e : Vec d,
      ∀ i, g i x = 0 → 0 < fderiv ℝ (g i) x e)
    {p : ℝ} (hp : 1 ≤ p) (u : W1pFunction {x | ∀ i, 0 < g i x} (ENNReal.ofReal p)) :
    TraceLane.ApproxW1p {x | ∀ i, 0 < g i x} p u := by
  have heq : {x | ∀ i, 0 < g i x} = ⋂ i, {x | 0 < g i x} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
  have ho : IsOpen {x | ∀ i, 0 < g i x} := by
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hg i).continuous
  exact approxW1p_of_local_inward_translation ho hb
    (local_inward_translation_of_transverse_faces hg hdir) hp u

/-- Transversality on a bounded family of closed domains persists near a
reference parameter. It suffices to check the active walls of the reference. -/
theorem eventually_transverse_faces {α : Type*} [TopologicalSpace α] {a₀ : α}
    {g : α → ι → Vec d → ℝ} {L : Set (Vec d)} (hL : IsCompact L)
    (hg : ∀ i, Continuous fun z : α × Vec d => g z.1 i z.2)
    (hg' : ∀ i e, Continuous fun z : α × Vec d => fderiv ℝ (g z.1 i) z.2 e)
    (hdir : ∀ x ∈ L, (∀ i, 0 ≤ g a₀ i x) → ∃ e : Vec d,
      ∀ i, g a₀ i x = 0 → 0 < fderiv ℝ (g a₀ i) x e) :
    ∀ᶠ a in 𝓝 a₀, ∀ x ∈ L, (∀ i, 0 ≤ g a i x) → ∃ e : Vec d,
      ∀ i, g a i x = 0 → 0 < fderiv ℝ (g a i) x e := by
  classical
  apply hL.eventually_forall_of_forall_eventually
  intro x hx
  by_cases hf : ∀ i, 0 ≤ g a₀ i x
  · obtain ⟨e, he⟩ := hdir x hx hf
    have hnear : ∀ᶠ z : α × Vec d in 𝓝 (a₀, x), ∀ i,
        0 < g z.1 i z.2 ∨ 0 < fderiv ℝ (g z.1 i) z.2 e := by
      refine eventually_all.2 fun i => ?_
      rcases (hf i).eq_or_lt with hi | hi
      · exact ((hg' i e).continuousAt.eventually (eventually_gt_nhds (he i hi.symm))).mono
          fun _ h => Or.inr h
      · exact ((hg i).continuousAt.eventually (eventually_gt_nhds hi)).mono fun _ h => Or.inl h
    exact hnear.mono fun _ h _ => ⟨e, fun i hi => (h i).resolve_left (by rw [hi]; exact lt_irrefl _)⟩
  · push Not at hf
    obtain ⟨i, hi⟩ := hf
    exact ((hg i).continuousAt.eventually (eventually_lt_nhds hi)).mono fun _ h hh =>
      (h.not_ge (hh i)).elim

end IsotropicDrift.Foundations.Neumann
