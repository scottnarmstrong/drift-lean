/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gluing.ContinuousTrace
public import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Convex.Measure

/-!
# Two-sided interfaces cut out by a continuous level

These are the two-sided cases of the gluing lemma. Coordinate levels
give flat faces, and levels of the Euclidean squared distance give
spheres of arbitrary centre and positive radius.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Gluing

open PDE

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

/-- The two open sides of a level inside the target, indexed by false for
the superlevel side and true for the sublevel side. -/
@[expose] def levelSide (U : Set (Vec d)) (f : Vec d → ℝ) (c : ℝ) : Bool → Set (Vec d)
  | false => U ∩ {x | c < f x}
  | true => U ∩ {x | f x < c}

/-- Both strict sides are open. -/
theorem isOpen_levelSide (hU : IsOpen U) {f : Vec d → ℝ} (hf : Continuous f) (c : ℝ)
    (b : Bool) : IsOpen (levelSide U f c b) := by
  cases b
  · exact hU.inter (isOpen_Ioi.preimage hf)
  · exact hU.inter (isOpen_Iio.preimage hf)

/-- Both strict sides lie in the target. -/
theorem levelSide_subset (f : Vec d → ℝ) (c : ℝ) (b : Bool) : levelSide U f c b ⊆ U := by
  cases b <;> exact inter_subset_left

/-- The two strict sides are disjoint. -/
theorem pairwise_disjoint_levelSide (f : Vec d → ℝ) (c : ℝ) :
    Pairwise (Disjoint on levelSide U f c) := by
  intro a b hab
  cases a <;> cases b
  · exact (hab rfl).elim
  · refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (lt_asymm (show c < f x from hx.2)) (show f x < c from hy.2)
  · refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (lt_asymm (show f x < c from hx.2)) (show c < f x from hy.2)
  · exact (hab rfl).elim

private theorem level_of_mem_frontier {f : Vec d → ℝ} (hf : Continuous f) {c : ℝ}
    {x : Vec d} (hU : IsOpen U) (hx : x ∈ U) (b : Bool)
    (hb : x ∈ frontier (levelSide U f c b)) : f x = c := by
  have hb' := (isOpen_levelSide hU hf c b).frontier_eq ▸ hb
  cases b
  · have hle : c ≤ f x :=
      (closure_minimal (fun _ hy => hy.2.le) (isClosed_Ici.preimage hf)) hb'.1
    exact le_antisymm (le_of_not_gt fun h => hb'.2 ⟨hx, h⟩) hle
  · have hle : f x ≤ c :=
      (closure_minimal (fun _ hy => hy.2.le) (isClosed_Iic.preimage hf)) hb'.1
    exact le_antisymm hle (le_of_not_gt fun h => hb'.2 ⟨hx, h⟩)

/-- A null level leaves an almost-everywhere partition of the target. -/
theorem volume_sdiff_iUnion_levelSide {f : Vec d → ℝ} {c : ℝ}
    (hn : volume {x | f x = c} = 0) :
    volume (U \ ⋃ b, levelSide U f c b) = 0 := by
  apply measure_mono_null _ hn
  intro x hx
  change f x = c
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hx.2 (mem_iUnion.mpr ⟨true, hx.1, hlt⟩)
  · exact hx.2 (mem_iUnion.mpr ⟨false, hx.1, hgt⟩)

/-- Glue across a level when each side approaches the same lifted boundary
data. The resulting weak gradient agrees with the input on each strict
side. -/
theorem exists_w1p_glued_across_level [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hU : IsOpen U) {f : Vec d → ℝ} (hf : Continuous f) (c : ℝ)
    (u : ∀ b, W1pFunction (levelSide U f c b) p) (lift : W1pFunction U p)
    (ht : ∀ b x, x ∈ U → f x = c →
      Tendsto (fun y => (u b).toFun y - lift.toFun y) (𝓝[levelSide U f c b] x) (𝓝 0)) :
    ∃ z : W1pFunction U p, ∀ b,
      EqOn z.toFun (u b).toFun (levelSide U f c b) ∧
      EqOn z.grad (u b).grad (levelSide U f c b) :=
  exists_w1p_glued_of_frontier_tendsto hp hU (levelSide U f c)
    (isOpen_levelSide hU hf c) (levelSide_subset f c) (pairwise_disjoint_levelSide f c)
    u lift (fun b x hx => ht b x hx.1 (level_of_mem_frontier hf hU hx.1 b hx.2))

/-- Two independently chosen smooth approximations can be glued when
they agree at the interface at every step and converge in their
respective Sobolev norms. For coordinate or spherical levels the
null-interface premise follows from the corresponding volume lemma. -/
theorem exists_w1p_glued_across_level_of_matching_smooth_approx [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hU : IsOpen U) {f : Vec d → ℝ} (hf : Continuous f) (c : ℝ)
    (hnull : volume {x | f x = c} = 0)
    (u : ∀ b, W1pFunction (levelSide U f c b) p) (w : ℕ → Bool → Vec d → ℝ)
    (hsm : ∀ n b, ContDiff ℝ 1 (w n b)) (hcs : ∀ n b, HasCompactSupport (w n b))
    (heq : ∀ n, EqOn (w n true) (w n false) (U ∩ {x | f x = c}))
    (hv : ∀ b, Tendsto (fun n => eLpNorm (fun x => w n b x - (u b).toFun x)
      p (volumeOn (levelSide U f c b))) atTop (𝓝 0))
    (hg : ∀ b j, Tendsto (fun n => eLpNorm
      (fun x => (fderiv ℝ (w n b) x) (basisVec j) - (u b).grad x j)
      p (volumeOn (levelSide U f c b))) atTop (𝓝 0)) :
    ∃ z : W1pFunction U p, ∀ b,
      EqOn z.toFun (u b).toFun (levelSide U f c b) ∧
      EqOn z.grad (u b).grad (levelSide U f c b) := by
  let v := fun n b => W1pFunction.ofContDiff (isOpen_levelSide hU hf c b)
    (hsm n b) (hcs n b) p
  let lift := fun n => W1pFunction.ofContDiff hU (hsm n false) (hcs n false) p
  refine exists_w1p_glued_of_piecewise_approx_of_frontier_tendsto hp hU
    (levelSide U f c) (isOpen_levelSide hU hf c) (levelSide_subset f c)
    (pairwise_disjoint_levelSide f c) (volume_sdiff_iUnion_levelSide hnull) u v lift ?_ hv hg
  intro n b x hx
  have hl := level_of_mem_frontier hf hU hx.1 b hx.2
  have he : w n b x = w n false x := by
    cases b
    · rfl
    · exact heq n ⟨hx.1, hl⟩
  have hc : Continuous (fun y => w n b y - w n false y) :=
    (hsm n b).continuous.sub (hsm n false).continuous
  have ht : Tendsto (fun y => w n b y - w n false y) (𝓝[levelSide U f c b] x)
      (𝓝 (w n b x - w n false x)) :=
    hc.continuousAt.continuousWithinAt
  simpa only [v, lift, W1pFunction.ofContDiff, he, sub_self] using ht

/-- A graph in any coordinate direction is null. In particular this
provides the null-interface premise for Lipschitz graphs in a coordinate
chart. A flat supporting plane is the constant-graph case. -/
theorem volume_coordinate_graph {n : ℕ} (i : Fin (n + 1))
    {f : Vec n → ℝ} (hf : Measurable f) :
    volume {x : Vec (n + 1) | x i = f (fun j => x (i.succAbove j))} = 0 := by
  let G : Set (ℝ × Vec n) := {q | q.1 = f q.2}
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  have hF := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  change volume ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i) ⁻¹' G) = 0
  rw [hF.measure_preimage hG.nullMeasurableSet]
  change ((volume : Measure ℝ).prod (volume : Measure (Vec n))) G = 0
  rw [Measure.prod_apply_symm hG]
  have hsec (y : Vec n) : (fun t => (t, y)) ⁻¹' G = {f y} := by
    ext t
    rfl
  simp only [hsec, measure_singleton, lintegral_zero]

/-- Coordinate hyperplanes, including the supporting planes of cube faces,
are null levels. -/
theorem volume_flat_level (i : Fin d) (c : ℝ) :
    volume {x : Vec d | x i = c} = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
      exact volume_coordinate_graph i (measurable_const : Measurable (fun _ : Vec n => c))

/-- Spherical interfaces are null levels of Euclidean squared distance
for arbitrary centre and positive radius. -/
theorem volume_euclideanSphere (a : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (euclideanSphere a r) = 0 := by
  apply measure_mono_null _ ((convex_euclideanBall a r).addHaar_frontier volume)
  intro x hx
  change euclideanSqDist x a = r ^ 2 at hx
  rw [(isOpen_euclideanBall a r).frontier_eq]
  refine ⟨?_, fun h => ?_⟩
  swap
  · change euclideanSqDist x a < r ^ 2 at h
    rw [hx] at h
    exact (lt_irrefl _ h)
  let F (t : ℝ) : Vec d := t • (x - a) + a
  have hF : Continuous F := (continuous_id.smul continuous_const).add continuous_const
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have hFx : F 1 = x := by simp [F]
  rw [← hFx]
  apply closure_mono _ (mem_closure_image hF.continuousAt h1)
  rintro _ ⟨t, ht, rfl⟩
  change euclideanSqDist (t • (x - a) + a) a < r ^ 2
  have hxa : euclideanSqDist (x - a) 0 = r ^ 2 := by
    simpa only [euclideanSqDist, sub_zero] using hx
  rw [euclideanSqDist_affine_center, hxa]
  have ht' : t ^ 2 < 1 := by
    have hprod := mul_pos (sub_pos.mpr ht.2) (show 0 < 1 + t by linarith [ht.1])
    nlinarith only [hprod]
  exact mul_lt_of_lt_one_left (by positivity) ht'

end IsotropicDrift.Foundations.Gluing
