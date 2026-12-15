/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
import Mathlib.Logic.Relation

/-!
# Raw clusters seen from a set: the local component (Section 11)

Let `F` be a set of failure sites, `b > 0` and `A ≥ 0`. The raw cluster of a site `x₀ ∈ F` is the
union of the balls `B_b(x)` over the sites `x` joined to `x₀` by a chain in `F` of steps `< 2b`.
If a point `y₀` of `Y` lies in `B_b(x₀)`, the cluster has diameter at most `A` iff the component of
`x₀` among the sites of `F` within `A + 3b` of `Y` has diameter at most `A`
(`maskLoc_cluster_diam_iff`). If the diameter of the cluster is at most `A`, the two components
coincide (`maskLoc_comp_eq_of_diam`); otherwise they coincide or a chain from `x₀` stopped before
its first site outside `Y^{(A+3b)}` reaches a site at distance more than `A + b` from `Y`
(`maskLoc_comp_eq_or_far`).
-/

@[expose] public section

open Set Relation

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The step relation of the chains of sites in `F`. -/
def MaskLocStep (F : Set (PDE.Vec d)) (b : ℝ) (a a' : PDE.Vec d) : Prop :=
  a ∈ F ∧ a' ∈ F ∧ PDE.vecEuclideanNorm (a - a') < 2 * b

/-- The sites joined to `x₀` by a chain in `F`. -/
def MaskLocComp (F : Set (PDE.Vec d)) (b : ℝ) (x₀ : PDE.Vec d) : Set (PDE.Vec d) :=
  {x | ReflTransGen (MaskLocStep F b) x₀ x}

/-- The union of the balls `B_b(x)` over a set of sites. -/
def MaskLocUnion (S : Set (PDE.Vec d)) (b : ℝ) : Set (PDE.Vec d) :=
  ⋃ x ∈ S, eBall x b

/-- The sites within Euclidean distance `s` of `Y`. -/
def MaskLocNear (Y : Set (PDE.Vec d)) (s : ℝ) : Set (PDE.Vec d) :=
  {x | ∃ y ∈ Y, PDE.vecEuclideanNorm (x - y) < s}

private theorem maskLoc_tri (x y z : PDE.Vec d) :
    PDE.vecEuclideanNorm (x - z) ≤ PDE.vecEuclideanNorm (x - y) + PDE.vecEuclideanNorm (y - z) := by
  rw [show x - z = (x - y) + (y - z) by abel]
  exact PDE.vecEuclideanNorm_add_le _ _

private theorem maskLoc_self_mem {x : PDE.Vec d} {b : ℝ} (hb : 0 < b) : x ∈ eBall x b := by
  change PDE.vecEuclideanNorm (x - x) < b
  rwa [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]

theorem MaskLocComp.mono {F F' : Set (PDE.Vec d)} (h : F' ⊆ F) (b : ℝ) (x₀ : PDE.Vec d) :
    MaskLocComp F' b x₀ ⊆ MaskLocComp F b x₀ := by
  intro x hx
  induction hx with
  | refl => exact ReflTransGen.refl
  | tail _ ha ih => exact ih.tail ⟨h ha.1, h ha.2.1, ha.2.2⟩

theorem MaskLocUnion.mono {S S' : Set (PDE.Vec d)} (h : S ⊆ S') (b : ℝ) :
    MaskLocUnion S b ⊆ MaskLocUnion S' b :=
  fun _ hx => mem_iUnion₂.mpr (let ⟨x, hx, hy⟩ := mem_iUnion₂.mp hx; ⟨x, h hx, hy⟩)

/-- Every site of the cluster is either reached inside `F'`, or an earlier site of the chain is
far from `Y`. -/
private theorem maskLoc_exit {F F' Y : Set (PDE.Vec d)} {b A : ℝ}
    {x₀ : PDE.Vec d} (hx₀ : x₀ ∈ F') (hF' : F' = F ∩ MaskLocNear Y (A + 3 * b)) :
    ∀ x, ReflTransGen (MaskLocStep F b) x₀ x →
      ReflTransGen (MaskLocStep F' b) x₀ x ∨
        ∃ a, ReflTransGen (MaskLocStep F' b) x₀ a ∧
          ∀ y ∈ Y, A + b < PDE.vecEuclideanNorm (a - y) := by
  intro x hx
  induction hx with
  | refl => exact Or.inl ReflTransGen.refl
  | @tail a x _ hstep ih =>
    rcases ih with ih | ih
    · have ha : a ∈ F' := by
        rcases ih.cases_tail with h | ⟨_, _, h⟩
        · exact h ▸ hx₀
        · exact h.2.1
      by_cases hxn : x ∈ MaskLocNear Y (A + 3 * b)
      · refine Or.inl (ih.tail ⟨ha, ?_, hstep.2.2⟩)
        rw [hF']
        exact ⟨hstep.2.1, hxn⟩
      · refine Or.inr ⟨a, ih, fun y hyY => ?_⟩
        have h1 : ¬ PDE.vecEuclideanNorm (x - y) < A + 3 * b := fun h => hxn ⟨y, hyY, h⟩
        have h2 := maskLoc_tri x a y
        have h3 := hstep.2.2
        rw [PDE.vecEuclideanNorm_sub_comm a x] at h3
        linarith only [h1, h2, h3]
    · exact Or.inr ih

/-- **The local component** (Section 11). A raw cluster `K` of sites `MaskLocComp F b x₀` which
contains a point of `Y` in one of its balls has diameter at most `A` iff the component `K'` of
`x₀` among the sites of `F` within `A + 3b` of `Y` has diameter at most `A`. -/
theorem maskLoc_cluster_diam_iff {F Y : Set (PDE.Vec d)} {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    {x₀ y₀ : PDE.Vec d} (hx₀ : x₀ ∈ F) (hy₀ : y₀ ∈ Y)
    (hxy : PDE.vecEuclideanNorm (y₀ - x₀) < b) :
    (∀ u ∈ MaskLocUnion (MaskLocComp F b x₀) b, ∀ u' ∈ MaskLocUnion (MaskLocComp F b x₀) b,
        PDE.vecEuclideanNorm (u - u') ≤ A) ↔
      ∀ u ∈ MaskLocUnion (MaskLocComp (F ∩ MaskLocNear Y (A + 3 * b)) b x₀) b,
        ∀ u' ∈ MaskLocUnion (MaskLocComp (F ∩ MaskLocNear Y (A + 3 * b)) b x₀) b,
          PDE.vecEuclideanNorm (u - u') ≤ A := by
  set F' := F ∩ MaskLocNear Y (A + 3 * b) with hF'
  have hx₀' : x₀ ∈ F' := by
    refine ⟨hx₀, y₀, hy₀, ?_⟩
    rw [PDE.vecEuclideanNorm_sub_comm]
    linarith only [hxy, hb, hA]
  constructor
  · intro h u hu u' hu'
    exact h u (MaskLocUnion.mono (MaskLocComp.mono Set.inter_subset_left b x₀) b hu) u'
      (MaskLocUnion.mono (MaskLocComp.mono Set.inter_subset_left b x₀) b hu')
  · intro h
    have hy₀K : y₀ ∈ MaskLocUnion (MaskLocComp F' b x₀) b :=
      mem_iUnion₂.mpr ⟨x₀, ReflTransGen.refl, hxy⟩
    have hall : ∀ x, ReflTransGen (MaskLocStep F b) x₀ x → ReflTransGen (MaskLocStep F' b) x₀ x := by
      intro x hx
      rcases maskLoc_exit hx₀' hF' x hx with h1 | ⟨a, ha, hfar⟩
      · exact h1
      · exfalso
        have haK : a ∈ MaskLocUnion (MaskLocComp F' b x₀) b :=
          mem_iUnion₂.mpr ⟨a, ha, maskLoc_self_mem hb⟩
        have := h a haK y₀ hy₀K
        have := hfar y₀ hy₀
        linarith only [this, ‹PDE.vecEuclideanNorm (a - y₀) ≤ A›, hb]
    intro u hu u' hu'
    have heq : MaskLocComp F b x₀ = MaskLocComp F' b x₀ :=
      Subset.antisymm hall (MaskLocComp.mono Set.inter_subset_left b x₀)
    rw [heq] at hu hu'
    exact h u hu u' hu'

/-- If the cluster has diameter at most `A`, the local component is the whole component. -/
theorem maskLoc_comp_eq_of_diam {F Y : Set (PDE.Vec d)} {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    {x₀ y₀ : PDE.Vec d} (hx₀ : x₀ ∈ F) (hy₀ : y₀ ∈ Y)
    (hxy : PDE.vecEuclideanNorm (y₀ - x₀) < b)
    (hdiam : ∀ u ∈ MaskLocUnion (MaskLocComp F b x₀) b, ∀ u' ∈ MaskLocUnion (MaskLocComp F b x₀) b,
        PDE.vecEuclideanNorm (u - u') ≤ A) :
    MaskLocComp (F ∩ MaskLocNear Y (A + 3 * b)) b x₀ = MaskLocComp F b x₀ := by
  set F' := F ∩ MaskLocNear Y (A + 3 * b) with hF'
  have hx₀' : x₀ ∈ F' := by
    refine ⟨hx₀, y₀, hy₀, ?_⟩
    rw [PDE.vecEuclideanNorm_sub_comm]
    linarith only [hxy, hb, hA]
  have hd' := (maskLoc_cluster_diam_iff hb hA hx₀ hy₀ hxy).mp hdiam
  refine Subset.antisymm (MaskLocComp.mono Set.inter_subset_left b x₀) fun x hx => ?_
  rcases maskLoc_exit hx₀' hF' x hx with h1 | ⟨a, ha, hfar⟩
  · exact h1
  · exfalso
    have hy₀K : y₀ ∈ MaskLocUnion (MaskLocComp F' b x₀) b :=
      mem_iUnion₂.mpr ⟨x₀, ReflTransGen.refl, hxy⟩
    have haK : a ∈ MaskLocUnion (MaskLocComp F' b x₀) b :=
      mem_iUnion₂.mpr ⟨a, ha, maskLoc_self_mem hb⟩
    have h1 := hd' a haK y₀ hy₀K
    have h2 := hfar y₀ hy₀
    linarith only [h1, h2, hb]

/-- Otherwise the local component is the whole component, or it contains a site `a` of a chain from
`x₀` which is farther than `A + b` from `Y` (so that its diameter exceeds `A`). -/
theorem maskLoc_comp_eq_or_far {F Y : Set (PDE.Vec d)} {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    {x₀ y₀ : PDE.Vec d} (hx₀ : x₀ ∈ F) (hy₀ : y₀ ∈ Y)
    (hxy : PDE.vecEuclideanNorm (y₀ - x₀) < b) :
    MaskLocComp (F ∩ MaskLocNear Y (A + 3 * b)) b x₀ = MaskLocComp F b x₀ ∨
      ∃ a ∈ MaskLocComp (F ∩ MaskLocNear Y (A + 3 * b)) b x₀,
        ∀ y ∈ Y, A + b < PDE.vecEuclideanNorm (a - y) := by
  set F' := F ∩ MaskLocNear Y (A + 3 * b) with hF'
  have hx₀' : x₀ ∈ F' := by
    refine ⟨hx₀, y₀, hy₀, ?_⟩
    rw [PDE.vecEuclideanNorm_sub_comm]
    linarith only [hxy, hb, hA]
  by_cases hall : ∀ x, ReflTransGen (MaskLocStep F b) x₀ x → ReflTransGen (MaskLocStep F' b) x₀ x
  · exact Or.inl (Subset.antisymm (MaskLocComp.mono Set.inter_subset_left b x₀) hall)
  · push Not at hall
    obtain ⟨x, hx, hnot⟩ := hall
    rcases maskLoc_exit hx₀' hF' x hx with h1 | ⟨a, ha, hfar⟩
    · exact absurd h1 hnot
    · exact Or.inr ⟨a, ha, hfar⟩

end IsotropicDrift.Construction

end
