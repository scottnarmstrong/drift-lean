/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs

/-!
# Coefficient agreement outside the marked set

The set argument for `e.en.D0`, Section 12.
-/

public section

open Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.EnergyCore

open IsotropicDrift.Construction

variable {d : ℕ}

private theorem markedClosureSteps_mono (H : Set (Label d)) (seed : Set (Vec d)) (n : ℕ) :
    Monotone (markedClosureSteps H seed n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [markedClosureSteps]
  exact subset_union_left

private theorem seed_subset_markedClosure (H : Set (Label d)) (n : ℕ) (seed : Set (Vec d)) :
    seed ⊆ markedClosure H n seed :=
  markedClosureSteps_mono H seed n (Nat.zero_le _)

private theorem marked_ball_subset_markedClosure {H : Set (Label d)} {n : ℕ} {seed : Set (Vec d)}
    {β : Label d} (hβ : β ∈ markedLabels H n seed) :
    closedEBall β.center (12 * (cRad d * β.radius)) ⊆ markedClosure H n seed := by
  obtain ⟨hH, h9, hn, hinter⟩ := hβ
  refine Subset.trans ?_ (markedClosureSteps_mono H seed n
    (show n - β.generation + 1 ≤ n + 1 - 9 by omega))
  rw [markedClosureSteps]
  apply subset_union_right.trans'
  refine subset_iUnion_of_subset β (subset_iUnion_of_subset ?_ Subset.rfl)
  refine ⟨hH, ?_, ?_, hinter⟩ <;> omega

private theorem eBall_subset_detector (K : DimensionalConstants d) (β : Label d)
    (hβ : 0 ≤ β.radius) :
    eBall β.center (4 * (cRad d * β.radius)) ⊆ eBall β.center (K.rSep * β.radius) := by
  intro x hx
  have hc : 0 ≤ cRad d := by unfold cRad; positivity
  change vecEuclideanNorm (x - β.center) < _ at hx ⊢
  apply hx.trans_le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [K.rSep_ge, hc]) hβ

private theorem material_distance_to_face (K : DimensionalConstants d) {β : Label d}
    {Q : Set (Vec d)} {x : Vec d} {w : ℝ} (hβ : 0 ≤ β.radius)
    (hw : 2 * K.rSep * β.radius ≤ w)
    (hx : x ∈ eBall β.center (4 * (cRad d * β.radius)))
    (hface : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty) :
    eucInfDist x (frontier Q) ≤ ENNReal.ofReal w := by
  obtain ⟨b, hb, hbQ⟩ := hface
  have hx' := eBall_subset_detector K β hβ hx
  change vecEuclideanNorm (x - β.center) < K.rSep * β.radius at hx'
  change vecEuclideanNorm (b - β.center) < K.rSep * β.radius at hb
  have hnorm : vecEuclideanNorm (x - b) ≤ w := by
    calc
      vecEuclideanNorm (x - b) = vecEuclideanNorm ((x - β.center) + (β.center - b)) := by
        rw [sub_add_sub_cancel]
      _ ≤ vecEuclideanNorm (x - β.center) + vecEuclideanNorm (β.center - b) :=
        vecEuclideanNorm_add_le _ _
      _ ≤ w := by
        rw [vecEuclideanNorm_sub_comm β.center b]
        linarith only [hw, hx', hb]
  exact (iInf_le_of_le b (iInf_le _ hbQ)).trans (ENNReal.ofReal_le_ofReal hnorm)

private theorem cubeCoeff_eqOn_of_seed (K : DimensionalConstants d) {Q seed : Set (Vec d)}
    {st : State d} {H : Set (Label d)} {n : ℕ} {w σ : ℝ} {ω : Realization d}
    {D : Set (Hole d)} (hH : st.labels ⊆ H)
    (hr : ∀ β ∈ H, 0 ≤ β.radius ∧ 2 * K.rSep * β.radius ≤ w)
    (hstrip : {x ∈ closure Q | eucInfDist x (frontier Q) ≤ ENNReal.ofReal w} ⊆ seed)
    (hpending : Q ∩ pendingMaterial D st.pending ⊆ seed) :
    EqOn (cubeCoeff K D st ω σ Q) (st.coeff ω) (Q \ (markedClosure H n seed ∩ closure Q)) := by
  classical
  intro x hx
  have hout : x ∉ seed := fun h => hx.2 ⟨seed_subset_markedClosure H n seed h, subset_closure hx.1⟩
  have hmat : x ∉ ⋃ β ∈ st.labels,
      ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
        Q ∩ eBall β.center (4 * (cRad d * β.radius)) := by
    intro h
    simp only [mem_iUnion] at h
    obtain ⟨β, hβ, hface, _, hxβ⟩ := h
    have ⟨hrβ, hw⟩ := hr β (hH hβ)
    exact hout (hstrip ⟨subset_closure hx.1, material_distance_to_face K hrβ hw hxβ hface⟩)
  have hp : x ∉ pendingMaterial D st.pending := fun h => hout (hpending ⟨hx.1, h⟩)
  unfold cubeCoeff faceModified
  simp only [ite_eq_right hmat, ite_eq_right hp]

private theorem misses_material_outside_unmarked (K : DimensionalConstants d)
    {Q seed : Set (Vec d)} {H : Set (Label d)} {n : ℕ} {w : ℝ}
    (hr : ∀ β ∈ H, 0 ≤ β.radius ∧ 2 * K.rSep * β.radius ≤ w)
    (hstrip : {x ∈ closure Q | eucInfDist x (frontier Q) ≤ ENNReal.ofReal w} ⊆ seed) :
    let Iu := {β ∈ H | (eBall β.center (K.rSep * β.radius) ∩ Q).Nonempty ∧
      ¬ (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty ∧
      β ∉ markedLabels H n seed}
    Disjoint ((Q \ (markedClosure H n seed ∩ closure Q)) \ ⋃ β ∈ Iu,
        closedEBall β.center (6 * (cRad d * β.radius)))
      (⋃ β ∈ H, eBall β.center (4 * (cRad d * β.radius))) := by
  classical
  dsimp only
  rw [Set.disjoint_left]
  intro x hx hmat
  simp only [mem_iUnion] at hmat
  obtain ⟨β, hβ, hxβ⟩ := hmat
  have ⟨hrβ, hwβ⟩ := hr β hβ
  have hc : 0 ≤ cRad d * β.radius := mul_nonneg (by unfold cRad; positivity) hrβ
  have hxQ := hx.1.1
  have hout := hx.1.2
  by_cases hm : β ∈ markedLabels H n seed
  · apply hout
    refine ⟨marked_ball_subset_markedClosure hm ?_, subset_closure hxQ⟩
    exact (show vecEuclideanNorm (x - β.center) < 4 * (cRad d * β.radius) from hxβ).le.trans
      (by linarith only [hc])
  by_cases hface : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty
  · exact hout ⟨seed_subset_markedClosure H n seed (hstrip
      ⟨subset_closure hxQ, material_distance_to_face K hrβ hwβ hxβ hface⟩), subset_closure hxQ⟩
  · apply hx.2
    refine mem_iUnion.2 ⟨β, mem_iUnion.2 ⟨⟨hβ, ⟨x, eBall_subset_detector K β hrβ hxβ, hxQ⟩,
      hface, hm⟩, ?_⟩⟩
    exact (show vecEuclideanNorm (x - β.center) < 4 * (cRad d * β.radius) from hxβ).le.trans
      (by linarith only [hc])

private theorem pending_subset_seed_regions {Q : Set (Vec d)} (D : Set (Hole d))
    (P : Set (PendingEntry d)) :
    Q ∩ pendingMaterial D P ⊆
      ⋃ e ∈ P, ⋃ (_ : (region D (eBall e.baseCenter e.baseRadius) ∩ closure Q).Nonempty),
        closure (region D (eBall e.baseCenter e.baseRadius)) := by
  intro x hx
  obtain ⟨e, h⟩ := mem_iUnion.1 hx.2
  obtain ⟨he, hreg⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨he,
    mem_iUnion.2 ⟨⟨x, hreg, subset_closure hx.1⟩, subset_closure hreg⟩⟩⟩

/-- The changed-set identity `e.en.D0` (Section 12), with the seed of the paper.
The material cover is the one from the paper. The radius condition is the strip-width inequality
in the paper, expressed in nominal radii. -/
theorem cubeCoeff_eqOn_and_disjoint_on_changed_set {p : ConstructionParams d} (n : ℕ)
    {Q : Set (Vec d)} {w σ₀ σ₁ : ℝ} {st₀ st₁ : State d} {ω : Realization d}
    (hH : st₀.labels ⊆ st₁.labels)
    (hr : ∀ β ∈ st₁.labels, 0 ≤ β.radius ∧ 2 * p.K.rSep * β.radius ≤ w)
    (hcover : oldObstacle p st₀.labels ∪ removedSet p (n + 1) st₁.labels ⊆
      ⋃ β ∈ st₁.labels, eBall β.center (4 * (cRad d * β.radius))) :
    let D₀holes := holes p st₀.labels
    let D₁holes := holes p st₁.labels
    let strip := {x ∈ closure Q | eucInfDist x (frontier Q) ≤ ENNReal.ofReal w}
    let oldRegions := ⋃ e ∈ st₀.pending,
      ⋃ (_ : (region D₀holes (eBall e.baseCenter e.baseRadius) ∩ closure Q).Nonempty),
        closure (region D₀holes (eBall e.baseCenter e.baseRadius))
    let newRegions := ⋃ e ∈ st₁.pending,
      ⋃ (_ : (region D₁holes (eBall e.baseCenter e.baseRadius) ∩ closure Q).Nonempty),
        closure (region D₁holes (eBall e.baseCenter e.baseRadius))
    let newLabels := ⋃ β ∈ {β ∈ st₁.labels | β.generation = n + 1},
      closedEBall β.center (12 * (cRad d * β.radius))
    let seed := strip ∪ oldRegions ∪ newRegions ∪ newLabels
    let F := markedClosure st₁.labels (n + 1) seed ∩ closure Q
    let D₀ := Q \ F
    let Iu := {β ∈ st₁.labels | (eBall β.center (p.K.rSep * β.radius) ∩ Q).Nonempty ∧
      ¬ (eBall β.center (p.K.rSep * β.radius) ∩ frontier Q).Nonempty ∧
      β ∉ markedLabels st₁.labels (n + 1) seed}
    EqOn (cubeCoeff p.K D₀holes st₀ ω σ₀ Q) (st₀.coeff ω) D₀ ∧
      EqOn (cubeCoeff p.K D₁holes st₁ ω σ₁ Q) (st₁.coeff ω) D₀ ∧
      Disjoint (D₀ \ ⋃ β ∈ Iu, closedEBall β.center (6 * (cRad d * β.radius)))
        (oldObstacle p st₀.labels ∪ removedSet p (n + 1) st₁.labels) := by
  intro D₀holes D₁holes strip oldRegions newRegions newLabels seed F D₀ Iu
  have hs : strip ⊆ seed :=
    subset_union_left.trans (subset_union_left.trans subset_union_left)
  have h₀ : Q ∩ pendingMaterial D₀holes st₀.pending ⊆ seed := (pending_subset_seed_regions (Q := Q) (holes p st₀.labels) st₀.pending).trans
    (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have h₁ : Q ∩ pendingMaterial D₁holes st₁.pending ⊆ seed := (pending_subset_seed_regions (Q := Q) (holes p st₁.labels) st₁.pending).trans
    (subset_union_right.trans subset_union_left)
  exact ⟨cubeCoeff_eqOn_of_seed p.K hH hr hs h₀,
    cubeCoeff_eqOn_of_seed p.K Subset.rfl hr hs h₁,
    (misses_material_outside_unmarked p.K hr hs).mono_right hcover⟩

end IsotropicDrift.Foundations.EnergyCore

end
