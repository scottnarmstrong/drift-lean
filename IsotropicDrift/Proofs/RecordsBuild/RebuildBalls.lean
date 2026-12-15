/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.RecordsBuild.RebuildCommon
import IsotropicDrift.Proofs.ContrLocality.HoleLocality
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Rebuilding, balls (`p.records`, Section 13)

The lists `(x_β, 1.2 r̂_β)` of `ℋ_n` and `ℋ_t = ℋ_n ∪ 𝒩` differ by the members of generation `t`,
retained as the roots `B_{3 r̂_β}(x_β)`. With `ϱ_k = 1.2 r_{k-1}^{-2.25τ} r_k`, `c_d = 2·12^d + 3` and
`X_j = ⋃_β B_{3 r̂_β + 2 c_d ∑_{j ≤ k ≤ n} ϱ_k}(x_β)`, a ball retained at a generation at least `j`
in one construction and not contained in `X_j` is retained in the other.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `ϱ_k = 1.2 r_{k-1}^{-2.25τ} r_k`, which bounds `1.2 r̂_β` at generation `k`. -/
@[expose] noncomputable def rhoGen (S : ScaleParameters K α) (k : ℕ) : ℝ :=
  1.2 * (S.r (k - 1) ^ (-(2.25 * K.tau α)) * S.r k)

/-- `2 c_d ∑_{j ≤ k ≤ n} ϱ_k`, `c_d = 2·12^d + 3`. -/
@[expose] noncomputable def rebuildRadius (S : ScaleParameters K α) (n j : ℕ) : ℝ :=
  2 * (2 * 12 ^ d + 3) * ∑ k ∈ Finset.Icc j n, rhoGen S k

/-- `X_j`: the zone of the new labels `𝒩`, enlarged by `E`. -/
@[expose] def rebuildZone (Nw : Set (Label d)) (E : ℝ) : Set (PDE.Vec d) :=
  ⋃ β ∈ Nw, eBall β.center (3 * (cRad d * β.radius) + E)

theorem rhoGen_pos (S : ScaleParameters K α) (k : ℕ) : 0 < rhoGen S k := by
  unfold rhoGen
  have := hierarchy_radius_pos S (k - 1)
  have := hierarchy_radius_pos S k
  positivity

theorem rebuildRadius_nonneg (S : ScaleParameters K α) (n j : ℕ) : 0 ≤ rebuildRadius S n j := by
  unfold rebuildRadius
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (rhoGen_pos S k).le)

theorem rebuildRadius_succ_le (S : ScaleParameters K α) (n j : ℕ) :
    rebuildRadius S n (j + 1) ≤ rebuildRadius S n j := by
  unfold rebuildRadius
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun k _ _ => (rhoGen_pos S k).le) (by positivity)
  intro k hk
  simp only [Finset.mem_Icc] at hk ⊢
  omega

theorem rebuildRadius_step (S : ScaleParameters K α) {n j : ℕ} (hj : j ≤ n) :
    rebuildRadius S n j = rebuildRadius S n (j + 1) + 2 * (2 * 12 ^ d + 3) * rhoGen S j := by
  unfold rebuildRadius
  have hI : Finset.Icc j n = insert j (Finset.Icc (j + 1) n) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hI, Finset.sum_insert (by simp)]
  ring

theorem rebuildRadius_top (S : ScaleParameters K α) (n : ℕ) : rebuildRadius S n (n + 1) = 0 := by
  unfold rebuildRadius
  rw [Finset.Icc_eq_empty (by omega)]
  simp

theorem rebuildZone_mono {Nw : Set (Label d)} {E E' : ℝ} (h : E ≤ E') :
    rebuildZone Nw E ⊆ rebuildZone Nw E' := by
  refine iUnion₂_mono fun β _ => eBall_mono_radius _ (by linarith only [h])

/-- The ball retained for a member of the top generation is the dilated ball. -/
theorem retained_top_ball {S : ScaleParameters K α} {m : ℕ} {H : Set (Label d)} {A t : ℝ}
    {L : Set (LBall d)} (hH : IsAdmissibleHierarchy S m H) (hL : IsRescaledList H A L)
    {c : LBall d} (hc : c ∈ L) (hcg : c.label.generation = m) {Q : Retained d}
    (hQ : Q ∈ retained t L) (hlab : Q.ball.label = c.label) :
    Q.ball.ball = eBall c.center (t * c.radius) := by
  obtain ⟨c', hc', ho⟩ := (mem_retained_iff t L m (list_generation_le hH hL) Q).mp hQ
  have hcc : c' = c := hL.1 hc' hc (ho.1.symm.trans hlab)
  subst hcc
  have hemp : higherRetained t L c'.label.generation = ∅ := by
    refine eq_empty_of_forall_notMem fun B ⟨hB, hgt⟩ => ?_
    obtain ⟨Q', hQ', rfl⟩ := hB
    obtain ⟨c'', hc'', ho''⟩ := (mem_retained_iff t L m (list_generation_le hH hL) Q').mp hQ'
    have := list_generation_le hH hL c'' hc''
    rw [ho''.1] at hgt
    omega
  rcases ho.2.2 with ⟨_, hQeq⟩ | ⟨⟨y, hy, _⟩, _⟩
  · rw [hQeq]
    rfl
  · rw [hemp] at hy
    simp [ballsUnion] at hy

/-- An admissible hierarchy at stage `n` is admissible at stage `n + 1`. -/
theorem isAdmissibleHierarchy_succ {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (h : IsAdmissibleHierarchy S n H) : IsAdmissibleHierarchy S (n + 1) H :=
  ⟨⟨fun β hβ => ⟨(h.1.1 β hβ).1, (h.1.1 β hβ).2.1, (h.1.1 β hβ).2.2.trans (Nat.le_succ n)⟩, h.1.2⟩,
    h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Common balls of the rebuilt hierarchy** (Section 13). -/
theorem rebuild_balls (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H Nw : Set (Label d)),
      IsAdmissibleHierarchy S n H → IsAdmissibleHierarchy S (n + 1) (H ∪ Nw) →
      (∀ β ∈ Nw, β.generation = n + 1) →
      ∀ j, j ≤ n + 1 → ∀ B ∈ obstacleBalls 2.50 (holeList H) ∪ obstacleBalls 2.50 (holeList (H ∪ Nw)),
        j ≤ B.label.generation → ¬ B.ball ⊆ rebuildZone Nw (rebuildRadius S n j) →
        B ∈ obstacleBalls 2.50 (holeList H) ∧ B ∈ obstacleBalls 2.50 (holeList (H ∪ Nw)) := by
  refine ForHierarchyScales.mono (rebuild_common hd) ?_
  intro _ _ S hcommon n H Nw hH hHN hgen
  obtain ⟨hA1, hA2⟩ := holeList_scale_bounds hd
  have hH1 := isAdmissibleHierarchy_succ hH
  have hL := holeList_isRescaledList hH1.1
  have hL' := holeList_isRescaledList hHN.1
  refine hcommon (n + 1) H hH1 _ hA1 hA2 _ hL 2.50 (by norm_num) le_rfl (H ∪ Nw) _ hHN hL' n
    (fun j => rebuildZone Nw (rebuildRadius S n j)) ?_ ?_ ?_ ?_
  · -- the lists agree below generation `n + 1`
    intro c hc
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨β, Or.inl hβ, rfl⟩
    · rintro ⟨β, hβ | hβ, rfl⟩
      · exact ⟨β, hβ, rfl⟩
      · have := hgen β hβ
        change β.generation ≤ n at hc
        omega
  · intro j _
    exact rebuildZone_mono (rebuildRadius_succ_le S n j)
  · -- the balls of generation `n + 1`
    intro B hB hgt
    rw [rebuildRadius_top]
    rcases hB with ⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩
    · obtain ⟨c, hc, ho⟩ := (mem_retained_iff 2.50 _ (n + 1)
        (list_generation_le hH1 hL) Q).mp hQ
      have := list_generation_le hH hL c hc
      rw [ho.1] at hgt
      omega
    · obtain ⟨c, hc, ho⟩ := (mem_retained_iff 2.50 _ (n + 1)
        (list_generation_le hHN hL') Q).mp hQ
      have hcg : c.label.generation = n + 1 := by
        have := list_generation_le hHN hL' c hc
        rw [ho.1] at hgt
        omega
      obtain ⟨β, hβ, rfl⟩ := hc
      have hβN : β ∈ Nw := by
        rcases hβ with hβ | hβ
        · have := (hH.1.1 β hβ).2.2
          change β.generation = n + 1 at hcg
          omega
        · exact hβ
      rw [retained_top_ball hHN hL' ⟨β, Or.inr hβN, rfl⟩ hcg hQ ho.1]
      intro x hx
      refine mem_iUnion₂.mpr ⟨β, hβN, ?_⟩
      change PDE.vecEuclideanNorm (x - β.center) < _ at hx
      change PDE.vecEuclideanNorm (x - β.center) < 3 * (cRad d * β.radius) + 0
      have h2 : (2.50 : ℝ) * (1.2 * (cRad d * β.radius)) = 3 * (cRad d * β.radius) := by ring
      change PDE.vecEuclideanNorm (x - β.center) < 2.50 * (1.2 * (cRad d * β.radius)) at hx
      linarith only [hx, h2]
  · -- the step
    intro j hj c hc hcj ⟨w, hwc, hwX⟩ u hu
    obtain ⟨β₀, hβ₀, rfl⟩ := hc
    obtain ⟨β, hβ, hwβ⟩ := mem_iUnion₂.mp hwX
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    have hρ : 1.2 * (cRad d * β₀.radius) ≤ rhoGen S j := by
      have := (hH.2.2.1 β₀ hβ₀).2
      have hgen₀ : β₀.generation = j := hcj
      unfold rhoGen
      rw [← hgen₀]
      linarith only [this]
    have hρ0 : 0 < 1.2 * (cRad d * β₀.radius) := by
      have := (hH.1.1 β₀ hβ₀).1
      have : 0 < cRad d := by unfold cRad; positivity
      positivity
    have hstep := rebuildRadius_step S hj
    change PDE.vecEuclideanNorm (w - β₀.center) < 2 * 12 ^ d * (1.2 * (cRad d * β₀.radius)) at hwc
    change PDE.vecEuclideanNorm (w - β.center) < 3 * (cRad d * β.radius) + rebuildRadius S n (j + 1) at hwβ
    change PDE.vecEuclideanNorm (u - β₀.center) < (2 * 12 ^ d + 3) * (1.2 * (cRad d * β₀.radius)) at hu
    change PDE.vecEuclideanNorm (u - β.center) < 3 * (cRad d * β.radius) + rebuildRadius S n j
    have t1 := euclidean_dist_triangle u β₀.center β.center
    have t2 := euclidean_dist_triangle β₀.center w β.center
    rw [PDE.vecEuclideanNorm_sub_comm β₀.center w] at t2
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    nlinarith only [t1, t2, hwc, hwβ, hu, hstep, hρ, hρ0, hp, mul_le_mul_of_nonneg_left hρ
      (show (0 : ℝ) ≤ 2 * (2 * 12 ^ d + 3) by positivity)]

end IsotropicDrift.Construction

end
