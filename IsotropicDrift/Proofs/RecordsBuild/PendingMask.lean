/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RecordsBuild.Incidence
import IsotropicDrift.Proofs.RecordsBuild.RecordFacts
import IsotropicDrift.Proofs.RecordsBuild.RegionReach
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Tactic.Linarith

/-!
# The pending regions of stage `t` lie in the mask (`p.records`(i), Section 13 and Section 11)

A continuing entry has an owner active after output `t` and `B_q(t) ⊆ B_q(t + 1)`. An omission has
base `B_{6 r̂_α}(x_α)`, `α` vetoed by a record `q` of date at least `t - 4`, which is in no
ancestry, and the base protrudes from `B_q(t)` by less than `.01 r'_q`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {c : RepairCtx d}

/-- The region of a base of an active record lies in the mask. -/
theorem region_base_subset_mask {n : ℕ} {q : Record d} (hq : q ∈ c.activeAfter n)
    {B : Set (PDE.Vec d)} (hB : c.IsBase q (n + 1) B) : c.regionAt n B ⊆ c.mask n :=
  fun _ hx => ⟨q, hq, B, hB, hx⟩

/-- **Continuing entries.** `𝒫_{m+1}` has an owner active after output `m + 1`, and the base at
output `m + 1` lies in the base at output `m + 2`. -/
theorem region_continuing_subset_mask (hd : 0 < d) {m : ℕ}
    {e : PendingEntry d} (he : e ∈ c.continuing m) :
    c.regionAt (m + 1) (eBall e.baseCenter e.baseRadius) ⊆ c.mask (m + 1) := by
  obtain ⟨q, hq, y, r, hy, rfl⟩ := he
  have hqa : q ∈ c.activeAfter (m + 1) := stays_subset_activeAfter hq
  have hrec := activeAfter_isRecord hqa
  have hr0 := (hrec.least_ball_le (c.bRad_pos' hd _) hy).1
  refine (region_mono ?_).trans (region_base_subset_mask hqa ⟨y, r, hy, rfl⟩)
  intro x hx
  have hx' : PDE.vecEuclideanNorm (x - y) <
      (2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - q.date)) * r := hx
  change PDE.vecEuclideanNorm (x - y) <
    (2.1 + 0.01 * (((m + 1 + 1 : ℕ) : ℝ) - q.date)) * r
  refine hx'.trans_le (mul_le_mul_of_nonneg_right ?_ hr0)
  push_cast
  linarith only

/-- **Omissions.** The base `B_{6 r̂_α}(x_α)` of an omission of `𝒫_{m+1}` lies in `B_q(m + 2)`, for
the owner `q` which vetoed `α`, once `12 r̂_α + 3.7 ρ ≤ .01 b_h` for `h = h_q`, where `ρ` bounds the
root radii of the holes of `ℋ_m`. -/
theorem omission_base_subset (hd : 0 < d) {m : ℕ} {ρ : ℝ}
    (hdisj : ∀ D₁ ∈ c.holes m, ∀ D₂ ∈ c.holes m, (D₁.carrier ∩ D₂.carrier).Nonempty → D₁ = D₂)
    (hsub : ∀ E ∈ c.holes m, E.carrier ⊆ eBall E.rootCenter (1.85 * E.rootRadius))
    (hrad : ∀ E ∈ c.holes m, E.rootRadius ≤ ρ) (hρ : 0 ≤ ρ)
    {q : Record d} {α : CandBall d} (hveto : c.Vetoes (c.activeAfter m) m q α)
    (hsize : 12 * (cRad d * α.radius) + 3.7 * ρ ≤ 0.01 * c.bRad q.date) :
    ∃ B, c.IsBase q (m + 1 + 1) B ∧ eBall α.center (6 * (cRad d * α.radius)) ⊆ B := by
  obtain ⟨hqA, _, B, ⟨y, r, hy, rfl⟩, hmeet⟩ := hveto
  have hrec := activeAfter_isRecord hqA
  have hb := c.bRad_pos' hd q.date
  have hbr := hrec.bRad_le_radius hd hb hy
  refine ⟨_, ⟨y, r, hy, rfl⟩, fun x hx => ?_⟩
  obtain ⟨y', hy', hxy⟩ := region_reach (a := α.center) (s := 6 * (cRad d * α.radius))
    hdisj hsub hrad hρ hmeet hx
  have hy'' : PDE.vecEuclideanNorm (y' - y) <
      (2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - q.date)) * r := hy'
  change PDE.vecEuclideanNorm (x - y) <
    (2.1 + 0.01 * (((m + 1 + 1 : ℕ) : ℝ) - q.date)) * r
  have htri := euclidean_dist_triangle x y' y
  have he : (2.1 + 0.01 * (((m + 1 + 1 : ℕ) : ℝ) - q.date)) * r =
      (2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - q.date)) * r + 0.01 * r := by
    push_cast
    ring
  rw [he]
  linarith only [htri, hxy, hy'', hsize, hbr]

end IsotropicDrift.Construction

end
