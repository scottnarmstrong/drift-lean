/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RecordsBuild.PendingMask
import IsotropicDrift.Proofs.RecordsBuild.RecordFacts
import IsotropicDrift.Proofs.RecordsBuild.RegionReach
import IsotropicDrift.Proofs.RecordsBuild.Incidence
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Tactic.Linarith

/-!
# The pending family of stage `t = n + 1`: mask and reach (`p.records`(i), Section 13)

The deterministic core: given the geometry of the holes of the stages `n` and `n + 1` and two scale
inequalities, `⋃𝒫_t ⊆ 𝒫_t^-`, and every point of a pending region lies within `r_t` of the raw
cluster of the owner.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {c : RepairCtx d}

/-- A point of the region of a set inside `B_{f r}(y)`, for the least ball `B̄_r(y)` of a record `q`
active after output `n`, `f ≤ 2.2`, is within `3.2 A_{h_q} + 3.7 ρ` of the raw cluster. -/
theorem reach_of_base (hd : 0 < d) {Hs : Set (Hole d)} {ρ T : ℝ} {n : ℕ} {q : Record d}
    (hq : q ∈ c.activeAfter n) {y : PDE.Vec d} {r f : ℝ} (hy : c.IsLeastBallOf q y r)
    (hf : f ≤ 2.2) {S : Set (PDE.Vec d)} (hS : S ⊆ eBall y (f * r))
    (hsub : ∀ E ∈ Hs, E.carrier ⊆ eBall E.rootCenter (1.85 * E.rootRadius))
    (hrad : ∀ E ∈ Hs, E.rootRadius ≤ ρ) (hρ : 0 ≤ ρ)
    (hT : 3.2 * c.aRad q.date + 3.7 * ρ ≤ T) {x : PDE.Vec d} (hx : x ∈ region Hs S) :
    ∃ y₀ ∈ c.cluster q, PDE.vecEuclideanNorm (x - y₀) < T := by
  have hrec := activeAfter_isRecord hq
  obtain ⟨hr0, hrA, y₀, hy₀, hyy⟩ := hrec.least_ball_le (c.bRad_pos' hd _) hy
  refine ⟨y₀, hy₀, ?_⟩
  have h1 := region_ball_reach hsub hrad hρ (region_mono hS hx)
  have h2 := euclidean_dist_triangle x y y₀
  rw [PDE.vecEuclideanNorm_sub_comm y y₀] at h2
  have h3 : f * r ≤ 2.2 * r := mul_le_mul_of_nonneg_right hf hr0
  linarith only [h1, h2, h3, hyy, hrA, hT]

/-- **Mask and reach of the pending family of stage `n + 1`.** Hypotheses: the screens and radii of
the holes of `ℋ_n`, of `ℋ_{n+1}`, the size of the vetoed candidates against the vetoing records, the
dates of the records in the ancestries of the admitted groups, and the reach bound. -/
theorem pending_mask_and_reach (hd : 0 < d) {n : ℕ} {ρ ρ' : ℝ}
    (hdisj : ∀ D₁ ∈ c.holes n, ∀ D₂ ∈ c.holes n, (D₁.carrier ∩ D₂.carrier).Nonempty → D₁ = D₂)
    (hsub : ∀ E ∈ c.holes n, E.carrier ⊆ eBall E.rootCenter (1.85 * E.rootRadius))
    (hrad : ∀ E ∈ c.holes n, E.rootRadius ≤ ρ) (hρ : 0 ≤ ρ)
    (hsub' : ∀ E ∈ c.holes (n + 1), E.carrier ⊆ eBall E.rootCenter (1.85 * E.rootRadius))
    (hrad' : ∀ E ∈ c.holes (n + 1), E.rootRadius ≤ ρ') (hρ' : 0 ≤ ρ')
    (hsize : 9 ≤ n + 1 → ∀ α ∈ c.candidates (c.activeAfter n) n, ∀ h, n + 1 ≤ h + 4 →
      12 * (cRad d * α.radius) + 3.7 * ρ ≤ 0.01 * c.bRad h)
    (hgroups : ∀ γ ∈ c.admitted n, ∀ q ∈ groupRecords γ, q.date + 5 ≤ n + 1)
    (hreach : ∀ h ≤ n, 3.2 * c.aRad h + 3.7 * ρ' ≤ c.p.S.r (n + 1)) :
    ∀ e ∈ c.pendingNext n,
      c.regionAt (n + 1) (eBall e.baseCenter e.baseRadius) ⊆ c.mask (n + 1) ∧
      ∀ x ∈ c.regionAt (n + 1) (eBall e.baseCenter e.baseRadius),
        ∃ y ∈ c.cluster e.owner, PDE.vecEuclideanNorm (x - y) < c.p.S.r (n + 1) := by
  intro e he
  rcases he with he | he
  · refine ⟨region_continuing_subset_mask hd he, fun x hx => ?_⟩
    obtain ⟨q, hq, y, r, hy, rfl⟩ := he
    have hqA : q ∈ c.activeAfter n := hq.1
    have hq9 : ((n + 1 : ℕ) : ℝ) < q.date + 9 := by exact_mod_cast hq.2.1
    exact reach_of_base hd hqA hy (f := 2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date))
      (by linarith only [hq9]) subset_rfl hsub' hrad' hρ'
      (hreach _ (activeAfter_date_le hqA)) hx
  · obtain ⟨h9, α, hα, _, q, hveto, rfl⟩ := he
    have hqA : q ∈ c.activeAfter n := hveto.1
    have hqd : n + 1 ≤ q.date + 4 := hveto.2.1
    have hnot : q ∈ c.stays n := by
      refine ⟨hqA, by omega, fun γ hγ hqγ => ?_⟩
      have := hgroups γ hγ q hqγ
      omega
    have hqa : q ∈ c.activeAfter (n + 1) := stays_subset_activeAfter hnot
    obtain ⟨B, ⟨y, r, hy, rfl⟩, hBsub⟩ := omission_base_subset hd hdisj hsub hrad hρ
      hveto (hsize h9 α hα q.date hqd)
    refine ⟨(region_mono hBsub).trans (region_base_subset_mask hqa ⟨y, r, hy, rfl⟩), fun x hx => ?_⟩
    have hq9 : ((n : ℕ) : ℝ) < q.date + 4 := by exact_mod_cast (by omega : n < q.date + 4)
    exact reach_of_base hd hqA hy (f := 2.1 + 0.01 * (((n + 1 + 1 : ℕ) : ℝ) - q.date))
      (by push_cast; linarith only [hq9]) hBsub hsub' hrad' hρ'
      (hreach _ (activeAfter_date_le hqA)) hx

end IsotropicDrift.Construction

end
