/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.Probability.ContactRecords

/-!
# The old pending material lies in the mask (Section 11, record (R1))
-/

public section

open Set PDE

namespace IsotropicDrift.Construction.UpdateRecords

open IsotropicDrift.Construction

variable {d : ℕ}

/-- If the regions of `B₁` and of `B_s(a)` meet, then every point of `B_s(a)` is within
`2s + 3.7ρ` of `B₁`, for disjoint holes contained in the `1.85`-dilations of root balls of radius
at most `ρ`. -/
private theorem region_reach {D : Set (Hole d)} {B₁ : Set (Vec d)} {a : Vec d} {s ρ : ℝ}
    (hdisj : ∀ D₁ ∈ D, ∀ D₂ ∈ D, (D₁.carrier ∩ D₂.carrier).Nonempty → D₁ = D₂)
    (hsub : ∀ E ∈ D, E.carrier ⊆ eBall E.rootCenter (1.85 * E.rootRadius))
    (hrad : ∀ E ∈ D, E.rootRadius ≤ ρ) (hρ : 0 ≤ ρ)
    (hmeet : (region D B₁ ∩ region D (eBall a s)).Nonempty) {x : Vec d} (hx : x ∈ eBall a s) :
    ∃ y ∈ B₁, vecEuclideanNorm (x - y) ≤ 2 * s + 3.7 * ρ := by
  have hx' : vecEuclideanNorm (x - a) < s := hx
  -- two points of the ball `B_s(a)`
  have hball : ∀ w ∈ eBall a s, vecEuclideanNorm (x - w) ≤ 2 * s := fun w hw => by
    have hw' : vecEuclideanNorm (w - a) < s := hw
    have h := norm_sub_triangle x a w
    rw [vecEuclideanNorm_sub_comm a w] at h
    linarith only [h, hx', hw']
  -- two points of a `1.85`-dilated root ball
  have hhole : ∀ E ∈ D, ∀ u ∈ eBall E.rootCenter (1.85 * E.rootRadius),
      ∀ v ∈ eBall E.rootCenter (1.85 * E.rootRadius), vecEuclideanNorm (u - v) ≤ 3.7 * ρ := by
    intro E hE u hu v hv
    have hu' : vecEuclideanNorm (u - E.rootCenter) < 1.85 * E.rootRadius := hu
    have hv' : vecEuclideanNorm (v - E.rootCenter) < 1.85 * E.rootRadius := hv
    have h := norm_sub_triangle u E.rootCenter v
    rw [vecEuclideanNorm_sub_comm E.rootCenter v] at h
    linarith only [h, hu', hv', hrad E hE]
  have hsplit : ∀ (B : Set (Vec d)) (u : Vec d), u ∈ region D B → u ∈ B ∨
      ∃ E ∈ D, (eBall E.rootCenter (1.85 * E.rootRadius) ∩ B).Nonempty ∧ u ∈ E.carrier := by
    intro B u hu
    rcases hu with hu | hu
    · exact Or.inl hu
    · obtain ⟨E, hE, hu⟩ := mem_iUnion₂.mp hu
      obtain ⟨hne, hu⟩ := mem_iUnion.mp hu
      exact Or.inr ⟨E, hE, hne, hu⟩
  obtain ⟨u, hu₁, hu₂⟩ := hmeet
  have h37 : 0 ≤ 3.7 * ρ := by positivity
  rcases hsplit _ _ hu₁ with h₁ | ⟨E₁, hE₁, ⟨v, hvE, hvB⟩, huE₁⟩ <;>
    rcases hsplit _ _ hu₂ with h₂ | ⟨E₂, hE₂, ⟨w, hwE, hwB⟩, huE₂⟩
  · exact ⟨u, h₁, (hball u h₂).trans (by linarith only [h37])⟩
  · refine ⟨u, h₁, ?_⟩
    have h := norm_sub_triangle x w u
    linarith only [h, hball w hwB, hhole E₂ hE₂ w hwE u (hsub E₂ hE₂ huE₂)]
  · refine ⟨v, hvB, ?_⟩
    have h := norm_sub_triangle x u v
    linarith only [h, hball u h₂, hhole E₁ hE₁ u (hsub E₁ hE₁ huE₁) v hvE]
  · obtain rfl := hdisj E₁ hE₁ E₂ hE₂ ⟨u, huE₁, huE₂⟩
    refine ⟨v, hvB, ?_⟩
    have h := norm_sub_triangle x w v
    linarith only [h, hball w hwB, hhole E₁ hE₁ w hwE v hvE]

/-- The region is monotone in the set. -/
theorem region_mono {D : Set (Hole d)} {A B : Set (Vec d)} (h : A ⊆ B) :
    region D A ⊆ region D B := by
  refine union_subset (h.trans subset_union_left) ?_
  refine iUnion₂_subset fun E hE => iUnion_subset fun hne => ?_
  refine subset_union_of_subset_right ?_ _
  exact subset_iUnion₂_of_subset E hE
    (subset_iUnion_of_subset (hne.mono (inter_subset_inter_right _ h)) Subset.rfl)

variable {c : RepairCtx d}

/-- The region of a base of an active record lies in the mask. -/
theorem region_base_subset_mask {n : ℕ} {q : Record d} (hq : q ∈ c.activeAfter n)
    {B : Set (Vec d)} (hB : c.IsBase q (n + 1) B) : c.regionAt n B ⊆ c.mask n :=
  fun _ hx => ⟨q, hq, B, hB, hx⟩

/-- **(R1), continuing records.** A continuing entry of `𝒫_{m+1}` has an owner active after
output `m + 1`, and `B_q(m+1) ⊆ B_q(m+2)`. -/
theorem region_continuing_subset_mask {m : ℕ} {e : PendingEntry d} (he : e ∈ c.continuing m) :
    c.regionAt (m + 1) (eBall e.baseCenter e.baseRadius) ⊆ c.mask (m + 1) := by
  obtain ⟨q, hq, y, r, hy, rfl⟩ := he
  have hqa : q ∈ c.activeAfter (m + 1) := stays_subset_activeAfter hq
  have hr : 0 ≤ r := by
    obtain ⟨x, hx⟩ := IsRawSites.nonempty (activeAfter_record hqa).1.1
    by_contra! hr
    have hb : c.bRad q.date ≤ 0 := by
      by_contra! hb
      have h : vecEuclideanNorm (x - y) ≤ r :=
        hy.1 (eBall_subset_clusterSet hx (mem_eBall_self hb))
      linarith only [h, hr, vecEuclideanNorm_nonneg (x - y)]
    have h₁ : ∀ r' : ℝ, c.cluster q ⊆ closedEBall y r' := fun r' z hz => by
      obtain ⟨w, _, hzw⟩ := mem_iUnion₂.mp hz
      have hzw' : vecEuclideanNorm (z - w) < c.bRad q.date := hzw
      exact absurd hzw' (not_lt.mpr (hb.trans (vecEuclideanNorm_nonneg _)))
    have h := hy.2 y (r - 1) (h₁ _)
    linarith only [h]
  refine (region_mono ?_).trans (region_base_subset_mask hqa
    ⟨y, r, hy, rfl⟩)
  intro x hx
  have hx' : vecEuclideanNorm (x - y) < (2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - q.date)) * r := hx
  change vecEuclideanNorm (x - y) < (2.1 + 0.01 * (((m + 1 + 1 : ℕ) : ℝ) - q.date)) * r
  refine hx'.trans_le (mul_le_mul_of_nonneg_right ?_ hr)
  push_cast
  linarith only

/-- **(R1), omissions.** An omission of `𝒫_{m+1}` has base `B_{6 r̂_α}(x_α)`, protruding from
`B_q(m+1)` by at most `12 r̂_α + 3.7 ρ ≤ .01 r'_q`. -/
theorem region_omission_subset_mask {m : ℕ} {ρ : ℝ} (hd : 0 < d)
    (hH : IsAdmissibleHierarchy c.p.S m (c.st m).labels)
    (hr : ∀ h, 0 < c.p.S.r h)
    (hdisj : ∀ D₁ ∈ c.holes m, ∀ D₂ ∈ c.holes m, (D₁.carrier ∩ D₂.carrier).Nonempty → D₁ = D₂)
    (hsub : ∀ E ∈ c.holes m, E.carrier ⊆ eBall E.rootCenter (1.85 * E.rootRadius))
    (hrad : ∀ E ∈ c.holes m, E.rootRadius ≤ ρ) (hρ : 0 ≤ ρ)
    (hsize : 9 ≤ m + 1 → ∀ α ∈ c.candidates (c.activeAfter m) m,
      ∀ h, m + 1 ≤ h + 4 → h ≤ m → 12 * (cRad d * α.radius) + 3.7 * ρ ≤ 0.01 * c.bRad h)
    {e : PendingEntry d} (he : e ∈ c.omissions m) :
    c.regionAt (m + 1) (eBall e.baseCenter e.baseRadius) ⊆ c.mask (m + 1) := by
  obtain ⟨h9, α, hα, _, q, ⟨hqA, hqd, B, ⟨y, r, hy, rfl⟩, hmeet⟩, rfl⟩ := he
  have hq := activeAfter_record hqA
  have hnot : ∀ γ ∈ c.admitted m, q ∉ groupRecords γ := fun γ hγ hqγ => by
    have h := ((contactGroup_records (c := c) hd hH hγ).2.2 q hqγ).2.2
    omega
  have hqS : q ∈ c.stays m := ⟨hqA, hqd.trans_lt (by omega), hnot⟩
  have hqa : q ∈ c.activeAfter (m + 1) := stays_subset_activeAfter hqS
  refine (region_mono fun x hx => ?_).trans (region_base_subset_mask hqa ⟨y, r, hy, rfl⟩)
  have hb : 0 < c.bRad q.date := bRad_pos c hd _ (hr _)
  have hbr := IsRecord.bRad_le_radius hd hq.1 hb hy
  have hs := hsize h9 α hα q.date hqd hq.2.1
  obtain ⟨y', hy', hxy⟩ := region_reach (a := α.center) (s := 6 * (cRad d * α.radius))
    hdisj hsub hrad hρ hmeet hx
  have hy'' : vecEuclideanNorm (y' - y) < (2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - q.date)) * r := hy'
  change vecEuclideanNorm (x - y) < (2.1 + 0.01 * (((m + 1 + 1 : ℕ) : ℝ) - q.date)) * r
  have htri := norm_sub_triangle x y' y
  have he : (2.1 + 0.01 * (((m + 1 + 1 : ℕ) : ℝ) - q.date)) * r =
      (2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - q.date)) * r + 0.01 * r := by
    push_cast
    ring
  rw [he]
  linarith only [htri, hxy, hy'', hs, hbr]

end IsotropicDrift.Construction.UpdateRecords
