/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.InductionStep.EventsLocal

/-!
# `p.records`, step 8: `𝒫_n^- ∩ (z + 32T□₀) ⊆ ⋃𝒫_t ∪ 𝒩_t` (Section 13)

Let `x ∈ I_n(B_q(t))`, `q` active after output `n`. If `q` is active after output `t`, its base
continues and by rebuilding each hole incident to it lies in `𝒩_t` or in `I_t(B_q(t))`. If `q` lies
in the ancestry of an admitted group, `I_n(B_q(t)) ⊆ c ⊆ 𝒩_t` for its core `c`. Otherwise `h_q = t - 9`
and `q` lies in a core of a qualifying candidate `α`, which is vetoed (for otherwise its group,
centered in `z + 33T□₀`, would be admitted and `q` would lie in its ancestry), so
`I_n(B_q(t)) ⊆ B_{6 r̂_α}(x_α)` lies in the region of an omission.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- **Inclusion of a region of the mask** (Section 13): `I_n(B_q(t))`, meeting `z + 32T□₀`, lies in
`⋃𝒫_t ∪ 𝒩_t`. -/
theorem recordsSeal_region_subset (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ} {T : ℝ}
    (hn9 : 9 ≤ n + 1) (hT : 0 ≤ T)
    (hreb1 : ∀ D ∈ c.holes n, Disjoint D.carrier (⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
      eBall α.center (3.2 * (cRad d * α.radius))) → D ∈ c.holes (n + 1))
    (hreb2 : ∀ D ∈ c.holes n, (D.carrier ∩ ⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
      eBall α.center (3.2 * (cRad d * α.radius))).Nonempty → D.carrier ⊆ c.newRegion n)
    (hRcore : ∀ q ∈ c.activeAfter n, n + 1 ≤ q.date + 9 → q.date + 5 ≤ n + 1 →
      ∀ B, c.IsBase q (n + 1) B → (c.regionAt n B ∩ cube (latticePoint z) (36 * T)).Nonempty →
        ∃ co ∈ c.cores (c.activeAfter n) n, Sum.inl q ∈ co.ancestry ∧
          c.regionAt n B ⊆ co.carrier)
    (hcand : ∀ co ∈ c.cores (c.activeAfter n) n,
      (co.carrier ∩ cube (latticePoint z) (36 * T)).Nonempty →
        ∃ α' ∈ c.candidates (c.activeAfter n) n, co ∈ α'.ancestry)
    (hcsub : ∀ α' ∈ c.candidates (c.activeAfter n) n, ∀ co ∈ α'.ancestry,
      co.carrier ⊆ α'.carrier)
    (hpos : ∀ α ∈ c.candidates (c.activeAfter n) n, 0 < α.radius) (hcRad : 2 ≤ cRad d)
    (hcodisj : ∀ co ∈ c.cores (c.activeAfter n) n, ∀ co' ∈ c.cores (c.activeAfter n) n,
      co ≠ co' → Disjoint co.ancestry co'.ancestry)
    (hgdate : ∀ γ ∈ c.admitted n, ∀ q ∈ groupRecords γ, q.date + 5 ≤ n + 1)
    (hgcand : ∀ γ ∈ c.admitted n, ∀ α ∈ γ.ancestry, α ∈ c.candidates (c.activeAfter n) n)
    (hgcores : ∀ γ ∈ c.admitted n, ∀ co ∈ groupCores γ, co ∈ c.cores (c.activeAfter n) n)
    (hgroup : ∀ α' ∈ c.candidates (c.activeAfter n) n, Qualifies n α' →
      (¬ ∃ q, c.Vetoes (c.activeAfter n) n q α') →
      (α'.carrier ∩ cube (latticePoint z) (32 * T)).Nonempty →
        ∃ γ ∈ c.admitted n, α' ∈ γ.ancestry)
    {q : Record d} (hq : q ∈ c.activeAfter n) {B : Set (PDE.Vec d)} (hB : c.IsBase q (n + 1) B)
    {x₀ : PDE.Vec d} (hx₀B : x₀ ∈ c.regionAt n B) (hx₀z : x₀ ∈ cube (latticePoint z) (32 * T)) :
    c.regionAt n B ⊆ pendingMaterial (c.holes (n + 1)) (c.pendingNext n) ∪ c.newRegion n := by
  intro x hxB
  have hxz36 : x₀ ∈ cube (latticePoint z) (36 * T) :=
    cube_subset_cube_of_le _ (by linarith only [hT]) hx₀z
  have hqr := UpdateRecords.activeAfter_record hq
  have hdisjiff : ∀ D : Hole d, ¬ Disjoint D.carrier (⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
      eBall α.center (3.2 * (cRad d * α.radius))) → (D.carrier ∩ ⋃ γ ∈ c.admitted n,
        ⋃ α ∈ γ.ancestry, eBall α.center (3.2 * (cRad d * α.radius))).Nonempty := fun D h => by
    by_contra h'
    exact h (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h'))
  have hballsub : ∀ α ∈ c.candidates (c.activeAfter n) n, ∀ s : ℝ, 1 ≤ s →
      α.carrier ⊆ eBall α.center (s * (cRad d * α.radius)) := by
    intro α hα s hs w hw
    have hw' : vecEuclideanNorm (w - α.center) ≤ α.radius := hw
    change vecEuclideanNorm (w - α.center) < s * (cRad d * α.radius)
    have h0 := hpos α hα
    have h2 : 2 ≤ s * cRad d := by nlinarith only [hcRad, hs]
    have h3 : α.radius < s * (cRad d * α.radius) := by nlinarith only [h2, h0]
    linarith only [hw', h3]
  by_cases hs : q ∈ c.stays n
  · -- `q` continues: its base is pending
    obtain ⟨y, r, hy, rfl⟩ := hB
    have he : (⟨PendingKind.cont, q, y, (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r⟩ :
        PendingEntry d) ∈ c.pendingNext n :=
      Or.inl ⟨q, hs, y, r, hy, rfl⟩
    simp only [RepairCtx.regionAt, region, mem_union, mem_iUnion, exists_prop] at hxB
    rcases hxB with hxB | ⟨D, hD, hne, hxD⟩
    · left
      refine mem_iUnion₂.mpr ⟨_, he, ?_⟩
      simp only [region, mem_union]
      exact Or.inl hxB
    · by_cases hdis : Disjoint D.carrier (⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
          eBall α.center (3.2 * (cRad d * α.radius)))
      · left
        refine mem_iUnion₂.mpr ⟨_, he, ?_⟩
        simp only [region, mem_union, mem_iUnion, exists_prop]
        exact Or.inr ⟨D, hreb1 D hD hdis, hne, hxD⟩
      · right
        exact hreb2 D hD (hdisjiff D hdis) hxD
  · by_cases hgr : ∃ γ ∈ c.admitted n, q ∈ groupRecords γ
    · -- `q` lies in the ancestry of an admitted group
      right
      obtain ⟨γ, hγ, hqγ⟩ := hgr
      obtain ⟨co, hco, hqco, hsub⟩ := hRcore q hq (by have := hqr.2.2; omega)
        (hgdate γ hγ q hqγ) B hB ⟨x₀, hx₀B, hxz36⟩
      obtain ⟨co', hco', hqco'⟩ := hqγ
      have hcc : co = co' := by
        by_contra hne
        exact Set.disjoint_left.mp (hcodisj co hco co' (hgcores γ hγ co' hco') hne) hqco hqco'
      subst hcc
      obtain ⟨α, hα, hcoα⟩ := mem_iUnion₂.mp hco'
      have hαc := hgcand γ hγ α hα
      have hx3 := hballsub α hαc 3.5 (by norm_num) (hcsub α hαc co hcoα (hsub hxB))
      exact mem_iUnion₂.mpr ⟨γ, hγ, mem_iUnion₂.mpr ⟨α, hα, hx3⟩⟩
    · -- `q` expires at output `t`
      have hexp : n + 1 = q.date + 9 := by
        by_contra hne
        apply hs
        refine ⟨hq, by have := hqr.2.2; omega, fun γ hγ hqγ => hgr ⟨γ, hγ, hqγ⟩⟩
      obtain ⟨co, hco, hqco, hsub⟩ := hRcore q hq (by omega) (by omega) B hB ⟨x₀, hx₀B, hxz36⟩
      have hxco : x ∈ co.carrier := hsub hxB
      have hx₀co : x₀ ∈ co.carrier := hsub hx₀B
      obtain ⟨α', hα', hcoα'⟩ := hcand co hco ⟨x₀, hx₀co, hxz36⟩
      have hQ : Qualifies n α' := ⟨co, hcoα', q, hqco, by omega⟩
      have hxα' : x ∈ α'.carrier := hcsub α' hα' co hcoα' hxco
      by_cases hv : ∃ q', c.Vetoes (c.activeAfter n) n q' α'
      · left
        obtain ⟨q', hq'⟩ := hv
        have he : (⟨PendingKind.omit, q', α'.center, 6 * (cRad d * α'.radius)⟩ :
            PendingEntry d) ∈ c.pendingNext n :=
          Or.inr ⟨hn9, α', hα', hQ, q', hq', rfl⟩
        refine mem_iUnion₂.mpr ⟨_, he, ?_⟩
        simp only [region, mem_union]
        exact Or.inl (hballsub α' hα' 6 (by norm_num) hxα')
      · exfalso
        obtain ⟨γ, hγ, hαγ⟩ := hgroup α' hα' hQ hv ⟨x₀, hcsub α' hα' co hcoα' hx₀co, hx₀z⟩
        exact hgr ⟨γ, hγ, co, mem_iUnion₂.mpr ⟨α', hαγ, hcoα'⟩, hqco⟩

end IsotropicDrift.Construction.RecordsSeal

end
