/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Proofs.UpdateCompetitor.StripVolume

/-!
# The strip of the mask `𝒫_n^-` (Section 11) from (R5)

The hypotheses `hcard` and `hbase` below are the first and third clauses of (R5)
(Section 11; `update_record_bases`), and `hS` is its last clause.  They give
`|Σ_H^+ ∩ U| ≤ C(d) N_{n+8} H S^{d-1}` for the mask of the construction.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

/-- **`|Σ_H^+ ∩ U| ≤ C N_{n+8} H S^{d-1}`** (Section 11) for the mask, from (R5). -/
theorem exists_cmp_volume_strip_mask_le (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : RepairCtx d) (n : ℕ) (z z0 : Fin d → ℤ) {H S : ℝ},
      0 < H → H ≤ S → c.p.S.r n ^ (1 - c.p.K.tau c.p.α) ≤ H →
      0 ≤ c.p.S.r n →
      eBall (latticePoint z0) (6 * S + 10 * Real.sqrt d * H + H) ⊆
        cube (latticePoint z) (54 * c.p.S.r (n + 1)) →
      {B : Set (Vec d) | (∃ q ∈ c.activeAfter n, c.IsBase q (n + 1) B) ∧
          (B ∩ cube (latticePoint z) (54 * c.p.S.r (n + 1))).Nonempty}.encard <
        ((9 * c.p.S.capN (n + 8) : ℕ) : ℕ∞) →
      (∀ q ∈ c.activeAfter n, ∀ B, c.IsBase q (n + 1) B →
        (∃ (y : Vec d) (ρ : ℝ), B = eBall y ρ ∧ 0 ≤ ρ ∧ ρ ≤ 2.2 * c.aRad n) ∧
        ∀ D ∈ c.holes n, (eBall D.rootCenter (1.85 * D.rootRadius) ∩ B).Nonempty →
          (∀ x ∈ D.carrier, ∃ u ∈ B, vecEuclideanNorm (x - u) ≤ 2.86 * D.rootRadius) ∧
            2.86 * D.rootRadius ≤ c.p.S.r n ^ (1 - c.p.K.tau c.p.α)) →
      2.2 * c.aRad n ≤ S →
      volume (cmpSigmaHPlus (eBall (latticePoint z0) (6 * S)) (c.mask n) H ∩
          eBall (latticePoint z0) (6 * S)) ≤
        ENNReal.ofReal (C * (c.p.S.capN (n + 8) : ℝ) * H * S ^ (d - 1)) := by
  classical
  obtain ⟨C, hC, h⟩ := exists_cmp_volume_strip_le d hd
  refine ⟨9 * C, by positivity, ?_⟩
  intro c n z z0 H S hH hHS htH hr hU hcard hbase hAS
  set t := c.p.S.r n ^ (1 - c.p.K.tau c.p.α) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hr _
  set Q := cube (latticePoint z) (54 * c.p.S.r (n + 1)) with hQ
  set 𝔅 : Set (Set (Vec d)) := {B | (∃ q ∈ c.activeAfter n, c.IsBase q (n + 1) B) ∧
      (B ∩ Q).Nonempty} with h𝔅
  have hfin : 𝔅.Finite := finite_of_encard_le_coe hcard.le
  have hcardN : hfin.toFinset.card + 1 ≤ 9 * c.p.S.capN (n + 8) := by
    have h' := hcard
    rw [← hfin.cast_ncard_eq, ENat.natCast_lt_natCast, ncard_eq_toFinset_card _ hfin] at h'
    omega
  have hform : ∀ B : Set (Vec d), ∃ q : Vec d × ℝ, B ∈ 𝔅 →
      B = eBall q.1 q.2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 2.2 * c.aRad n := by
    intro B
    by_cases hB : B ∈ 𝔅
    · obtain ⟨q, hq, hqB⟩ := hB.1
      obtain ⟨y, ρ, h1, h2, h3⟩ := (hbase q hq B hqB).1
      exact ⟨(y, ρ), fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨(0, 0), fun h' => absurd h' hB⟩
  choose q hq using hform
  have hmem (B : Set (Vec d)) (hB : B ∈ hfin.toFinset) : B ∈ 𝔅 := hfin.mem_toFinset.mp hB
  have hE : ∀ B ∈ hfin.toFinset, eBall (q B).1 (q B).2 ⊆ c.regionAt n B ∧
      c.regionAt n B ⊆ closedEBall (q B).1 ((q B).2 + t) := by
    intro B hB
    obtain ⟨h1, -, -⟩ := hq B (hmem B hB)
    obtain ⟨r, hr', hrB⟩ := (hmem B hB).1
    refine ⟨fun x hx => Or.inl (h1 ▸ hx), ?_⟩
    rintro x (hx | hx)
    · rw [h1] at hx
      exact (le_of_lt hx).trans (le_add_of_nonneg_right ht0)
    · obtain ⟨D, hD, hx'⟩ := mem_iUnion₂.mp hx
      obtain ⟨hne, hxD⟩ := mem_iUnion.mp hx'
      obtain ⟨hpro, hle⟩ := (hbase r hr' B hrB).2 D hD hne
      obtain ⟨u, huB, hxu⟩ := hpro x hxD
      rw [h1] at huB
      have huB' : vecEuclideanNorm (u - (q B).1) < (q B).2 := huB
      have htri := vecEuclideanNorm_add_le (x - u) (u - (q B).1)
      rw [sub_add_sub_cancel] at htri
      change vecEuclideanNorm (x - (q B).1) ≤ (q B).2 + t
      linarith only [htri, hxu, hle, huB']
  have hP : c.mask n ∩ eBall (latticePoint z0) (6 * S + 10 * Real.sqrt d * H) =
      (⋃ B ∈ hfin.toFinset, c.regionAt n B) ∩
        eBall (latticePoint z0) (6 * S + 10 * Real.sqrt d * H) := by
    ext x
    constructor
    · rintro ⟨⟨r, hr', B, hrB, hxB⟩, hxV⟩
      refine ⟨mem_iUnion₂.mpr ⟨B, hfin.mem_toFinset.mpr ⟨⟨r, hr', hrB⟩, ?_⟩, hxB⟩, hxV⟩
      have hxV' : vecEuclideanNorm (x - latticePoint z0) < 6 * S + 10 * Real.sqrt d * H := hxV
      rcases hxB with hx | hx
      · refine ⟨x, hx, hU ?_⟩
        exact hxV'.trans (lt_add_of_pos_right _ hH)
      · obtain ⟨D, hD, hx'⟩ := mem_iUnion₂.mp hx
        obtain ⟨hne, hxD⟩ := mem_iUnion.mp hx'
        obtain ⟨hpro, hle⟩ := (hbase r hr' B hrB).2 D hD hne
        obtain ⟨u, huB, hxu⟩ := hpro x hxD
        refine ⟨u, huB, hU ?_⟩
        have htri := vecEuclideanNorm_add_le (u - x) (x - latticePoint z0)
        rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm u x] at htri
        change vecEuclideanNorm (u - latticePoint z0) < 6 * S + 10 * Real.sqrt d * H + H
        linarith only [htri, hxu, hle, htH, hxV']
    · rintro ⟨hx, hxV⟩
      obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
      obtain ⟨r, hr', hrB⟩ := (hmem B hB).1
      exact ⟨⟨r, hr', B, hrB, hxB⟩, hxV⟩
  have hmain := h hH hHS ht0 htH (Set (Vec d)) (latticePoint z0) (c.mask n) hfin.toFinset
    (fun B => (q B).1) (fun B => (q B).2) (c.regionAt n)
    (fun B hB => ⟨(hq B (hmem B hB)).2.1, (hq B (hmem B hB)).2.2.trans hAS⟩) hE hP
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hS : 0 ≤ S := (hH.trans_le hHS).le
  have h1 : (hfin.toFinset.card : ℝ) + 1 ≤ 9 * (c.p.S.capN (n + 8) : ℝ) := by
    exact_mod_cast hcardN
  calc C * ((hfin.toFinset.card : ℝ) + 1) * H * S ^ (d - 1)
      ≤ C * (9 * (c.p.S.capN (n + 8) : ℝ)) * H * S ^ (d - 1) := by
        have hH0 := hH.le
        gcongr
    _ = 9 * C * (c.p.S.capN (n + 8) : ℝ) * H * S ^ (d - 1) := by ring

end IsotropicDrift.UpdateCompetitor
