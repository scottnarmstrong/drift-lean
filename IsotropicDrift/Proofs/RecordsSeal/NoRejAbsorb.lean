/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RecordsSeal.CoreInvariant
import IsotropicDrift.Proofs.Repair.AbsorptionInputs
import IsotropicDrift.Proofs.RecordsSeal.NoRejectionCore
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.RecordsSeal.Geom
import IsotropicDrift.Proofs.RecordsSeal.RecordCount
import IsotropicDrift.Proofs.InductionStep.EventsLocal
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# `p.records`, step 3: no rejection in an absorption merge (Section 13)

In the absorption round `j` the inputs are the current balls, reset to weight one, and the balls
`B̄_{6 r̂_β}(x_β)` of the labels of generation `k = max(9, n-3) + j`. An input meeting `Y` is
retained: the inputs within the discard distance are current balls carrying records of the
window with raw clusters meeting `z + 58T□₀`, fewer than `5N`, and label balls with centers in
one cube of side `r_k`, at most `5(20 + N)`; the cap is `W₁ = 6·3^d(20 + N)`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

open IsotropicDrift.Construction.UpdateRecords

variable {d : ℕ}

/-- Distinct members of a family with pairwise disjoint ancestries which carry distinct marked
ancestors are injected into the marks: a counting tool. -/
theorem recordsSeal_card_le_of_ancestry {ι : Type*} {F : Set (MBall d ι)}
    (hdis : F.PairwiseDisjoint MBall.ancestry) (s : Finset (MBall d ι)) (hs : (↑s : Set (MBall d ι)) ⊆ F)
    (g : MBall d ι → ι) (hg : ∀ B ∈ s, g B ∈ B.ancestry) (t : Set ι) (ht : t.Finite)
    (hgt : ∀ B ∈ s, g B ∈ t) : s.card ≤ t.ncard := by
  classical
  have : s.card ≤ ht.toFinset.card := by
    refine Finset.card_le_card_of_injOn g (fun B hB => ht.mem_toFinset.mpr (hgt B hB)) ?_
    intro B hB B' hB' he
    by_contra hne
    have hd := hdis (hs hB) (hs hB') hne
    simp only [Function.onFun] at hd
    have h1 := hg B hB
    have h2 := hg B' hB'
    rw [he] at h1
    exact Set.disjoint_left.mp hd h1 h2
  rwa [← ncard_eq_toFinset_card t ht] at this

/-- The input family of the absorption round `j` (Section 13). -/
abbrev absorbInputs (c : RepairCtx d) (A : Set (Record d)) (n j : ℕ) : Set (CoreBall d) :=
  (fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' c.coresAfter A n j ∪
    {b | ∃ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + j ∧ b = RepairCtx.labelBall β}

/-- **No rejection, absorption** (Section 13): an input ball of the absorption round `j` meeting
`Rw` (a cube about `z`) is retained, in a ball containing its ancestry. -/
theorem recordsSeal_absorb_retained (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ}
    {u ui T Rw : ℝ} {N j : ℕ} (hn : 8 ≤ n) (hu : 0 ≤ u)
    (hA : ∀ q ∈ c.activeAfter n, c.IsRecord q) (hb : ∀ h, 0 < c.bRad h)
    (hIn : IsMergeInput u (c.coreInputs (c.activeAfter n) n))
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hLabel : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤ u)
    (hlab : LabelCountFive c.p.S (c.st n).labels)
    (hui : ui = (28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u)
    (hRw : 0 < Rw)
    (hc1 : Rw + 2 * ((c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n * ui + 4 * ui) ≤ 58 * T)
    (hc2 : (c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n * ui + 3 * ui <
      c.p.S.r (max 9 (n - 3) + j) / 2)
    (hNW : 5 * (N - 1) + 5 * (20 + N) ≤ c.p.capW1 n)
    (hcap : ∀ h, n ≤ h + 8 → h + 5 ≤ n + 1 → c.p.S.capN (h + 8) ≤ N)
    (hcapL : c.p.S.capN (max 9 (n - 3) + j + 3) ≤ N)
    (hcnt : ∀ h, h ≤ n → n ≤ h + 8 →
      {S | c.IsRawSites h S ∧
        (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty}.encard <
          c.p.S.capN (h + 8))
    {B : CoreBall d} (hB : B ∈ absorbInputs c (c.activeAfter n) n j)
    (hmeet : (B.carrier ∩ cube (latticePoint z) Rw).Nonempty) :
    ∃ M ∈ mergeOutput 6 (c.p.capW1 n) (absorbInputs c (c.activeAfter n) n j),
      B.carrier ⊆ M.carrier ∧ B.ancestry ⊆ M.ancestry := by
  classical
  set s0 : ℝ := (c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n * ui with hs0
  have hIj := (coresAfter_input_and_absorption c n hu hIn hH hLabel j).2
  rw [← hui] at hIj
  obtain ⟨y0, hy0B, hy0⟩ := hmeet
  obtain ⟨hfin, hcard⟩ := recordsSeal_relRecords_ncard_le c (E := cube (latticePoint z) (58 * T))
    hn hcap hcnt
  set k := max 9 (n - 3) + j with hk
  set Lk : Set (Label d) := {β ∈ (c.st n).labels | β.generation = k ∧
    β.center ∈ cube y0 (c.p.S.r k)} with hLk
  have hLkfin : Lk.Finite := finite_of_encard_le_coe (hlab k y0)
  have hLkcard : Lk.ncard ≤ 5 * (20 + N) := by
    have h1 : (Lk.ncard : ℕ∞) ≤ ((5 * (20 + c.p.S.capN (k + 3)) : ℕ) : ℕ∞) := by
      rw [hLkfin.cast_ncard_eq]; exact hlab k y0
    have h2 : Lk.ncard ≤ 5 * (20 + c.p.S.capN (k + 3)) := by exact_mod_cast h1
    have := hcapL
    omega
  have hu_all : ∀ B' ∈ absorbInputs c (c.activeAfter n) n j, B'.radius ≤ ui :=
    fun B' hB' => (hIj.1 B' hB').2.1
  refine recordsSeal_retained_of_count (by norm_num) hIj hB
    (fun B' => B'.weight = 1 ∧
      ((∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)), Sum.inl q ∈ B'.ancestry) ∨
       (∃ β ∈ Lk, B'.ancestry = {Sum.inr β}))) ?_ ?_
  · rintro B' hB' ⟨x, hx, z0, hz0, hxz0⟩
    have hxz : vecEuclideanNorm (x - z0) ≤ s0 := hxz0
    have hB'r : 0 ≤ B'.radius := (hIj.1 B' hB').1
    have hBr : 0 ≤ B.radius := (hIj.1 B hB).1
    have e2 : vecEuclideanNorm (z0 - y0) ≤ 2 * B.radius := recordsSeal_norm_le_of_mem hz0 hy0B
    rcases hB' with ⟨b', hb', rfl⟩ | ⟨β, hβ, hgen, rfl⟩
    · obtain ⟨⟨q, hq⟩, hall⟩ := recordsSeal_coresAfter_inv c hu hA hIn hH hLabel j hb'
      obtain ⟨hrec, h1, h2, hcl⟩ := hall q hq
      refine ⟨rfl, Or.inl ⟨q, ⟨hrec, h1, h2, ?_⟩, hq⟩⟩
      obtain ⟨kk, hkk⟩ := IsRecord.cluster_nonempty hrec.2 (hb q.date)
      refine ⟨kk, hkk, ?_⟩
      have hkB' : kk ∈ b'.carrier := hcl hkk
      have e1 : vecEuclideanNorm (kk - x) ≤ 2 * b'.radius := recordsSeal_norm_le_of_mem hkB' hx
      have t1 := norm_sub_triangle kk x y0
      have t2 := norm_sub_triangle x z0 y0
      have hb'r : b'.radius ≤ ui :=
        hu_all ({ b' with weight := 1 } : CoreBall d) (Or.inl ⟨b', hb', rfl⟩)
      have hBu : B.radius ≤ ui := hu_all B hB
      have e3 : vecEuclideanNorm (kk - y0) ≤ s0 + 4 * ui := by
        linarith only [t1, t2, e1, e2, hxz, hb'r, hBu]
      have hk' := recordsSeal_mem_cube_of_near hRw hy0 e3
      exact cube_subset_cube_of_le _ (by linarith only [hc1]) hk'
    · refine ⟨rfl, Or.inr ⟨β, ⟨hβ, hgen, ?_⟩, rfl⟩⟩
      have hxB' : x ∈ closedEBall β.center (6 * (cRad d * β.radius)) := hx
      have e1 : vecEuclideanNorm (x - β.center) ≤ 6 * (cRad d * β.radius) := hxB'
      have t1 := norm_sub_triangle β.center x y0
      have t2 := norm_sub_triangle x z0 y0
      have hb'r : 6 * (cRad d * β.radius) ≤ ui := hu_all _ (Or.inr ⟨β, hβ, hgen, rfl⟩)
      have hBu : B.radius ≤ ui := hu_all B hB
      have e1' : vecEuclideanNorm (β.center - x) ≤ 6 * (cRad d * β.radius) := by
        rw [vecEuclideanNorm_sub_comm]; exact e1
      rw [mem_cube_iff_dist (hierarchy_radius_pos c.p.S k)]
      have h3 : vecEuclideanNorm (β.center - y0) ≤ s0 + 3 * ui := by
        linarith only [t1, t2, e1', e2, hxz, hb'r, hBu]
      linarith only [dist_le_euclidean β.center y0, h3, hc2]
  · intro s hs'
    have hw : ∀ B' ∈ s, B'.weight = 1 := fun B' hB' => (hs' hB').2.1
    rw [Finset.sum_congr rfl hw, Finset.sum_const, smul_eq_mul, mul_one]
    have hsF : (↑s : Set (CoreBall d)) ⊆ absorbInputs c (c.activeAfter n) n j := fun B' hB' => (hs' hB').1
    set s₁ := s.filter (fun B' => ∃ q, Sum.inl q ∈ B'.ancestry) with hs₁
    set s₂ := s.filter (fun B' => ¬ ∃ q, Sum.inl q ∈ B'.ancestry) with hs₂
    have hsplit : s.card = s₁.card + s₂.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    -- the current balls
    have h1 : s₁.card ≤ 5 * (N - 1) := by
      let g : CoreBall d → Record d ⊕ Label d := fun B' =>
        if h : ∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)), Sum.inl q ∈ B'.ancestry
        then Sum.inl h.choose else Sum.inl ⟨0, ∅⟩
      have hg : ∀ B' ∈ s₁, ∃ q ∈ RelRecords c n (cube (latticePoint z) (58 * T)),
          Sum.inl q ∈ B'.ancestry := by
        intro B' hB'
        obtain ⟨hBs, q, hq⟩ := Finset.mem_filter.mp hB'
        rcases (hs' hBs).2.2 with ⟨q', hq', hq'a⟩ | ⟨β, -, hβ⟩
        · exact ⟨q', hq', hq'a⟩
        · rw [hβ] at hq
          cases mem_singleton_iff.mp hq
      have hcard' := recordsSeal_card_le_of_ancestry hIj.2.1 s₁
        (fun B' hB' => hsF (Finset.mem_filter.mp hB').1) g
        (fun B' hB' => by simp only [g, hg B' hB', ↓reduceDIte]; exact (hg B' hB').choose_spec.2)
        (Sum.inl '' RelRecords c n (cube (latticePoint z) (58 * T))) (hfin.image _)
        (fun B' hB' => by
          simp only [g, hg B' hB', ↓reduceDIte]
          exact ⟨_, (hg B' hB').choose_spec.1, rfl⟩)
      rw [ncard_image_of_injective _ Sum.inl_injective] at hcard'
      exact hcard'.trans hcard
    have h2 : s₂.card ≤ 5 * (20 + N) := by
      let g : CoreBall d → Record d ⊕ Label d := fun B' =>
        if h : ∃ β ∈ Lk, B'.ancestry = {Sum.inr β} then Sum.inr h.choose else Sum.inl ⟨0, ∅⟩
      have hg : ∀ B' ∈ s₂, ∃ β ∈ Lk, B'.ancestry = {Sum.inr β} := by
        intro B' hB'
        obtain ⟨hBs, hno⟩ := Finset.mem_filter.mp hB'
        rcases (hs' hBs).2.2 with ⟨q', -, hq'a⟩ | ⟨β, hβ, hanc⟩
        · exact absurd ⟨q', hq'a⟩ hno
        · exact ⟨β, hβ, hanc⟩
      have hgm : ∀ B' (hB' : B' ∈ s₂), g B' = Sum.inr (hg B' hB').choose := by
        intro B' hB'
        simp only [g, hg B' hB', ↓reduceDIte]
      have hcard' := recordsSeal_card_le_of_ancestry hIj.2.1 s₂
        (fun B' hB' => hsF (Finset.mem_filter.mp hB').1) g
        (fun B' hB' => by
          rw [hgm B' hB']
          exact (Set.ext_iff.mp (hg B' hB').choose_spec.2 _).mpr (mem_singleton _))
        (Sum.inr '' Lk) (hLkfin.image _)
        (fun B' hB' => by rw [hgm B' hB']; exact ⟨_, (hg B' hB').choose_spec.1, rfl⟩)
      rw [ncard_image_of_injective _ Sum.inr_injective] at hcard'
      exact hcard'.trans hLkcard
    omega

/-- **One absorption round** (Section 13): a current ball meeting `Rw` is contained, with its
ancestry, in a ball of the next round; so is every ball `B̄_{6 r̂_β}(x_β)` of the generation of the
round that meets it. The hypotheses of `recordsSeal_absorb_retained` hold for `Rw + 4 ui`. -/
theorem recordsSeal_absorb_step (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ}
    {u ui T Rw : ℝ} {N j : ℕ} (hn : 8 ≤ n) (hu : 0 ≤ u)
    (hA : ∀ q ∈ c.activeAfter n, c.IsRecord q) (hb : ∀ h, 0 < c.bRad h)
    (hIn : IsMergeInput u (c.coreInputs (c.activeAfter n) n))
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hLabel : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤ u)
    (hlab : LabelCountFive c.p.S (c.st n).labels)
    (hui : ui = (28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u)
    (hRw : 0 < Rw)
    (hc1 : Rw + 4 * ui + 2 * ((c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n * ui + 4 * ui) ≤
      58 * T)
    (hc2 : (c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n * ui + 3 * ui <
      c.p.S.r (max 9 (n - 3) + j) / 2)
    (hNW : 5 * (N - 1) + 5 * (20 + N) ≤ c.p.capW1 n)
    (hcap : ∀ h, n ≤ h + 8 → h + 5 ≤ n + 1 → c.p.S.capN (h + 8) ≤ N)
    (hcapL : c.p.S.capN (max 9 (n - 3) + j + 3) ≤ N)
    (hcnt : ∀ h, h ≤ n → n ≤ h + 8 →
      {S | c.IsRawSites h S ∧
        (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty}.encard <
          c.p.S.capN (h + 8))
    {b : CoreBall d} (hbA : b ∈ c.coresAfter (c.activeAfter n) n j)
    (hmeet : (b.carrier ∩ cube (latticePoint z) Rw).Nonempty) :
    ∃ b' ∈ c.coresAfter (c.activeAfter n) n (j + 1), b.carrier ⊆ b'.carrier ∧
      b.ancestry ⊆ b'.ancestry ∧
      ∀ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + j →
        ((RepairCtx.labelBall β).carrier ∩ b.carrier).Nonempty →
          (RepairCtx.labelBall β).carrier ⊆ b'.carrier ∧ Sum.inr β ∈ b'.ancestry := by
  have hIj := (coresAfter_input_and_absorption c n hu hIn hH hLabel j).2
  rw [← hui] at hIj
  have hw : ∀ B ∈ absorbInputs c (c.activeAfter n) n j, 1 ≤ B.weight :=
    fun B hB => (hIj.1 B hB).2.2.1
  have hu_all : ∀ B' ∈ absorbInputs c (c.activeAfter n) n j, B'.radius ≤ ui :=
    fun B' hB' => (hIj.1 B' hB').2.1
  set b₁ : CoreBall d := { b with weight := 1 } with hb₁
  have hb₁F : b₁ ∈ absorbInputs c (c.activeAfter n) n j := Or.inl ⟨b, hbA, rfl⟩
  obtain ⟨M, hM, hsub, hanc⟩ := recordsSeal_absorb_retained c (T := T) (Rw := Rw) hn hu hA hb hIn
    hH hLabel hlab hui hRw (by linarith only [hc1, hRw, (hIj.1 b₁ hb₁F).1, hu_all b₁ hb₁F]) hc2 hNW hcap hcapL hcnt
    hb₁F hmeet
  obtain ⟨⟨q, hq⟩, -⟩ := recordsSeal_coresAfter_inv c hu hA hIn hH hLabel j hbA
  have hMb : M ∈ c.coresAfter (c.activeAfter n) n (j + 1) :=
    ⟨hM, q, hanc hq⟩
  refine ⟨M, hMb, hsub, hanc, fun β hβ hgen hmeetβ => ?_⟩
  obtain ⟨y, hyL, hyb⟩ := hmeetβ
  have hLF : RepairCtx.labelBall β ∈ absorbInputs c (c.activeAfter n) n j :=
    Or.inr ⟨β, hβ, hgen, rfl⟩
  obtain ⟨y0, hy0b, hy0⟩ := hmeet
  have hyc : y ∈ cube (latticePoint z) (Rw + 2 * (2 * ui)) := by
    refine recordsSeal_mem_cube_of_near hRw hy0 ?_
    have := recordsSeal_norm_le_of_mem hyb hy0b
    linarith only [this, hu_all b₁ hb₁F]
  obtain ⟨M', hM', hsub', hanc'⟩ := recordsSeal_absorb_retained c (T := T) (Rw := Rw + 4 * ui)
    hn hu hA hb hIn hH hLabel hlab hui (by linarith only [hRw, hu_all b₁ hb₁F, (hIj.1 b₁ hb₁F).1])
    hc1 hc2 hNW hcap hcapL hcnt hLF ⟨y, hyL, by convert hyc using 2; ring⟩
  have hMM : M = M' := recordsSeal_same_retained (by norm_num) hw hM hM' hsub hsub' ⟨y, hyb, hyL⟩
  subst hMM
  exact ⟨hsub', hanc' (mem_singleton _)⟩

end IsotropicDrift.Construction.RecordsSeal

end
