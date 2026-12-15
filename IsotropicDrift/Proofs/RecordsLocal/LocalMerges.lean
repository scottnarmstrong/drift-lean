/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsLocal.LocalSearch
import IsotropicDrift.Proofs.RecordsLocal.LocalRecords
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Mask
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.RepairConseq.Scales

/-!
# Cores, candidates and groups near a set (Section 13)

The cores, the candidates, their vetoes and the groups of the step `n → n + 1` near `U` are the
same for two histories agreeing near `U`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace RecordsAgree

variable {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n : ℕ} (A : RecordsAgree c c' U n)

include A

omit A in
private theorem recLoc_activeInput_near (A : RecordsAgree c c' U n) {s : ℝ}
    (hs : s ≤ c.p.S.r (n + 1)) {b : CoreBall d}
    (hb : b ∈ c.coreInputs (c.activeAfter n) n) (hnear : ∃ x ∈ b.carrier, RecNear U s x) :
    b ∈ c'.coreInputs (c'.activeAfter n) n := by
  obtain ⟨q, hq, h9, h5, y, r, hball, rfl⟩ := hb
  obtain ⟨x, hx, hxn⟩ := hnear
  have hx' : PDE.vecEuclideanNorm (x - y) ≤ 2.3 * r := hx
  obtain ⟨hrec, hdate, _⟩ := UpdateRecords.activeAfter_record hq
  have hbpos := A.bRad_pos_of q.date
  obtain ⟨p, hp⟩ := UpdateRecords.IsRecord.cluster_nonempty hrec hbpos
  have hp' : PDE.vecEuclideanNorm (p - y) ≤ r := hball.1 hp
  have hrA := UpdateRecords.IsRecord.radius_le_aRad hrec hbpos hball
  have hA := A.aRad_le hdate
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hpx : PDE.vecEuclideanNorm (p - x) ≤ 3.3 * r := by
    have htri := norm_sub_triangle p y x
    rw [PDE.vecEuclideanNorm_sub_comm y x] at htri
    linarith only [htri, hp', hx']
  have hpn : RecNear U (1.5 * c.p.S.r (n + 1)) p :=
    hxn.step hpx (by linarith only [hs, hrA, hA, hT])
  refine ⟨q, A.active_transfer hq hp hpn (by linarith only [hT]), h9, h5, y, r,
    (A.recIsLeastBallOf_iff q y r).mpr hball, rfl⟩

theorem coreInputs_agree :
    RecFamilyAgree U (c.p.S.r (n + 1)) (c.coreInputs (c.activeAfter n) n)
      (c'.coreInputs (c'.activeAfter n) n) := by
  intro b hb
  refine ⟨fun h => recLoc_activeInput_near A le_rfl h hb, fun h => ?_⟩
  exact recLoc_activeInput_near A.symm (A.radius_eq _).ge h hb

/-- The core balls agree near `U` after each absorption step. -/
theorem coresAfter_agree (hn : 8 ≤ n) (i : ℕ) (hi : i ≤ n + 1 - max 9 (n - 3)) :
    RecFamilyAgree U (c.p.S.r (n + 1) - 8 * ((i : ℝ) + 1) * c.p.S.r n)
      (c.coresAfter (c.activeAfter n) n i) (c'.coresAfter (c'.activeAfter n) n i) := by
  have hr := hierarchy_radius_pos c.p.S n
  have hr3 := UpdateRecords.three_le_r c.p.S n
  have hsmall := A.small_r (le_refl n)
  have hI := A.scales.inputs c rfl n hn (A.adm n le_rfl) A.count
  have hI' := A.scales'.inputs c' rfl n (hn) (A.symm.adm n le_rfl) A.symm.count
  set u := max (2.3 * c.aRad (n + 1 - 5))
    (6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n) with hu
  have hu' : max (2.3 * c'.aRad (n + 1 - 5))
      (6 * c'.p.S.r (n - 1) ^ (-(2.25 * c'.p.K.tau c'.p.α)) * c'.p.S.r n) = u := by
    rw [hu, A.recARad_eq]
    exact congrArg (fun q : ConstructionParams d => max (2.3 * c.aRad (n + 1 - 5))
      (6 * q.S.r (n - 1) ^ (-(2.25 * q.K.tau q.α)) * q.S.r n)) A.p
  have hu0 : 0 ≤ u := le_trans (mul_nonneg (mul_nonneg (by norm_num)
    (Real.rpow_nonneg (hierarchy_radius_pos c.p.S _).le _)) hr.le) (le_max_right _ _)
  have hW0 : c'.p.capW0 n = c.p.capW0 n :=
    congrArg (fun q : ConstructionParams d => q.capW0 n) A.p
  have hW1 : c'.p.capW1 n = c.p.capW1 n :=
    congrArg (fun q : ConstructionParams d => q.capW1 n) A.p
  have hW : c.p.capW0 n ≤ c.p.capW1 n := by
    unfold ConstructionParams.capW0 ConstructionParams.capW1
    have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.mul_le_mul_left 6 h3))
  induction i with
  | zero =>
    have hin := hI.1
    have hin' := hI'.1
    change IsMergeInput (max (2.3 * c'.aRad (n + 1 - 5))
      (6 * c'.p.S.r (n - 1) ^ (-(2.25 * c'.p.K.tau c'.p.α)) * c'.p.S.r n)) _ at hin'
    rw [hu'] at hin'
    have hsearch := A.coreSearch_le hn (W := c.p.capW0 n) (i := 0) hW (by norm_num)
    rw [zero_mul, pow_zero, one_mul, ← hu] at hsearch
    change RecFamilyAgree U _ (mergeOutput 6 (c.p.capW0 n) (c.coreInputs (c.activeAfter n) n))
      (mergeOutput 6 (c'.p.capW0 n) (c'.coreInputs (c'.activeAfter n) n))
    rw [hW0]
    refine recLoc_merge_agree (by norm_num) hin hin' A.coreInputs_agree ?_
    rw [Nat.cast_zero]
    linarith only [hsearch, hr3, hr]
  | succ i ih =>
    have hi' : i < n + 1 - max 9 (n - 3) := hi
    have hi4 : i ≤ 3 := by omega
    have ih := ih (Nat.le_of_succ_le hi)
    set j := max 9 (n - 3) + i with hj
    set F := (fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) ''
        c.coresAfter (c.activeAfter n) n i ∪
      {b | ∃ β ∈ (c.st n).labels, β.generation = j ∧ b = RepairCtx.labelBall β} with hF
    set F' := (fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) ''
        c'.coresAfter (c'.activeAfter n) n i ∪
      {b | ∃ β ∈ (c'.st n).labels, β.generation = j ∧ b = RepairCtx.labelBall β} with hF'
    set v := (28 : ℝ) ^ (c.p.capW0 n - 1 + i * (c.p.capW1 n - 1)) * u with hv
    have hin : IsMergeInput v F := hI.2.1 i hi'
    have hin' : IsMergeInput v F' := by
      have h := hI'.2.1 i hi'
      change IsMergeInput ((28 : ℝ) ^ (c'.p.capW0 n - 1 + i * (c'.p.capW1 n - 1)) *
        max (2.3 * c'.aRad (n + 1 - 5))
          (6 * c'.p.S.r (n - 1) ^ (-(2.25 * c'.p.K.tau c'.p.α)) * c'.p.S.r n)) F' at h
      rwa [hu', hW0, hW1] at h
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    have hiR : (i : ℝ) ≤ 3 := by exact_mod_cast hi4
    have hag : RecFamilyAgree U (c.p.S.r (n + 1) - 8 * ((i : ℝ) + 1) * c.p.S.r n) F F' := by
      rintro b ⟨x, hx, hxn⟩
      have himage : b ∈ (fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) ''
            c.coresAfter (c.activeAfter n) n i ↔
          b ∈ (fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) ''
            c'.coresAfter (c'.activeAfter n) n i := by
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, (ih a ⟨x, hx, hxn⟩).mp ha, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, (ih a ⟨x, hx, hxn⟩).mpr ha, rfl⟩
      have hlabel (β : Label d)
          (hβ : β ∈ (c.st n).labels ∨ β ∈ (c'.st n).labels)
          (hb : b = RepairCtx.labelBall β) :
          (β ∈ (c.st n).labels ↔ β ∈ (c'.st n).labels) := by
        have hbound : cRad d * β.radius ≤ c.p.S.r n := by
          rcases hβ with hβ | hβ
          · exact A.cRad_radius_le le_rfl hβ
          · exact (A.symm.cRad_radius_le le_rfl hβ).trans_eq (A.radius_eq n)
        subst hb
        have h1 : PDE.vecEuclideanNorm (x - β.center) ≤ 6 * (cRad d * β.radius) := hx
        rw [PDE.vecEuclideanNorm_sub_comm] at h1
        have h2 : 0 ≤ 8 * ((i : ℝ) + 1) * c.p.S.r n := by positivity
        exact A.labels n le_rfl β (hxn.step (ρ := 6 * c.p.S.r n)
          (by linarith only [h1, hbound])
          (by linarith only [h2, hsmall, hr, hierarchy_radius_pos c.p.S (n + 1)]))
      refine or_congr himage ⟨?_, ?_⟩
      · rintro ⟨β, hβ, hg, hb⟩
        exact ⟨β, (hlabel β (Or.inl hβ) hb).mp hβ, hg, hb⟩
      · rintro ⟨β, hβ, hg, hb⟩
        exact ⟨β, (hlabel β (Or.inr hβ) hb).mpr hβ, hg, hb⟩
    have hvle : v ≤ (28 : ℝ) ^ ((i + 1) * c.p.capW1 n) * u := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hu0
      rw [Nat.succ_mul, Nat.add_comm (i * c.p.capW1 n)]
      exact Nat.add_le_add ((Nat.sub_le _ _).trans hW) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hsearch := A.coreSearch_le hn (W := c.p.capW1 n) (i := i + 1) le_rfl (by omega)
    have hsearch' : (c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n * v ≤ c.p.S.r n :=
      le_trans (mul_le_mul_of_nonneg_left hvle (by positivity)) hsearch
    have hmerge : RecFamilyAgree U (c.p.S.r (n + 1) - 8 * (((i + 1 : ℕ) : ℝ) + 1) * c.p.S.r n)
        (mergeOutput 6 (c.p.capW1 n) F) (mergeOutput 6 (c.p.capW1 n) F') := by
      refine recLoc_merge_agree (by norm_num) hin hin' hag ?_
      rw [hcast]
      linarith only [hsearch', hr3, hr]
    intro b hb
    change (b ∈ mergeOutput 6 (c.p.capW1 n) F ∧ _) ↔
      (b ∈ mergeOutput 6 (c'.p.capW1 n) F' ∧ _)
    rw [hW1]
    exact and_congr (hmerge b hb) Iff.rfl

theorem cores_agree (hn : 8 ≤ n) :
    RecFamilyAgree U (c.p.S.r (n + 1) - 40 * c.p.S.r n)
      (c.cores (c.activeAfter n) n) (c'.cores (c'.activeAfter n) n) := by
  have hr := hierarchy_radius_pos c.p.S n
  refine (A.coresAfter_agree hn _ le_rfl).mono ?_
  have h4 : ((n + 1 - max 9 (n - 3) : ℕ) : ℝ) ≤ 4 := by
    exact_mod_cast (show n + 1 - max 9 (n - 3) ≤ 4 by omega)
  have := mul_le_mul_of_nonneg_right (show 8 * (((n + 1 - max 9 (n - 3) : ℕ) : ℝ) + 1) ≤ 40 by
    linarith only [h4]) hr.le
  linarith only [this]

theorem core_radius_nonneg (hn : 8 ≤ n) {co : CoreBall d}
    (hco : co ∈ c.cores (c.activeAfter n) n) : 0 ≤ co.radius := by
  have hI := A.scales.inputs c rfl n hn (A.adm n le_rfl) A.count
  unfold RepairCtx.cores at hco
  have hsix : (1 : ℝ) ≤ 6 := by norm_num
  have haux (i : ℕ) (hi : i ≤ n + 1 - max 9 (n - 3)) (co : CoreBall d)
      (hco : co ∈ c.coresAfter (c.activeAfter n) n i) : 0 ≤ co.radius := by
    cases i with
    | zero =>
      exact ((ballMerge_retained 6 hsix _ _ _ _ hI.1
        (mergeOutput_isBallMerge 6 hsix _ _ _ hI.1)).2.1 co hco).1
    | succ i =>
      have hin := hI.2.1 i hi
      exact ((ballMerge_retained 6 hsix _ _ _ _ hin
        (mergeOutput_isBallMerge 6 hsix _ _ _ hin)).2.1 co hco.1).1
  exact haux _ le_rfl co hco

omit A in
private theorem recLoc_candInput_near (A : RecordsAgree c c' U n) (hn : 8 ≤ n) {s : ℝ}
    (hs : s + c.p.S.r n ≤ c.p.S.r (n + 1) - 40 * c.p.S.r n) {b : CandBall d}
    (hb : b ∈ c.candInputs (c.activeAfter n) n) (hnear : ∃ x ∈ b.carrier, RecNear U s x) :
    b ∈ c'.candInputs (c'.activeAfter n) n := by
  have hI := A.scales.inputs c rfl n hn (A.adm n le_rfl) A.count
  have hbr := (hI.2.2.1.1 b hb).2.1
  have hsearch := A.candSearch_le hn
  have hrad : b.radius ≤ c.p.S.r n := by
    refine hbr.trans ?_
    have hW : 1 ≤ c.p.capW0 n := by
      unfold ConstructionParams.capW0
      omega
    have hsep := repair_sep_ge_six c.p.K
    have h1 : (1 : ℝ) ≤ (c.p.capW0 n : ℝ) ^ 2 * (4 * c.p.K.rSep + 4) ^ c.p.capW0 n :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hW))
        (one_le_pow₀ (by linarith only [hsep]))
    exact le_trans (le_mul_of_one_le_left ((hI.2.2.1.1 b hb).1.trans hbr) h1) hsearch
  obtain ⟨co, hco, hbeq⟩ := hb
  obtain ⟨x, hx, hxn⟩ := hnear
  have hco0 := A.core_radius_nonneg hn hco
  have hτ := (RecLocScales.recLoc_tau_pos (p := c.p))
  have hcenter : PDE.vecEuclideanNorm (co.center - x) ≤ c.p.S.r n := by
    have h1 : PDE.vecEuclideanNorm (x - b.center) ≤ b.radius := hx
    have h2 : b.center = co.center := by rw [hbeq]
    rw [h2, PDE.vecEuclideanNorm_sub_comm] at h1
    exact h1.trans hrad
  have hcn : RecNear U (c.p.S.r (n + 1) - 40 * c.p.S.r n) co.center :=
    hxn.step hcenter hs
  have hmem : co.center ∈ co.carrier := by
    change PDE.vecEuclideanNorm (co.center - co.center) ≤ co.radius
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hco0
  have hco' := (A.cores_agree hn co ⟨_, hmem, hcn⟩).mp hco
  refine ⟨co, hco', hbeq.trans ?_⟩
  exact (congrArg (fun q : ConstructionParams d => (⟨co.center,
    max (q.S.r n ^ (2.1 * q.K.tau q.α) * q.S.r (n + 1 - 9))
      (q.S.r n ^ (0.20 * q.K.tau q.α) * co.radius), 1, {co}⟩ : CandBall d)) A.p).symm

/-- The candidates agree near `U`. -/
theorem candidates_agree (hn : 8 ≤ n) :
    RecFamilyAgree U (0.9 * c.p.S.r (n + 1))
      (c.candidates (c.activeAfter n) n) (c'.candidates (c'.activeAfter n) n) := by
  have hr := hierarchy_radius_pos c.p.S n
  have hr3 := UpdateRecords.three_le_r c.p.S n
  have hsmall := A.small_r (le_refl n)
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hI := A.scales.inputs c rfl n hn (A.adm n le_rfl) A.count
  have hI' := A.scales'.inputs c' rfl n hn (A.symm.adm n le_rfl) A.symm.count
  have hin := hI.2.2.1
  have hin' : IsMergeInput (max (c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n + 1 - 9))
      (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * c.p.S.r n ^ (1 - 1.97 * c.p.K.tau c.p.α)))
      (c'.candInputs (c'.activeAfter n) n) := by
    refine Eq.mp (congrArg (fun q : ConstructionParams d => IsMergeInput
      (max (q.S.r n ^ (2.1 * q.K.tau q.α) * q.S.r (n + 1 - 9))
        (q.S.r n ^ (0.20 * q.K.tau q.α) * q.S.r n ^ (1 - 1.97 * q.K.tau q.α)))
      (c'.candInputs (c'.activeAfter n) n)) A.p) hI'.2.2.1
  have hag : RecFamilyAgree U (c.p.S.r (n + 1) - 50 * c.p.S.r n)
      (c.candInputs (c.activeAfter n) n) (c'.candInputs (c'.activeAfter n) n) := by
    intro b hb
    refine ⟨fun h => recLoc_candInput_near A hn (by linarith only [hr]) h hb, fun h => ?_⟩
    refine recLoc_candInput_near A.symm hn ?_ h hb
    rw [A.radius_eq, A.radius_eq]
    linarith only [hr]
  have hsep : 1 ≤ c.p.K.rSep :=
    (by norm_num : (1 : ℝ) ≤ 6).trans (repair_sep_ge_six c.p.K)
  have hsearch := A.candSearch_le hn
  have hrs : c'.p.K.rSep = c.p.K.rSep :=
    congrArg (fun q : ConstructionParams d => q.K.rSep) A.p
  have hW0 : c'.p.capW0 n = c.p.capW0 n :=
    congrArg (fun q : ConstructionParams d => q.capW0 n) A.p
  unfold RepairCtx.candidates
  rw [hrs, hW0]
  refine recLoc_merge_agree hsep hin hin' hag ?_
  linarith only [hsearch, hsmall, hr, hr3, hT]

omit A in
private theorem recLoc_veto (A : RecordsAgree c c' U n) (hn : 8 ≤ n) {α : CandBall d}
    (hα : α ∈ c.candidates (c.activeAfter n) n)
    (hcenter : RecNear U (0.8 * c.p.S.r (n + 1)) α.center) {q : Record d}
    (hv : c.Vetoes (c.activeAfter n) n q α) : c'.Vetoes (c'.activeAfter n) n q α := by
  have hr := hierarchy_radius_pos c.p.S n
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hsmall := A.small_r (le_refl n)
  obtain ⟨hq, hdate, B, hB, z, hzB, hzα⟩ := hv
  obtain ⟨hrec, hqn, _⟩ := UpdateRecords.activeAfter_record hq
  have hbpos := A.bRad_pos_of q.date
  have hαr := ((A.sizes hn).2.1 α hα).2
  have hhole := A.scales.facts.holeFacts n (c.st n) (A.adm n le_rfl)
  have hnearBase (S : Set (PDE.Vec d)) (hz : z ∈ c.regionAt n S) :
      ∃ v ∈ S, PDE.vecEuclideanNorm (z - v) ≤ c.p.S.r n := by
    rcases hz with hz | hz
    · refine ⟨z, hz, ?_⟩
      rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hr.le
    obtain ⟨D, hD, hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨⟨v, hvD, hvS⟩, hz⟩ := mem_iUnion.mp hz
    obtain ⟨_, _, hsub, _, hrad, _⟩ := hhole.hole D hD
    have h1 : PDE.vecEuclideanNorm (z - D.rootCenter) < 1.01 * D.rootRadius := hsub hz
    have h2 : PDE.vecEuclideanNorm (v - D.rootCenter) < 1.85 * D.rootRadius := hvD
    have htri := norm_sub_triangle z D.rootCenter v
    rw [PDE.vecEuclideanNorm_sub_comm D.rootCenter v] at htri
    exact ⟨v, hvS, by linarith only [h1, h2, htri, hrad, hr]⟩
  obtain ⟨v, hv, hzv⟩ := hnearBase _ hzα
  have hzn : RecNear U (0.81 * c.p.S.r (n + 1)) z := by
    have h1 : PDE.vecEuclideanNorm (v - α.center) < 6 * (cRad d * α.radius) := hv
    have htri := norm_sub_triangle z v α.center
    have hc : cRad d * α.radius ≤ cRad d * c.p.S.r n :=
      mul_le_mul_of_nonneg_left hαr (by unfold cRad; positivity)
    have hsep := A.sep_le (le_refl n)
    have h14 := mul_le_mul_of_nonneg_right A.fourteen_le_cRad hr.le
    exact hcenter.step (ρ := c.p.S.r n + 6 * (cRad d * c.p.S.r n))
      (by linarith only [h1, htri, hc, hzv]) (by linarith only [hsep, h14, hT, hr])
  obtain ⟨u, hu, hzu⟩ := hnearBase B hzB
  obtain ⟨p, hp⟩ := UpdateRecords.IsRecord.cluster_nonempty hrec hbpos
  have hup := UpdateRecords.base_near_cluster (lt_of_lt_of_le (by norm_num) A.dim) hq hbpos hB hu hp
  have hA := A.aRad_le hqn
  have hpn : RecNear U (1.4 * c.p.S.r (n + 1)) p := by
    refine hzn.step (ρ := c.p.S.r n + 3.2 * c.aRad q.date) ?_
      (by linarith only [hA, hsmall, hT, hr])
    have htri := norm_sub_triangle p u z
    rw [PDE.vecEuclideanNorm_sub_comm p u, PDE.vecEuclideanNorm_sub_comm u z] at htri
    linarith only [htri, hup, hzu]
  have hq' := A.active_transfer hq hp hpn (by linarith only [hT])
  have hreg (S : Set (PDE.Vec d)) (hz : z ∈ c.regionAt n S) : z ∈ c'.regionAt n S := by
    rcases hz with hz | hz
    · exact Or.inl hz
    obtain ⟨D, hD, hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨hne, hz⟩ := mem_iUnion.mp hz
    obtain ⟨_, _, hsub, _, hrad, _⟩ := hhole.hole D hD
    have h1 : PDE.vecEuclideanNorm (z - D.rootCenter) < 1.01 * D.rootRadius := hsub hz
    rw [PDE.vecEuclideanNorm_sub_comm] at h1
    have hroot : RecNear U (2.9 * c.p.S.r (n + 1)) D.rootCenter :=
      hzn.step (ρ := c.p.S.r n) (by linarith only [h1, hrad, hr])
        (by linarith only [hsmall, hT, hr])
    exact Or.inr (mem_iUnion₂.mpr
      ⟨D, A.hole_mem le_rfl hD hroot, mem_iUnion.mpr ⟨hne, hz⟩⟩)
  exact ⟨hq', hdate, B, (A.recIsBase_iff _ _ _).mpr hB, z, hreg B hzB, hreg _ hzα⟩

/-- The vetoes of the candidates centred near `U` agree. -/
theorem vetoes_iff (hn : 8 ≤ n) {α : CandBall d}
    (hα : α ∈ c.candidates (c.activeAfter n) n)
    (hcenter : RecNear U (0.8 * c.p.S.r (n + 1)) α.center) (q : Record d) :
    c.Vetoes (c.activeAfter n) n q α ↔ c'.Vetoes (c'.activeAfter n) n q α := by
  refine ⟨recLoc_veto A hn hα hcenter, fun h => ?_⟩
  have hr := ((A.sizes hn).2.1 α hα).1
  have hmem : α.center ∈ α.carrier := by
    change PDE.vecEuclideanNorm (α.center - α.center) ≤ α.radius
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr.le
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hα' := (A.candidates_agree hn α ⟨_, hmem, hcenter.mono (by linarith only [hT])⟩).mp hα
  refine recLoc_veto A.symm hn hα' ?_ h
  rw [A.radius_eq]
  exact hcenter

omit A in
private theorem recLoc_groupInput_near (A : RecordsAgree c c' U n) (hn : 8 ≤ n) {s : ℝ}
    (hs : s ≤ 0.7 * c.p.S.r (n + 1)) {b : GroupBall d}
    (hb : b ∈ c.groupInputs (c.activeAfter n) n) (hnear : ∃ x ∈ b.carrier, RecNear U s x) :
    b ∈ c'.groupInputs (c'.activeAfter n) n := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  obtain ⟨h9, α, hα, hqual, hveto, rfl⟩ := hb
  obtain ⟨x, hx, hxn⟩ := hnear
  have hcen : RecNear U (0.8 * c.p.S.r (n + 1)) α.center := by
    have h1 : PDE.vecEuclideanNorm (x - α.center) ≤
        2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) := hx
    rw [PDE.vecEuclideanNorm_sub_comm] at h1
    exact hxn.step (h1.trans A.groupRadius_le.1) (by linarith only [hs, hT])
  have hr := ((A.sizes hn).2.1 α hα).1
  have hmem : α.center ∈ α.carrier := by
    change PDE.vecEuclideanNorm (α.center - α.center) ≤ α.radius
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr.le
  have hα' := (A.candidates_agree hn α ⟨_, hmem, hcen.mono (by linarith only [hT])⟩).mp hα
  refine ⟨h9, α, hα', hqual, fun ⟨q, hq⟩ => hveto ⟨q, (A.vetoes_iff hn hα hcen q).mpr hq⟩, ?_⟩
  exact (congrArg (fun q : ConstructionParams d => (⟨α.center,
    2 * q.S.bigL n ^ (-(1 / 4 : ℝ)) * q.S.r (n + 1), α.ancestry.ncard, {α}⟩ : GroupBall d))
    A.p).symm

/-- The groups agree near `U`. -/
theorem groups_agree (hn : 8 ≤ n) :
    RecFamilyAgree U (0.6 * c.p.S.r (n + 1))
      (c.groups (c.activeAfter n) n) (c'.groups (c'.activeAfter n) n) := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hr3 := UpdateRecords.three_le_r c.p.S n
  have hsmall := A.small_r (le_refl n)
  have hI := A.scales.inputs c rfl n hn (A.adm n le_rfl) A.count
  have hI' := A.scales'.inputs c' rfl n hn (A.symm.adm n le_rfl) A.symm.count
  have hin := hI.2.2.2
  have hin' : IsMergeInput (2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1))
      (c'.groupInputs (c'.activeAfter n) n) :=
    Eq.mp (congrArg (fun q : ConstructionParams d => IsMergeInput
      (2 * q.S.bigL n ^ (-(1 / 4 : ℝ)) * q.S.r (n + 1))
      (c'.groupInputs (c'.activeAfter n) n)) A.p) hI'.2.2.2
  have hag : RecFamilyAgree U (0.7 * c.p.S.r (n + 1))
      (c.groupInputs (c.activeAfter n) n) (c'.groupInputs (c'.activeAfter n) n) := by
    intro b hb
    refine ⟨fun h => recLoc_groupInput_near A hn le_rfl h hb, fun h => ?_⟩
    refine recLoc_groupInput_near A.symm hn ?_ h hb
    rw [A.radius_eq]
  have hsearch := A.groupSearch_le hn
  have hW0 : c'.p.capW0 n = c.p.capW0 n :=
    congrArg (fun q : ConstructionParams d => q.capW0 n) A.p
  unfold RepairCtx.groups
  rw [hW0]
  refine recLoc_merge_agree (by norm_num) hin hin' hag ?_
  linarith only [hsearch, hsmall, hT, hr3]

end RecordsAgree

end IsotropicDrift.Construction

end
