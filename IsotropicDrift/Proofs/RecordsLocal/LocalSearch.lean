/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsLocal.LocalGeometry
public import IsotropicDrift.Construction.MergeFun
import IsotropicDrift.Proofs.Merge.Locality
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.RepairConseq.Scales

/-!
# Sizes and search radii of the merges of one step (Section 13)

Two families of weighted balls agreeing near `U` have merges agreeing on a smaller
neighbourhood. The core and candidate merges of the step `n → n + 1` search at distance at most
`r_n`, the group merge at distance at most `T/1000`, `T = r_{n+1}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι : Type*}

/-- Two families of weighted balls have the same members meeting the sup-norm neighbourhood of
`U` of radius `s`. -/
@[expose] def RecFamilyAgree (U : Set (PDE.Vec d)) (s : ℝ) (F F' : Set (MBall d ι)) : Prop :=
  ∀ B : MBall d ι, (∃ x ∈ B.carrier, RecNear U s x) → (B ∈ F ↔ B ∈ F')

/-- The outputs of two merges near `U` are determined by the inputs near `U` (Section 13). -/
theorem recLoc_merge_agree {U : Set (PDE.Vec d)} {s t u D : ℝ} {W : ℕ} {F F' : Set (MBall d ι)}
    (hD : 1 ≤ D) (hF : IsMergeInput u F) (hF' : IsMergeInput u F')
    (h : RecFamilyAgree U t F F') (hst : s + ((W : ℝ) ^ 2 * (4 * D + 4) ^ W * u) + 1 ≤ t) :
    RecFamilyAgree U s (mergeOutput D W F) (mergeOutput D W F') := by
  set R := (W : ℝ) ^ 2 * (4 * D + 4) ^ W * u with hR
  have hloc := ballMerge_local D hD W u F F' _ _ hF hF'
    (mergeOutput_isBallMerge D hD W u F hF) (mergeOutput_isBallMerge D hD W u F' hF')
    {x | RecNear U s x} (by
    have key (B : MBall d ι)
        (hB : (B.carrier ∩ {y | eucInfDist y {x | RecNear U s x} ≤ ENNReal.ofReal R}).Nonempty) :
        (B ∈ F ↔ B ∈ F') := by
      obtain ⟨x, hxB, hx⟩ := hB
      have hlt : eucInfDist x {x | RecNear U s x} < ENNReal.ofReal (max R 0 + 1) := by
        refine lt_of_le_of_lt (le_trans hx (ENNReal.ofReal_le_ofReal (le_max_left R 0))) ?_
        exact (ENNReal.ofReal_lt_ofReal_iff
          (add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos)).mpr (lt_add_one _)
      obtain ⟨y, hy⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hyE, hy⟩ := iInf_lt_iff.mp hy
      have hxy : PDE.vecEuclideanNorm (x - y) < max R 0 + 1 :=
        (ENNReal.ofReal_lt_ofReal_iff
          (add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos)).mp hy
      have hR0 : max R 0 = R ∨ F = ∅ ∧ F' = ∅ := by
        rcases le_or_gt 0 u with hu | hu
        · have hbase : (0 : ℝ) ≤ 4 * D + 4 := by linarith only [hD]
          have h0 : 0 ≤ R :=
            mul_nonneg (mul_nonneg (sq_nonneg (W : ℝ)) (pow_nonneg hbase W)) hu
          exact Or.inl (max_eq_left h0)
        · refine Or.inr ⟨eq_empty_of_forall_notMem fun A hA => ?_,
            eq_empty_of_forall_notMem fun A hA => ?_⟩
          · exact hu.not_ge ((hF.1 A hA).1.trans (hF.1 A hA).2.1)
          · exact hu.not_ge ((hF'.1 A hA).1.trans (hF'.1 A hA).2.1)
      rcases hR0 with hR0 | ⟨h1, h2⟩
      · rw [hR0] at hxy
        exact h B ⟨x, hxB, RecNear.step (ρ := R + 1) hyE hxy.le (by linarith only [hst])⟩
      · rw [h1, h2]
    ext B
    exact ⟨fun hB => ⟨(key B hB.2).mp hB.1, hB.2⟩, fun hB => ⟨(key B hB.2).mpr hB.1, hB.2⟩⟩)
  intro B hB
  obtain ⟨x, hxB, hx⟩ := hB
  have hne : (B.carrier ∩ {x | RecNear U s x}).Nonempty := ⟨x, hxB, hx⟩
  constructor
  · intro hm
    have h' : B ∈ {M ∈ mergeOutput D W F | (M.carrier ∩ {x | RecNear U s x}).Nonempty} :=
      ⟨hm, hne⟩
    rw [hloc] at h'
    exact h'.1
  · intro hm
    have h' : B ∈ {M ∈ mergeOutput D W F' | (M.carrier ∩ {x | RecNear U s x}).Nonempty} :=
      ⟨hm, hne⟩
    rw [← hloc] at h'
    exact h'.1

theorem RecFamilyAgree.mono {U : Set (PDE.Vec d)} {s t : ℝ} {F F' : Set (MBall d ι)}
    (h : RecFamilyAgree U t F F') (hst : s ≤ t) : RecFamilyAgree U s F F' := by
  rintro B ⟨x, hx, hn⟩
  exact h B ⟨x, hx, hn.mono hst⟩

namespace RecordsAgree

variable {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n : ℕ} (A : RecordsAgree c c' U n)

include A

theorem sizes (hn : 8 ≤ n) :
    (∀ co ∈ c.cores (c.activeAfter n) n, co.radius ≤ c.p.S.r n) ∧
    (∀ α ∈ c.candidates (c.activeAfter n) n,
      0 < α.radius ∧ α.radius ≤ c.p.S.r n) ∧
    (∀ γ ∈ c.groups (c.activeAfter n) n,
      0 ≤ γ.radius ∧ γ.radius ≤ c.p.S.r (n + 1) / 1000) := by
  have h := A.scales.sizes c rfl n hn (A.adm n le_rfl) A.count
  have hr := hierarchy_radius_pos c.p.S n
  have hr1 : 1 ≤ c.p.S.r n :=
    (by norm_num : (1 : ℝ) ≤ 3).trans (UpdateRecords.three_le_r c.p.S n)
  have hτ := (RecLocScales.recLoc_tau_pos (p := c.p))
  have hpow (a : ℝ) (ha : 0 ≤ a) : c.p.S.r n ^ (1 - a * c.p.K.tau c.p.α) ≤ c.p.S.r n := by
    conv_rhs => rw [← Real.rpow_one (c.p.S.r n)]
    exact Real.rpow_le_rpow_of_exponent_le hr1
      (by linarith only [mul_nonneg ha hτ.le])
  refine ⟨fun co hco => (h.1 co hco).trans (hpow _ (by norm_num)), fun α hα => ?_,
    fun γ hγ => ?_⟩
  · refine ⟨lt_of_lt_of_le ?_ (h.2.1 α hα).1,
      (h.2.1 α hα).2.1.trans (hpow _ (by norm_num))⟩
    exact mul_pos (Real.rpow_pos_of_pos hr _) (hierarchy_radius_pos c.p.S _)
  · obtain ⟨hlo, hmid, hhi⟩ := h.2.2 γ hγ
    refine ⟨(Real.rpow_nonneg hr.le _).trans (hlo.trans hmid), hhi.trans ?_⟩
    have hsmall : c.p.S.r n ^ (-(0.12 * c.p.K.tau c.p.α)) ≤ 1 / 1000 := by
      have h1 := (A.scales.large n (a := 0.12) (by norm_num))
      have h2 : (1000 : ℝ) ≤ c.p.S.r n ^ (0.12 * c.p.K.tau c.p.α) :=
        le_trans (le_trans (by norm_num) (RecLocScales.recLoc_const_large d)) h1
      rw [Real.rpow_neg hr.le, one_div]
      exact inv_anti₀ (by norm_num) h2
    have := mul_le_mul_of_nonneg_right hsmall (hierarchy_radius_pos c.p.S (n + 1)).le
    linarith only [this]

/-- The radius of the group inputs is at most `T/1000`. -/
theorem groupRadius_le :
    2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) ≤ c.p.S.r (n + 1) / 1000 ∧
    (c.p.capW0 n : ℝ) ^ 2 * (4 * 4 + 4) ^ c.p.capW0 n *
      (2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1)) ≤
        (c.p.capW1 n : ℝ) ^ 2 * (4 * c.p.K.rSep + 4) ^ c.p.capW1 n *
          (2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1)) := by
  have hr := hierarchy_radius_pos c.p.S n
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hτ := (RecLocScales.recLoc_tau_pos (p := c.p))
  have hL : 0 < c.p.S.bigL n := by
    unfold ScaleParameters.bigL
    exact div_pos hT hr
  have hu : 0 ≤ 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL.le _)) hT.le
  have hsep := repair_sep_ge_six c.p.K
  have hW : c.p.capW0 n ≤ c.p.capW1 n := by
    unfold ConstructionParams.capW0 ConstructionParams.capW1
    have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.mul_le_mul_left 6 h3))
  refine ⟨?_, mul_le_mul_of_nonneg_right ?_ hu⟩
  · have hLlow := (repair_entrance_ratio c.p.S A.scales.facts.base n).1
    have hp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr _) hLlow
      (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul hr.le] at hp
    have h1 := A.scales.large n (a := 0.125) (by norm_num)
    have h2 : (2000 : ℝ) ≤ c.p.S.r n ^ (0.125 * c.p.K.tau c.p.α) :=
      le_trans (le_trans (by norm_num) (RecLocScales.recLoc_const_large d)) h1
    have h3 : c.p.S.r n ^ (c.p.K.tau c.p.α / 2 * -(1 / 4 : ℝ)) ≤ 1 / 2000 := by
      rw [show c.p.K.tau c.p.α / 2 * -(1 / 4 : ℝ) = -(0.125 * c.p.K.tau c.p.α) by ring,
        Real.rpow_neg hr.le, one_div]
      exact inv_anti₀ (by norm_num) h2
    have := mul_le_mul_of_nonneg_right (hp.trans h3) hT.le
    linarith only [this]
  · have hsq : (c.p.capW0 n : ℝ) ^ 2 ≤ (c.p.capW1 n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hW) 2
    have hpow : (4 * 4 + 4 : ℝ) ^ c.p.capW0 n ≤ (4 * c.p.K.rSep + 4) ^ c.p.capW1 n :=
      (pow_le_pow_left₀ (by norm_num) (by linarith only [hsep]) _).trans
        (pow_le_pow_right₀ (by linarith only [hsep]) hW)
    exact mul_le_mul hsq hpow (by positivity) (by positivity)

/-- The group merge searches at distance at most `T/1000`. -/
theorem groupSearch_le (hn : 8 ≤ n) :
    (c.p.capW0 n : ℝ) ^ 2 * (4 * 4 + 4) ^ c.p.capW0 n *
      (2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1)) ≤ c.p.S.r (n + 1) / 1000 := by
  have hr := hierarchy_radius_pos c.p.S n
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hτ := (RecLocScales.recLoc_tau_pos (p := c.p))
  have hL : 0 < c.p.S.bigL n := by
    unfold ScaleParameters.bigL
    exact div_pos hT hr
  have hLlow := (repair_entrance_ratio c.p.S A.scales.facts.base n).1
  have hp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr _) hLlow
    (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
  rw [← Real.rpow_mul hr.le] at hp
  have h1 := A.scales.large n (a := 0.124) (by norm_num)
  have h2 : (2000 : ℝ) ≤ c.p.S.r n ^ (0.124 * c.p.K.tau c.p.α) :=
    le_trans (le_trans (by norm_num) (RecLocScales.recLoc_const_large d)) h1
  have h3 : c.p.S.r n ^ (0.001 * c.p.K.tau c.p.α) *
      c.p.S.r n ^ (c.p.K.tau c.p.α / 2 * -(1 / 4 : ℝ)) ≤ 1 / 2000 := by
    rw [← Real.rpow_add hr, show 0.001 * c.p.K.tau c.p.α + c.p.K.tau c.p.α / 2 * -(1 / 4 : ℝ) =
      -(0.124 * c.p.K.tau c.p.α) by ring, Real.rpow_neg hr.le, one_div]
    exact inv_anti₀ (by norm_num) h2
  have hu : 0 ≤ 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL.le _)) hT.le
  refine (A.groupRadius_le.2.trans
    (mul_le_mul_of_nonneg_right (A.scales.caps n hn) hu)).trans ?_
  have h4 := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hr.le (0.001 * c.p.K.tau c.p.α))
  have h5 := mul_le_mul_of_nonneg_right (h4.trans h3) hT.le
  linarith only [h5]

/-- The core stage merges search at distance at most `r_n`. -/
theorem coreSearch_le (hn : 8 ≤ n) {W : ℕ} {i : ℕ} (hW : W ≤ c.p.capW1 n) (hi : i ≤ 4) :
    (W : ℝ) ^ 2 * (4 * 6 + 4) ^ W *
        ((28 : ℝ) ^ (i * c.p.capW1 n) *
          max (2.3 * c.aRad (n + 1 - 5))
            (6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n)) ≤
      c.p.S.r n := by
  have hr := hierarchy_radius_pos c.p.S n
  have hr1 : 1 ≤ c.p.S.r n :=
    (by norm_num : (1 : ℝ) ≤ 3).trans (UpdateRecords.three_le_r c.p.S n)
  have hτ := (RecLocScales.recLoc_tau_pos (p := c.p))
  have hsep := repair_sep_ge_six c.p.K
  set u := max (2.3 * c.aRad (n + 1 - 5))
    (6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n) with hudef
  have hu0 : 0 ≤ u := le_trans (mul_nonneg (mul_nonneg (by norm_num)
    (Real.rpow_nonneg (hierarchy_radius_pos c.p.S _).le _)) hr.le) (le_max_right _ _)
  have hu : u ≤ c.p.S.r n ^ (1 - 1.975 * c.p.K.tau c.p.α) := A.scales.coreRadius n hn
  set M := c.p.S.r n ^ (0.001 * c.p.K.tau c.p.α) with hM
  have hM1 : 1 ≤ M := Real.one_le_rpow hr1 (by positivity)
  have hcap := A.scales.caps n hn
  have hW1 : 1 ≤ c.p.capW1 n := by
    unfold ConstructionParams.capW1
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) (by omega))
  have h28 : (28 : ℝ) ^ c.p.capW1 n ≤ M := by
    have h1 : (28 : ℝ) ^ c.p.capW1 n ≤ (4 * c.p.K.rSep + 4) ^ c.p.capW1 n :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hsep]) _
    have h2 : (1 : ℝ) ≤ (c.p.capW1 n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hW1)
    exact (h1.trans (le_mul_of_one_le_left (pow_nonneg (by linarith only [hsep]) _) h2)).trans
      hcap
  have hfirst : (W : ℝ) ^ 2 * (4 * 6 + 4) ^ W ≤ M := by
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hW) 2)
      ((pow_le_pow_left₀ (by norm_num) (by linarith only [hsep]) W).trans
        (pow_le_pow_right₀ (by linarith only [hsep]) hW)) (by positivity) (by positivity)) hcap
  have hpow : (28 : ℝ) ^ (i * c.p.capW1 n) ≤ M ^ 4 := by
    rw [mul_comm, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h28 i).trans (pow_le_pow_right₀ hM1 hi)
  have hM4 : M * M ^ 4 = c.p.S.r n ^ (0.005 * c.p.K.tau c.p.α) := by
    rw [← pow_succ', hM, ← Real.rpow_mul_natCast hr.le]
    congr 1
    norm_num
    ring
  calc
    _ ≤ M * (M ^ 4 * c.p.S.r n ^ (1 - 1.975 * c.p.K.tau c.p.α)) :=
      mul_le_mul hfirst (mul_le_mul hpow hu hu0 (by positivity)) (mul_nonneg (by positivity) hu0)
        (zero_le_one.trans hM1)
    _ = c.p.S.r n ^ (0.005 * c.p.K.tau c.p.α + (1 - 1.975 * c.p.K.tau c.p.α)) := by
      rw [← mul_assoc, hM4, ← Real.rpow_add hr]
    _ ≤ c.p.S.r n ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
    _ = _ := Real.rpow_one _

/-- The radius of the candidate inputs is at most `r_n`, and so is the candidate search. -/
theorem candSearch_le (hn : 8 ≤ n) :
    (c.p.capW0 n : ℝ) ^ 2 * (4 * c.p.K.rSep + 4) ^ c.p.capW0 n *
        max (c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n + 1 - 9))
          (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) *
            c.p.S.r n ^ (1 - 1.97 * c.p.K.tau c.p.α)) ≤ c.p.S.r n := by
  have hr := hierarchy_radius_pos c.p.S n
  have hr1 : 1 ≤ c.p.S.r n :=
    (by norm_num : (1 : ℝ) ≤ 3).trans (UpdateRecords.three_le_r c.p.S n)
  have hτ := (RecLocScales.recLoc_tau_pos (p := c.p))
  have hsep := repair_sep_ge_six c.p.K
  have hu : max (c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n + 1 - 9))
        (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * c.p.S.r n ^ (1 - 1.97 * c.p.K.tau c.p.α)) ≤
      c.p.S.r n ^ (1 - 1.77 * c.p.K.tau c.p.α) := by
    refine max_le ?_ ?_
    · have h := (repair_entrance_eight c.p.S A.scales.facts.base n hn).2
      refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr.le _)).trans ?_
      rw [← Real.rpow_add hr]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
    · rw [← Real.rpow_add hr]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
  have hW : c.p.capW0 n ≤ c.p.capW1 n := by
    unfold ConstructionParams.capW0 ConstructionParams.capW1
    have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.mul_le_mul_left 6 h3))
  have hfirst : (c.p.capW0 n : ℝ) ^ 2 * (4 * c.p.K.rSep + 4) ^ c.p.capW0 n ≤
      c.p.S.r n ^ (0.001 * c.p.K.tau c.p.α) :=
    le_trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hW) 2)
      (pow_le_pow_right₀ (by linarith only [hsep]) hW)
      (pow_nonneg (by linarith only [hsep]) _) (by positivity)) (A.scales.caps n hn)
  calc
    _ ≤ c.p.S.r n ^ (0.001 * c.p.K.tau c.p.α) *
        c.p.S.r n ^ (1 - 1.77 * c.p.K.tau c.p.α) :=
      mul_le_mul hfirst hu (le_trans (mul_nonneg (Real.rpow_nonneg hr.le _)
        (hierarchy_radius_pos c.p.S _).le) (le_max_left _ _)) (Real.rpow_nonneg hr.le _)
    _ = c.p.S.r n ^ (0.001 * c.p.K.tau c.p.α + (1 - 1.77 * c.p.K.tau c.p.α)) := by
      rw [← Real.rpow_add hr]
    _ ≤ c.p.S.r n ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
    _ = _ := Real.rpow_one _

end RecordsAgree

end IsotropicDrift.Construction

end
