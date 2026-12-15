/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UnitB.GeomFacts
public import IsotropicDrift.Proofs.UnitB.GeomEnum

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.UnitB.GeomCores
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# The raw geometry of an admitted group

For a group `γ` admitted at output `t = n + 1`, an enumeration of its cores and of its candidates
and every geometric hypothesis of `unit_trace_core` (Section 13 and Definition d.admission), with
the identification of the profile and of the obstacle unions of the construction.
-/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem unitB_raw_geometry (p : ConstructionParams d) (Ccount : ℝ)
    (hF : RepairGeomFacts p Ccount)
    (c : RepairCtx d) (hc : c.p = p) (n : ℕ) (hn : 8 ≤ n)
    (hH : IsAdmissibleHierarchy p.S n (c.st n).labels)
    (hL : LabelCountFive p.S (c.st n).labels)
    (γ : GroupBall d) (hγ : γ ∈ c.admitted n) :
    ∃ (N J : ℕ) (y : Fin N → Vec d) (ρ : Fin N → ℝ) (cc : Fin J → Vec d) (t : Fin J → ℝ)
      (f : Fin N → Fin J) (eC : Fin N → CoreBall d) (eA : Fin J → CandBall d),
      0 < γ.radius ∧ 0 < N ∧ N ≤ p.capW0 n ∧ J ≤ p.capW0 n ∧
      γ.radius ≤ p.S.r (n + 1) ∧
      ((p.capW0 n : ℕ) : ℝ) ≤ Ccount * Real.log (p.S.r n) ∧
      (2 * p.K.cShell) ^ p.capW0 n ≤ p.S.r n ^ (0.0005 * p.K.tau p.α) ∧
      (∀ i, 0 < ρ i ∧ ρ i ≤ p.S.r n ^ (1 - 1.97 * p.K.tau p.α)) ∧
      (∀ j, 0 < t j) ∧
      (∀ j, 4 * (cRad d * t j) ≤
        0.01 * p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1)) ∧
      (∀ i, euclideanBall (y i) (p.S.r n ^ (0.20 * p.K.tau p.α) * ρ i) ⊆
        euclideanClosedBall (cc (f i)) (t (f i))) ∧
      (∀ j, euclideanClosedBall (cc j) (4 * (cRad d * t j)) ⊆
        euclideanClosedBall γ.center γ.radius) ∧
      (∀ i j, i ≠ j → 6 * (ρ i + ρ j) < vecEuclideanNorm (y i - y j)) ∧
      (∀ j k, j ≠ k → p.K.rSep * (t j + t k) < vecEuclideanNorm (cc j - cc k)) ∧
      (∀ β ∈ (c.st n).labels, ∀ j,
        cRad d * β.radius ≤ p.S.r n ^ (-(0.25 * p.K.tau p.α)) * t j) ∧
      N = (groupCores γ).ncard ∧
      Function.Injective eC ∧ Set.range eC = groupCores γ ∧
      (∀ i, y i = (eC i).center ∧ ρ i = (eC i).radius) ∧
      Function.Injective eA ∧ Set.range eA = γ.ancestry ∧
      (∀ j, cc j = (eA j).center ∧ t j = (eA j).radius) ∧
      (∀ i, eC i ∈ (eA (f i)).ancestry) ∧
      (∀ x, c.profile n γ x =
        (2 * p.K.cShell) ^ N * (∑ i, (ρ i / vecEuclideanNorm (x - y i)) ^ (d - 2)) +
          p.S.r n ^ (-(2.05 * p.K.tau p.α)) *
            (∑ j, (min 1 (4 * (cRad d * t j) / vecEuclideanNorm (x - cc j))) ^ (d - 2))) ∧
      (⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius) =
        ⋃ i, euclideanClosedBall (y i) (3.5 * ρ i)) ∧
      (⋃ co ∈ groupCores γ, closedEBall co.center co.radius =
        ⋃ i, euclideanClosedBall (y i) (ρ i)) ∧
      (⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius) =
        ⋃ j, euclideanBall (cc j) (1.01 * t j)) ∧
      (⋃ α ∈ γ.ancestry, eBall α.center (4 * (cRad d * α.radius)) =
        ⋃ j, euclideanBall (cc j) (4 * (cRad d * t j))) ∧
      (∀ α ∈ γ.ancestry, α ∈ c.candidates (c.activeAfter n) n) := by
  subst hc
  obtain ⟨hdim, hcaps, hinputs, hsizes, hiso, hold, hnew⟩ := hF
  have hd0 : 0 < d := by omega
  obtain ⟨hin, _, hCand, hGroup⟩ := hinputs c rfl n hn hH hL
  obtain ⟨hcoreSize, hcandSize, hgroupSize⟩ := hsizes c rfl n hn hH hL
  obtain ⟨hisoC, hisoA, _, hisoCA, hisoG, hcount⟩ := hiso c rfl n hn hH hL
  have hold' := hold c rfl n hn hH hL
  have hrad := hnew c rfl n hn hH hL γ hγ
  have hγg : γ ∈ c.groups (c.activeAfter n) n := hγ.2.1
  obtain ⟨hcapLog, hcapShell⟩ := hcaps n hn
  have hr := hierarchy_radius_pos c.p.S n
  have hAnc : ∀ a ∈ γ.ancestry, a ∈ c.candidates (c.activeAfter n) n :=
    fun a ha => (c.group_ancestor hGroup hγg ha).1
  have hAncNe : ∀ a ∈ c.candidates (c.activeAfter n) n, a.ancestry.Nonempty := fun a ha =>
    ((mergeRoundsFn_input (W := c.p.capW0 n) (by linarith only [repair_sep_ge_six c.p.K] :
      (1 : ℝ) ≤ c.p.K.rSep) hCand _).1.1 a ha).2.2.2
  have hγNe : γ.ancestry.Nonempty :=
    ((mergeRoundsFn_input (W := c.p.capW0 n) (by norm_num : (1 : ℝ) ≤ 4) hGroup _).1.1 γ hγg).2.2.2
  have hcoreMem : ∀ co ∈ groupCores γ, co ∈ c.cores (c.activeAfter n) n := by
    intro co hco
    obtain ⟨a, ha, hco'⟩ := mem_iUnion₂.mp hco
    exact (c.candidate_ancestor hCand (hAnc a ha) hco').1
  have hu : (0 : ℝ) ≤ max (2.3 * c.aRad (n + 1 - 5))
      (6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n) :=
    (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (hierarchy_radius_pos c.p.S _).le _)) hr.le).trans (le_max_right _ _)
  have hcpos : ∀ co ∈ groupCores γ, 0 < co.radius := fun co hco =>
    c.core_radius_pos hd0 hu hin hH (le_max_right _ _) (hcoreMem co hco)
  have hfinC : (groupCores γ).Finite := Set.finite_of_encard_le_coe (hcount γ hγg).1
  have hfinA : γ.ancestry.Finite := Set.finite_of_encard_le_coe (hcount γ hγg).2
  obtain ⟨eC, hCinj, hCrange⟩ := exists_enum hfinC
  obtain ⟨eA, hAinj, hArange⟩ := exists_enum hfinA
  have hcMem : ∀ i, eC i ∈ groupCores γ := fun i => hCrange ▸ mem_range_self i
  have haMem : ∀ j, eA j ∈ γ.ancestry := fun j => hArange ▸ mem_range_self j
  have hf : ∀ i, ∃ j, eC i ∈ (eA j).ancestry := by
    intro i
    obtain ⟨a, ha, hco⟩ := mem_iUnion₂.mp (hcMem i)
    obtain ⟨j, rfl⟩ : a ∈ Set.range eA := hArange.symm ▸ ha
    exact ⟨j, hco⟩
  choose f hf using hf
  have hcr : 0 < c.p.K.rSep := by linarith only [repair_sep_ge_six c.p.K]
  have hcRad : 0 < cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  have hapos : ∀ a ∈ γ.ancestry, 0 < a.radius := fun a ha => by
    have h := (hcandSize _ (hAnc _ ha)).1
    have h2 := hierarchy_radius_pos c.p.S (n + 1 - 9)
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hr _) h2) h
  have htpos : ∀ j, 0 < (eA j).radius := fun j => hapos _ (haMem j)
  have hRpos : 0 < γ.radius := by
    have h := (hgroupSize γ hγg).2.1
    refine lt_of_lt_of_le ?_ h
    have hL : 0 < c.p.S.bigL n := div_pos (hierarchy_radius_pos c.p.S (n + 1)) hr
    have := hierarchy_radius_pos c.p.S (n + 1)
    positivity
  have hNc : ((groupCores γ).ncard : ℕ∞) ≤ c.p.capW0 n := by
    rw [hfinC.cast_ncard_eq]; exact (hcount γ hγg).1
  have hJc : ((γ.ancestry.ncard : ℕ) : ℕ∞) ≤ c.p.capW0 n := by
    rw [hfinA.cast_ncard_eq]; exact (hcount γ hγg).2
  refine ⟨(groupCores γ).ncard, γ.ancestry.ncard, fun i => (eC i).center,
    fun i => (eC i).radius, fun j => (eA j).center, fun j => (eA j).radius, f, eC, eA, hRpos,
    ?_, by exact_mod_cast hNc, by exact_mod_cast hJc, hrad, hcapLog, hcapShell, ?_, htpos, ?_,
    ?_, ?_, ?_, ?_, ?_, rfl, hCinj, hCrange, fun i => ⟨rfl, rfl⟩, hAinj, hArange,
    fun j => ⟨rfl, rfl⟩, hf, ?_, ?_, ?_, ?_, ?_, hAnc⟩
  · exact (Set.ncard_pos hfinC).mpr (by
      obtain ⟨a, ha⟩ := hγNe
      obtain ⟨co, hco⟩ := hAncNe a (hAnc a ha)
      exact ⟨co, mem_iUnion₂.mpr ⟨a, ha, hco⟩⟩)
  · exact fun i => ⟨hcpos _ (hcMem i), hcoreSize _ (hcoreMem _ (hcMem i))⟩
  · intro j
    have := (hcandSize _ (hAnc _ (haMem j))).2.2
    convert this using 2
    norm_num
  · intro i
    have h0 : 0 < c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * (eC i).radius :=
      mul_pos (Real.rpow_pos_of_pos hr _) (hcpos _ (hcMem i))
    rw [euclideanBall_eq_eBall h0, euclideanClosedBall_eq_closedEBall (htpos _).le]
    exact (hisoCA _ (hAnc _ (haMem (f i))) _ (hf i)).2
  · intro j
    have hp : 0 < 4 * (cRad d * (eA j).radius) := by have := htpos j; positivity
    rw [euclideanClosedBall_eq_closedEBall hp.le, euclideanClosedBall_eq_closedEBall hRpos.le]
    exact closedEBall_subset_of_eBall_subset hp
      ((hisoG γ hγg _ (haMem j)).1.trans (hisoG γ hγg _ (haMem j)).2.1)
  · intro i j hij
    exact hisoC _ (hcoreMem _ (hcMem i)) _ (hcoreMem _ (hcMem j)) fun h => hij (hCinj h)
  · intro j k hjk
    exact hisoA _ (hAnc _ (haMem j)) _ (hAnc _ (haMem k)) fun h => hjk (hAinj h)
  · intro β hβ j
    obtain ⟨h₁, h₂⟩ := hold' β hβ _ (hAnc _ (haMem j))
    exact h₁.trans h₂
  · intro x
    unfold RepairCtx.profile
    rw [finsum_mem_eq_sum_enum hCinj hCrange
        (fun co : CoreBall d => (co.radius / vecEuclideanNorm (x - co.center)) ^ (d - 2)),
      finsum_mem_eq_sum_enum hAinj hArange
        (fun a : CandBall d =>
          (min 1 (4 * (cRad d * a.radius) / vecEuclideanNorm (x - a.center))) ^ (d - 2))]
  · exact iUnion_closedEBall_enum hCrange (fun co => co.center) (fun co => 3.5 * co.radius)
      fun co hco => by have := hcpos co hco; positivity
  · exact iUnion_closedEBall_enum hCrange (fun co => co.center) (fun co => co.radius)
      fun co hco => (hcpos co hco).le
  · exact iUnion_eBall_enum hArange (fun a => a.center) (fun a => 1.01 * a.radius)
      fun a ha => by have := hapos a ha; positivity
  · exact iUnion_eBall_enum hArange (fun a => a.center) (fun a => 4 * (cRad d * a.radius))
      fun a ha => by have := hapos a ha; positivity

end IsotropicDrift.Construction

end
