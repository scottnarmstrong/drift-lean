/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.RepairConseq.GenerationCount
import IsotropicDrift.Proofs.RepairConseq.Isolation
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.Repair.InputGeometry
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents

/-! # Admissibility of the updated hierarchy (Section 13) -/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem nextLabels_count (c : RepairCtx d) (n : ℕ)
    (hH : IsHierarchy n (c.st n).labels) (hcount : LabelCountFive c.p.S (c.st n).labels)
    (hnew : ∀ y : Vec d, {β ∈ c.newLabels n | β.center ∈ cube y (c.p.S.r (n + 1))}.encard ≤
      ((5 * (20 + c.p.S.capN (n + 1 + 3)) : ℕ) : ℕ∞)) :
    LabelCountFive c.p.S (c.nextLabels n) := by
  intro k y
  by_cases hk : k = n + 1
  · subst k
    refine (encard_mono ?_).trans (hnew y)
    rintro β ⟨hβ, hβgen, hβcube⟩
    refine ⟨hβ.resolve_left ?_, hβcube⟩
    intro hold
    have hgen := (hH.1 β hold).2.2
    rw [hβgen] at hgen
    exact (Nat.not_succ_le_self n) hgen
  · refine (encard_mono ?_).trans (hcount k y)
    rintro β ⟨hβ, hβgen, hβcube⟩
    refine ⟨hβ.resolve_right ?_, hβgen, hβcube⟩
    rintro ⟨γ, _, a, _, he⟩
    exact hk (hβgen.symm.trans (congrArg Label.generation he))

private theorem newLabels_finite_centers (c : RepairCtx d) {n : ℕ} {u : ℝ}
    (hCand : IsMergeInput u (c.candidates (c.activeAfter n) n))
    {w : ℝ} (hGroup : IsMergeInput w (c.groupInputs (c.activeAfter n) n))
    (S : Set (Vec d)) (hS : Bornology.IsBounded S) :
    {β ∈ c.newLabels n | β.center ∈ S}.Finite := by
  obtain ⟨M, hM⟩ := hS.subset_closedBall (0 : Vec d)
  refine ((hCand.finite_centers M).image
    (fun a : CandBall d => (⟨a.center, a.radius, n + 1⟩ : Label d))).subset ?_
  rintro β ⟨⟨γ, hγ, a, ha, rfl⟩, hβ⟩
  have hc := (c.group_ancestor hGroup hγ.2.1 ha).1
  refine ⟨a, ⟨hc, ?_⟩, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hM hβ

private theorem hierarchy_count_of_count_five (p : ConstructionParams d) (hd : 0 < d)
    {H : Set (Label d)} (hcount : LabelCountFive p.S H) (k : ℕ) (y : Vec d) :
    {β ∈ H | β.generation = k ∧ β.center ∈ cube y (p.S.r k)}.encard ≤
      ((10 ^ d * (20 + p.S.capN (k + 3)) : ℕ) : ℕ∞) := by
  refine (hcount k y).trans ?_
  have hd' : (10 : ℕ) ≤ 10 ^ d := by
    calc
      10 = (10 : ℕ) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hd
  exact_mod_cast Nat.mul_le_mul_right (20 + p.S.capN (k + 3))
    ((by decide : (5 : ℕ) ≤ 10).trans hd')

/-- **(e), new generation** (Section 13): `ℋ_t = ℋ_n ∪ {new labels}` is admissible at stage `t` with the
count `e.ind.count`, and every admitted group has `R_rep ≤ T`. -/
theorem new_generation :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      IsAdmissibleHierarchy p.S (n + 1) (c.nextLabels n) ∧ LabelCountFive p.S (c.nextLabels n) ∧
        ∀ γ ∈ c.admitted n, γ.radius ≤ p.S.r (n + 1) := by
  have hscales : ForParameters fun (p : ConstructionParams d) =>
      0 < d ∧ 40 ≤ p.S.mBase ∧ ∀ n : ℕ, (4 : ℝ) ≤ p.S.r n ^ (0.12 * p.K.tau p.α) := by
    apply forParameters_of_baseThreshold
    intro K E a ha had
    have hd := repair_dim_ge_three ha had
    have ht := K.tau_pos ha
    obtain ⟨M, hM⟩ := ScaleParameters.eventually_const_le_r_rpow K ha 4
      (show 0 < 0.12 * K.tau a by positivity)
    exact ⟨max 40 M, fun S hS _ _ _ _ => ⟨by omega, (le_max_left _ _).trans hS,
      hM S ((le_max_right _ _).trans hS)⟩⟩
  refine forParameters_imp₂
    (forParameters_imp₂ admission_mergeInputs repair_sizes (fun _ => And.intro))
    (forParameters_imp₂ repair_isolation hscales (fun _ => And.intro)) ?_
  intro p ⟨hinputs, hsizes⟩ ⟨hisol, hd, hm, hscale⟩ c hc n hn hH hc5
  obtain ⟨hin, _, hCand, hGroup⟩ := hinputs c hc n hn hH hc5
  obtain ⟨_, hsizeCand, hsizeGroup⟩ := hsizes c hc n hn hH hc5
  obtain ⟨_, hsep, _, hsub, _, _⟩ := hisol c hc n hn hH hc5
  subst p
  let r := c.p.S.r n
  let T := c.p.S.r (n + 1)
  let τ := c.p.K.tau c.p.α
  have ht := c.p.K.tau_pos c.p.S.one_lt_alpha
  have hr := hierarchy_radius_pos c.p.S n
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hc' : (4 : ℝ) ≤ c.p.S.bigL n := by
    refine (hscale n).trans ((Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le c.p.S n)
      (show 0.12 * τ ≤ τ / 2 by dsimp only [τ]; linarith only [ht])).trans
      (repair_entrance_ratio c.p.S hm n).1)
  have hquarter : r ≤ T / 4 := by
    change c.p.S.r n ≤ c.p.S.r (n + 1) / 4
    rw [le_div_iff₀ (by norm_num), repair_radius_next, mul_comm (c.p.S.r n) 4]
    exact mul_le_mul_of_nonneg_right hc' hr.le
  have hca (a : CandBall d) (ha : a ∈ c.candidates (c.activeAfter n) n) : a.radius ≤ T / 4 :=
    (hsizeCand a ha).2.1.trans ((by
      conv_rhs => rw [← Real.rpow_one r]
      exact Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le c.p.S n)
        (show 1 - 1.76 * τ ≤ 1 by dsimp only [τ]; linarith only [ht]) : r ^ (1 - 1.76 * τ) ≤ r).trans hquarter)
  have hγr (γ : GroupBall d) (hγ : γ ∈ c.admitted n) : γ.radius ≤ T / 4 := by
    have hp : r ^ (-(0.12 * τ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hr.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (hscale n)
    exact (hsizeGroup γ hγ.2.1).2.2.trans ((mul_le_mul_of_nonneg_right hp hT.le).trans_eq (by ring))
  have hcount : LabelCountFive c.p.S (c.nextLabels n) :=
    nextLabels_count c n hH.1 hc5
      (c.newLabels_count hn hd hH hin (le_max_right _ _) hCand hGroup
        (fun a ha co hco => (hsub a ha co hco).1) hca hγr)
  have hPos (a : CandBall d) (ha : a ∈ c.candidates (c.activeAfter n) n) : 0 < a.radius :=
    (mul_pos (Real.rpow_pos_of_pos hr _) (hierarchy_radius_pos c.p.S _)).trans_le (hsizeCand a ha).1
  have hD : 1 ≤ c.p.K.rSep := (by norm_num : (1 : ℝ) ≤ 6).trans (repair_sep_ge_six c.p.K)
  have hCand' : IsMergeInput _ (c.candidates (c.activeAfter n) n) :=
    (mergeRoundsFn_input (W := c.p.capW0 n) hD hCand _).1
  refine ⟨⟨?_, ?_, ?_, hierarchy_count_of_count_five c.p hd hcount⟩, hcount,
    fun γ hγ => (hγr γ hγ).trans (by dsimp only [T]; linarith only [hT])⟩
  · constructor
    · intro β hβ
      rcases hβ with hβ | ⟨γ, hγ, a, ha, rfl⟩
      · obtain ⟨hpos, h9, hg⟩ := hH.1.1 β hβ
        exact ⟨hpos, h9, hg.trans (Nat.le_succ n)⟩
      · exact ⟨hPos a (c.group_ancestor hGroup hγ.2.1 ha).1, by change 9 ≤ n + 1; omega, le_rfl⟩
    · intro S hS
      refine ((hH.1.2 S hS).union (newLabels_finite_centers c hCand' hGroup S hS)).subset ?_
      rintro β ⟨hβ, hx⟩
      exact hβ.elim (fun h => Or.inl ⟨h, hx⟩) (fun h => Or.inr ⟨h, hx⟩)
  · intro β hβ β' hβ' hne he
    rcases hβ with hβ | ⟨γ, hγ, a, ha, rfl⟩ <;>
      rcases hβ' with hβ' | ⟨γ', hγ', a', ha', rfl⟩
    · exact hH.2.1 β hβ β' hβ' hne he
    · change β.generation = n + 1 at he
      have hgen := (hH.1.1 β hβ).2.2
      rw [he] at hgen
      exact False.elim ((Nat.not_succ_le_self n) hgen)
    · change n + 1 = β'.generation at he
      have hgen := (hH.1.1 β' hβ').2.2
      rw [← he] at hgen
      exact False.elim ((Nat.not_succ_le_self n) hgen)
    · exact (hsep a (c.group_ancestor hGroup hγ.2.1 ha).1 a'
        (c.group_ancestor hGroup hγ'.2.1 ha').1 (fun h => hne (by cases h; rfl))).le
  · intro β hβ
    rcases hβ with hβ | ⟨γ, hγ, a, ha, rfl⟩
    · exact hH.2.2.1 β hβ
    · have hsize := hsizeCand a (c.group_ancestor hGroup hγ.2.1 ha).1
      change c.p.S.r (n + 1 - 1) ^ (2.1 * τ) * c.p.S.r (n + 1 - 9) ≤ a.radius ∧
        cRad d * a.radius ≤ c.p.S.r (n + 1 - 1) ^ (-(2.25 * τ)) * T
      rw [Nat.add_sub_cancel]
      refine ⟨hsize.1, ?_⟩
      have hnonneg : 0 ≤ c.p.S.r n ^ (-(2.25 * τ)) * T :=
        mul_nonneg (Real.rpow_nonneg hr.le _) hT.le
      linarith only [hsize.2.2, hnonneg]



end IsotropicDrift.Construction
