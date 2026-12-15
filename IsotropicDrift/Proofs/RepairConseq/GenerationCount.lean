/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Repair.AbsorptionInputs
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.Exponents

/-! # Counting the new labels by their qualifying records (Section 13) -/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem capN_mono {K : DimensionalConstants d} {a : ℝ} (S : ScaleParameters K a) :
    Monotone S.capN := by
  have ht := K.tau_pos S.one_lt_alpha
  have hsep : 0 ≤ K.rSep := (show 0 ≤ 24 * cRad d by unfold cRad; positivity).trans K.rSep_ge
  have hlog : 0 < Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
    Real.logb_pos (by norm_num) (by linarith only [K.two_le_cShell, hsep])
  have hs : 0 ≤ K.cSharp a := by unfold DimensionalConstants.cSharp; positivity
  intro i j hij
  unfold ScaleParameters.capN
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ hs
  exact_mod_cast (show S.m (i + 1) ≤ S.m (j + 1) from by
    rw [ScaleParameters.m, ScaleParameters.m, mShifted_eq_exponent, mShifted_eq_exponent]
    exact (Scales.exponent_strictMono ht S.one_le_mBase).monotone (by omega))

private theorem cluster_nonempty (c : RepairCtx d) (hd : 0 < d)
    {q : Record d} (hq : c.IsRecord q) : (c.cluster q).Nonempty := by
  obtain ⟨x, _, he⟩ := hq.1
  have hx : x ∈ (q.sites : Set (Vec d)) := he.symm ▸ Relation.ReflTransGen.refl
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨x, mem_iUnion₂.mpr ⟨x, hx, ?_⟩⟩
  change vecEuclideanNorm (x - x) < c.bRad q.date
  rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  unfold RepairCtx.bRad ScaleParameters.r
  positivity

private theorem mem_triple_cube {T : ℝ} {a b y z x : Vec d}
    (ha : a ∈ cube y T) (hb : b ∈ cube y T)
    (hz : vecEuclideanNorm (a - z) ≤ T / 4)
    (hx : vecEuclideanNorm (x - b) ≤ T / 4) : x ∈ cube z (3 * T) := by
  intro i _
  obtain ⟨ha₁, ha₂⟩ := ha i (mem_univ i)
  obtain ⟨hb₁, hb₂⟩ := hb i (mem_univ i)
  have hz' := abs_le.mp ((abs_apply_le_vecEuclideanNorm (a - z) i).trans hz)
  have hx' := abs_le.mp ((abs_apply_le_vecEuclideanNorm (x - b) i).trans hx)
  change -(T / 4) ≤ a i - z i ∧ a i - z i ≤ T / 4 at hz'
  change -(T / 4) ≤ x i - b i ∧ x i - b i ≤ T / 4 at hx'
  exact ⟨by linarith only [ha₂, hb₁, hz'.1, hx'.1],
    by linarith only [ha₁, hb₂, hz'.2, hx'.2]⟩

private theorem disjoint_of_ne_cores {c : RepairCtx d} {n : ℕ} {u : ℝ}
    (hIn : IsMergeInput u (c.coreInputs (c.activeAfter n) n))
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hLabel : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤ u) :
    (c.cores (c.activeAfter n) n).PairwiseDisjoint MBall.ancestry := by
  have hzero : 0 ≤ 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (hierarchy_radius_pos c.p.S _).le _))
      (hierarchy_radius_pos c.p.S _).le
  exact (coresAfter_input_and_absorption c n (hzero.trans hLabel) hIn hH hLabel _).1.2.1

theorem RepairCtx.newLabels_count (c : RepairCtx d) {n : ℕ} (hn : 8 ≤ n) (hd : 0 < d)
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    {u v w : ℝ} (hIn : IsMergeInput u (c.coreInputs (c.activeAfter n) n))
    (hLabel : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤ u)
    (hCand : IsMergeInput v (c.candInputs (c.activeAfter n) n))
    (hGroup : IsMergeInput w (c.groupInputs (c.activeAfter n) n))
    (hsub : ∀ a ∈ c.candidates (c.activeAfter n) n, ∀ co ∈ a.ancestry, co.carrier ⊆ a.carrier)
    (hca : ∀ a ∈ c.candidates (c.activeAfter n) n, a.radius ≤ c.p.S.r (n + 1) / 4)
    (hγr : ∀ γ ∈ c.admitted n, γ.radius ≤ c.p.S.r (n + 1) / 4) (y : Vec d) :
    {β ∈ c.newLabels n | β.center ∈ cube y (c.p.S.r (n + 1))}.encard ≤
      ((5 * (20 + c.p.S.capN (n + 1 + 3)) : ℕ) : ℕ∞) := by
  classical
  let T := c.p.S.r (n + 1)
  let A := {β ∈ c.newLabels n | β.center ∈ cube y T}
  change A.encard ≤ _
  rcases A.eq_empty_or_nonempty with hA | ⟨β₀, hβ₀⟩
  · rw [hA, encard_empty]
    exact zero_le
  obtain ⟨γ₀, hγ₀, a₀, ha₀, he₀⟩ := hβ₀.1
  have hc₀ : a₀.center ∈ cube y T := by simpa only [he₀] using hβ₀.2
  have hcen : vecEuclideanNorm (a₀.center - γ₀.center) ≤ T / 4 := by
    have h := (c.group_ancestor hGroup hγ₀.2.1 ha₀).2.2
    have ha : a₀.center ∈ closedEBall a₀.center (2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * T) := by
      change vecEuclideanNorm (a₀.center - a₀.center) ≤ _
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      have hL : 0 ≤ c.p.S.bigL n := by unfold ScaleParameters.bigL ScaleParameters.r; positivity
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL _)) (hierarchy_radius_pos c.p.S _).le
    exact (show vecEuclideanNorm (a₀.center - γ₀.center) ≤ γ₀.radius from h ha).trans (hγr γ₀ hγ₀)
  let J := n + 1 - 9
  let Q := {q ∈ c.recordsOfDate J | (c.cluster q ∩ cube γ₀.center (3 * T)).Nonempty}
  have hwitness (β : A) : ∃ (a : CandBall d) (co : CoreBall d) (q : Record d),
      β.val = ⟨a.center, a.radius, n + 1⟩ ∧ a ∈ c.candidates (c.activeAfter n) n ∧
      co ∈ a.ancestry ∧ co ∈ c.cores (c.activeAfter n) n ∧ Sum.inl q ∈ co.ancestry ∧ q ∈ Q := by
    obtain ⟨γ, hγ, a, ha, he⟩ := β.property.1
    obtain ⟨hac, hqual, _⟩ := c.group_ancestor hGroup hγ.2.1 ha
    obtain ⟨co, hco, q, hq, hdq⟩ := hqual
    obtain ⟨hco', _⟩ := c.candidate_ancestor hCand hac hco
    have hu : 0 ≤ u := (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (hierarchy_radius_pos c.p.S _).le _)) (hierarchy_radius_pos c.p.S _).le).trans hLabel
    obtain ⟨hrec, _, _, hqsub⟩ := c.core_record hu hIn hH hLabel hco' hq
    have hdate : q.date = J := by dsimp only [J]; omega
    obtain ⟨x, hx⟩ := cluster_nonempty c hd hrec.2
    have hxb : vecEuclideanNorm (x - a.center) ≤ T / 4 :=
      (show vecEuclideanNorm (x - a.center) ≤ a.radius from hsub a hac co hco (hqsub hx)).trans (hca a hac)
    have hxc : x ∈ cube γ₀.center (3 * T) := mem_triple_cube hc₀
      (by simpa only [he] using β.property.2) hcen hxb
    exact ⟨a, co, q, he, hac, hco, hco', hq, ⟨hdate, hrec.2⟩, x, hx, hxc⟩
  choose a co q hval ha hco hco' hq hQ using hwitness
  have hSep : 1 ≤ c.p.K.rSep := (by norm_num : (1 : ℝ) ≤ 6).trans (repair_sep_ge_six c.p.K)
  have hCand' : (c.candidates (c.activeAfter n) n).PairwiseDisjoint MBall.ancestry :=
    (mergeRoundsFn_input (W := c.p.capW0 n) hSep hCand _).1.2.1
  have hqinj : Function.Injective q := by
    intro b b' h
    have hcores : co b = co b' := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_of_ne_cores hIn hH hLabel (hco' b) (hco' b') hne)
        (hq b) (h.symm ▸ hq b')
    have hcand : a b = a b' := by
      by_contra hne
      exact Set.disjoint_left.mp (hCand' (ha b) (ha b') hne) (hco b) (hcores.symm ▸ hco b')
    exact Subtype.ext ((hval b).trans (hcand.symm ▸ (hval b').symm))
  have hcard : A.encard ≤ Q.encard :=
    ENat.card_le_card_of_injective (f := fun b : A => (⟨q b, hQ b⟩ : Q))
      (fun _ _ h => hqinj (congrArg Subtype.val h))
  have hT1 : c.T1 n γ₀ := hγ₀.2.2.1
  refine hcard.trans ((hT1 J (by dsimp only [J]; omega) (by dsimp only [J]; omega)).trans ?_)
  have hN := capN_mono c.p.S (show J + 8 ≤ n + 1 + 3 by dsimp only [J]; omega)
  exact_mod_cast ((Nat.add_le_add_left hN 20).trans (by omega))

end IsotropicDrift.Construction
