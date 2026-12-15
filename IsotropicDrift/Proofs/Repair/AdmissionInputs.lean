/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.Repair.InputGeometry
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.Repair.RecordInputs
import IsotropicDrift.Proofs.Repair.AbsorptionInputs
import IsotropicDrift.Proofs.Merge.Repair
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Foundations.Params.Caps
import IsotropicDrift.Foundations.Params.Exponents

/-!
# Merge inputs for admission

The record and absorption estimates give the final core radius bound. The candidate and group
inputs are concentric replacements of those outputs and carry singleton ancestries (Section 13).
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem singleton_ancestry_input {ι : Type*} {F G : Set (MBall d ι)}
    {u v : ℝ} (hF : IsMergeInput u F) (hG : G ⊆ F)
    (f : MBall d ι → MBall d (MBall d ι))
    (hcenter : ∀ B, (f B).center = B.center) (hancestry : ∀ B ∈ G, (f B).ancestry = {B})
    (hbound : ∀ B ∈ G, 0 ≤ (f B).radius ∧ (f B).radius ≤ v ∧ 1 ≤ (f B).weight) :
    IsMergeInput v (f '' G) := by
  refine ⟨?_, pairwiseDisjoint_ancestry_singleton_image f hancestry,
    finite_meeting_of_finite_centers (u := v) ?_
      (finite_centers_image f hcenter hF.finite_centers (Set.image_mono hG))⟩
  · rintro B ⟨A, hA, rfl⟩
    obtain ⟨hp, hr, hw⟩ := hbound A hA
    exact ⟨hp, hr, hw, hancestry A hA ▸ singleton_nonempty A⟩
  · rintro B ⟨A, hA, rfl⟩
    exact (hbound A hA).2.1

private theorem candInputs_input (c : RepairCtx d) (n : ℕ) {u : ℝ}
    (hF : IsMergeInput u (c.cores (c.activeAfter n) n)) :
    IsMergeInput
      (max (c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n + 1 - 9))
        (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * u))
      (c.candInputs (c.activeAfter n) n) := by
  let a := c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n + 1 - 9)
  let b := c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α)
  let f (B : CoreBall d) : CandBall d := ⟨B.center, max a (b * B.radius), 1, {B}⟩
  have heq : c.candInputs (c.activeAfter n) n = f '' c.cores (c.activeAfter n) n := by
    ext B
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨A, hA, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      exact ⟨A, hA, rfl⟩
  rw [heq]
  have ha : 0 ≤ a := by unfold a ScaleParameters.r; positivity
  have hb : 0 ≤ b := by unfold b ScaleParameters.r; positivity
  apply singleton_ancestry_input hF Subset.rfl f (fun _ => rfl) (fun _ _ => rfl)
  intro B hB
  exact ⟨ha.trans (le_max_left _ _),
    max_le_max le_rfl (mul_le_mul_of_nonneg_left (hF.1 B hB).2.1 hb), le_rfl⟩

private theorem groupInputs_input (c : RepairCtx d) (n : ℕ) {u : ℝ}
    (hF : IsMergeInput u (c.candidates (c.activeAfter n) n)) :
    IsMergeInput (2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1))
      (c.groupInputs (c.activeAfter n) n) := by
  let r := 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1)
  let f (B : CandBall d) : GroupBall d := ⟨B.center, r, B.ancestry.ncard, {B}⟩
  let G := {B ∈ c.candidates (c.activeAfter n) n |
    9 ≤ n + 1 ∧ Qualifies n B ∧ ¬ ∃ q, c.Vetoes (c.activeAfter n) n q B}
  have heq : c.groupInputs (c.activeAfter n) n = f '' G := by
    ext B
    constructor
    · rintro ⟨hn, A, hA, hq, hv, rfl⟩
      exact ⟨A, ⟨hA, hn, hq, hv⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hn, hq, hv⟩, rfl⟩
      exact ⟨hn, A, hA, hq, hv, rfl⟩
  rw [heq]
  have hr : 0 ≤ r := by unfold r ScaleParameters.bigL ScaleParameters.r; positivity
  apply singleton_ancestry_input hF (fun _ h => h.1) f (fun _ => rfl) (fun _ _ => rfl)
  intro B hB
  refine ⟨hr, le_rfl, Nat.succ_le_iff.mpr ?_⟩
  exact (Set.ncard_pos (candidate_cores_finite c _ n B hB.1)).mpr (hF.1 B hB.1).2.2.2

private theorem core_radius_after {p : ConstructionParams d} {u : ℝ} {n i : ℕ} (hi : i ≤ 4)
    (hu0 : 0 ≤ u) (hu : u ≤ p.S.r n ^ (1 - 1.975 * p.K.tau p.α))
    (hcap : (p.capW1 n : ℝ) ^ 2 * (4 * p.K.rSep + 4) ^ p.capW1 n ≤
      p.S.r n ^ (0.001 * p.K.tau p.α)) :
    (28 : ℝ) ^ (p.capW0 n - 1 + i * (p.capW1 n - 1)) * u ≤
      p.S.r n ^ (1 - 1.97 * p.K.tau p.α) := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hr₁ : 1 ≤ p.S.r n := by
    unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  have ht := p.K.tau_pos p.S.one_lt_alpha
  have hC : 6 ≤ p.K.rSep := by
    have hC₀ : 0 ≤ (12 : ℝ) ^ d := by positivity
    have := p.K.rSep_ge
    unfold cRad at this
    linarith only [this, hC₀]
  have h28 : 28 ≤ 4 * p.K.rSep + 4 := by linarith only [hC]
  have hW : p.capW0 n ≤ p.capW1 n := by
    unfold ConstructionParams.capW0 ConstructionParams.capW1
    apply Nat.mul_le_mul_right
    have hpow : 0 < (3 : ℕ) ^ d := by positivity
    omega
  have hW1 : 1 ≤ p.capW1 n := by
    unfold ConstructionParams.capW1
    have hpos : 0 < (3 : ℕ) ^ d := by positivity
    exact Nat.mul_pos (by omega) (by omega)
  have hW1' : (1 : ℝ) ≤ p.capW1 n := by exact_mod_cast hW1
  have hpow : (28 : ℝ) ^ p.capW1 n ≤ p.S.r n ^ (0.001 * p.K.tau p.α) := by
    calc
      _ ≤ (4 * p.K.rSep + 4) ^ p.capW1 n := pow_le_pow_left₀ (by norm_num) h28 _
      _ ≤ _ := (le_mul_of_one_le_left (pow_nonneg ((by norm_num : 0 ≤ (28 : ℝ)).trans h28) _)
        (one_le_pow₀ hW1')).trans hcap
  have he : p.capW0 n - 1 + i * (p.capW1 n - 1) ≤ p.capW1 n * (i + 1) := by
    rw [Nat.mul_succ, Nat.mul_comm (p.capW1 n) i, Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) ((Nat.sub_le _ _).trans hW)
  have hp : (28 : ℝ) ^ (p.capW0 n - 1 + i * (p.capW1 n - 1)) ≤
      p.S.r n ^ (0.005 * p.K.tau p.α) := by
    calc
      _ ≤ (28 : ℝ) ^ (p.capW1 n * (i + 1)) := pow_le_pow_right₀ (by norm_num) he
      _ = ((28 : ℝ) ^ p.capW1 n) ^ (i + 1) := pow_mul _ _ _
      _ ≤ (p.S.r n ^ (0.001 * p.K.tau p.α)) ^ (i + 1) :=
        pow_le_pow_left₀ (by positivity) hpow _
      _ ≤ _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        apply Real.rpow_le_rpow_of_exponent_le hr₁
        have hi' : ((i + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (show i + 1 ≤ 5 by omega)
        linarith only [mul_le_mul_of_nonneg_left hi' (show 0 ≤ 0.001 * p.K.tau p.α by positivity)]
  calc
    _ ≤ p.S.r n ^ (0.005 * p.K.tau p.α) * p.S.r n ^ (1 - 1.975 * p.K.tau p.α) :=
      mul_le_mul hp hu hu0 (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring

/-- The inputs of the record, absorption, candidate and group merges are locally finite with
disjoint nonempty ancestries, positive weights and bounded radii (Section 13).
The absorption bound iterates the retained-radius bound at separation `6` (Section 13). -/
theorem admission_mergeInputs :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      let A := c.activeAfter n
      let u := max (2.3 * c.aRad (n + 1 - 5))
        (6 * p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n)
      IsMergeInput u (c.coreInputs A n) ∧
      (∀ i < n + 1 - max 9 (n - 3),
        let k := max 9 (n - 3) + i
        IsMergeInput ((28 : ℝ) ^ (p.capW0 n - 1 + i * (p.capW1 n - 1)) * u)
          ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' c.coresAfter A n i ∪
            {b | ∃ β ∈ (c.st n).labels, β.generation = k ∧ b = RepairCtx.labelBall β})) ∧
      IsMergeInput
        (max (p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9))
          (p.S.r n ^ (0.20 * p.K.tau p.α) * p.S.r n ^ (1 - 1.97 * p.K.tau p.α)))
        (c.candInputs A n) ∧
      IsMergeInput (2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1)) (c.groupInputs A n) := by
  apply forParameters_of_baseThreshold
  intro K E α hα hαd
  have hd : 3 ≤ d := by
    by_contra! h
    have hd' : (d : ℝ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
    linarith only [hα, hαd, hd']
  obtain ⟨M, hM⟩ := eventually_core_input_radius (K := K) hα
  obtain ⟨N, hN⟩ := ScaleParameters.eventually_cap_powers (K := K) hd hα
  refine ⟨max M N, ?_⟩
  intro S hS η Lam _ _ c hc n hn hH _
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  change c.p = p at hc
  change IsAdmissibleHierarchy p.S n (c.st n).labels at hH
  rw [← hc] at hH
  have hscale := hM S ((le_max_left _ _).trans hS) n hn
  have hcap := (hN S ((le_max_right _ _).trans hS) n).1
  let r := c.p.S.r n
  let τ := c.p.K.tau c.p.α
  let v := 6 * c.p.S.r (n - 1) ^ (-(2.25 * τ)) * r
  let u := max (2.3 * c.aRad (n + 1 - 5)) v
  have hscale' : u ≤ r ^ (1 - 1.975 * τ) := by
    unfold u v r τ RepairCtx.aRad
    rw [hc]
    exact hscale
  have hcap' : (c.p.capW1 n : ℝ) ^ 2 * (4 * c.p.K.rSep + 4) ^ c.p.capW1 n ≤
      r ^ (0.001 * τ) := by
    unfold r τ
    rw [hc]
    exact hcap
  have hv : 0 ≤ v := by unfold v r ScaleParameters.r; positivity
  have hu : 0 ≤ u := hv.trans (le_max_right _ _)
  have hcore := coreInputs_isMergeInput c (by omega) n (u := u) (le_max_left _ _) c.aRad_mono
  have hcore' (i : ℕ) := coresAfter_input_and_absorption c n hu hcore hH (le_max_right _ _) i
  let j := n + 1 - max 9 (n - 3)
  have hj : j ≤ 4 := by dsimp only [j]; omega
  have hcores : IsMergeInput (r ^ (1 - 1.97 * τ)) (c.cores (c.activeAfter n) n) :=
    (hcore' j).1.mono Subset.rfl (core_radius_after hj hu hscale' hcap')
  have hCand := candInputs_input c n hcores
  have hSep : 1 ≤ c.p.K.rSep := by
    have hCr : 0 ≤ (12 : ℝ) ^ d := by positivity
    have h := c.p.K.rSep_ge
    unfold cRad at h
    linarith only [h, hCr]
  have hCandidates : IsMergeInput _ (c.candidates (c.activeAfter n) n) :=
    (mergeRoundsFn_input (W := c.p.capW0 n) hSep hCand _).1
  have hGroup := groupInputs_input c n hCandidates
  dsimp only [p] at hc
  rw [← hc]
  exact ⟨hcore, fun i _ => (hcore' i).2, hCand, hGroup⟩

end IsotropicDrift.Construction
