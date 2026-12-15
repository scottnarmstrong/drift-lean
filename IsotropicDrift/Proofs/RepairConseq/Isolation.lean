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
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.Repair.AbsorptionInputs
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.Merge.Isolation
import IsotropicDrift.Proofs.Merge.Repair
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents

/-! # Separation and containment in the repair construction -/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem cores_isolated (c : RepairCtx d) (n i : ℕ) :
    IsIsolated 6 (c.coresAfter (c.activeAfter n) n i) := by
  cases i with
  | zero =>
    apply mergeOutput_isolated_of_pos_weight
    rintro B ⟨q, hq, _, _, y, r, hr, rfl⟩
    exact le_rfl
  | succ i =>
    have hpos : ∀ B ∈
        (fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) ''
          c.coresAfter (c.activeAfter n) n i ∪
        {b | ∃ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + i ∧ b = RepairCtx.labelBall β},
        1 ≤ B.weight := by
      rintro B (⟨co, hco, rfl⟩ | ⟨β, hβ, hk, rfl⟩) <;> exact le_rfl
    exact (mergeOutput_isolated_of_pos_weight hpos).mono (fun _ h => h.1)

private theorem cRad_one_le : (1 : ℝ) ≤ cRad d := by
  unfold cRad
  have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [hp]

private theorem four_hat_le_r {p : ConstructionParams d} {n : ℕ} {ρ : ℝ}
    (hC : 4 * cRad d ≤ p.S.r n ^ (1.76 * p.K.tau p.α))
    (hρ : ρ ≤ p.S.r n ^ (1 - 1.76 * p.K.tau p.α)) :
    4 * (cRad d * ρ) ≤ p.S.r n := by
  have hr := hierarchy_radius_pos p.S n
  calc
    _ = (4 * cRad d) * ρ := by ring
    _ ≤ p.S.r n ^ (1.76 * p.K.tau p.α) * p.S.r n ^ (1 - 1.76 * p.K.tau p.α) :=
      (mul_le_mul_of_nonneg_left hρ (by unfold cRad; positivity)).trans
        (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le _))
    _ = _ := by
      rw [← Real.rpow_add hr, show 1.76 * p.K.tau p.α + (1 - 1.76 * p.K.tau p.α) = 1 by ring,
        Real.rpow_one]

private theorem group_counts {c : RepairCtx d} {n : ℕ} {u : ℝ}
    (hIn : IsMergeInput u (c.groupInputs (c.activeAfter n) n))
    {γ : GroupBall d} (hγ : γ ∈ c.groups (c.activeAfter n) n) :
    (groupCores γ).encard ≤ c.p.capW0 n ∧ γ.ancestry.encard ≤ c.p.capW0 n := by
  have hD : (1 : ℝ) ≤ 4 := by norm_num
  constructor
  · apply mergeOutput_encard_ancestral_union_le hD hIn MBall.ancestry _ hγ
    rintro B ⟨_, a, ha, _, _, rfl⟩
    simpa only [mem_singleton_iff, iUnion_iUnion_eq_left] using
      (candidate_cores_finite c _ n a ha).cast_ncard_eq.ge
  · have he : (⋃ a ∈ γ.ancestry, ({a} : Set (CandBall d))) = γ.ancestry := by
      ext a
      constructor
      · intro h
        obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp h
        exact (mem_singleton_iff.mp hab).symm ▸ hb
      · intro h
        exact mem_iUnion₂.mpr ⟨a, h, mem_singleton a⟩
    rw [← he]
    apply mergeOutput_encard_ancestral_union_le hD hIn (fun a => {a}) _ hγ
    intro B hB
    have hw := (hIn.1 _ hB).2.2.1
    obtain ⟨_, a, ha, hq, _, rfl⟩ := hB
    simp only [mem_singleton_iff, iUnion_iUnion_eq_left, encard_singleton]
    exact_mod_cast hw

/-- **(c), isolation and inclusions** (Section 13): retained cores, candidates and groups are isolated
(`|y_i - y_j| > 6(r_core,i + r_core,j)`, `|x_α - x_α'| > R_sep(r̃_α + r̃_α')`,
`|x_γ - x_γ'| > 4(R_rep + R_rep')`); a core lies, with `B_{r^{.20τ} r_core}(y_i)`, in the ball of its
candidate; the balls `B_{4 r̂_α}(x_α)` of a group lie in `B̄_{2L^{-1/4}T}(x_α)`, which and the raw
clusters of its ancestry lie in `B̄_{R_rep}(x_γ)`; there are at most `W₀` cores and candidates. -/
theorem repair_isolation :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      (∀ co ∈ c.cores (c.activeAfter n) n, ∀ co' ∈ c.cores (c.activeAfter n) n, co ≠ co' →
        6 * (co.radius + co'.radius) < PDE.vecEuclideanNorm (co.center - co'.center)) ∧
      (∀ α ∈ c.candidates (c.activeAfter n) n, ∀ α' ∈ c.candidates (c.activeAfter n) n, α ≠ α' →
        p.K.rSep * (α.radius + α'.radius) < PDE.vecEuclideanNorm (α.center - α'.center)) ∧
      (∀ γ ∈ c.groups (c.activeAfter n) n, ∀ γ' ∈ c.groups (c.activeAfter n) n, γ ≠ γ' →
        4 * (γ.radius + γ'.radius) < PDE.vecEuclideanNorm (γ.center - γ'.center)) ∧
      (∀ α ∈ c.candidates (c.activeAfter n) n, ∀ co ∈ α.ancestry,
        co.carrier ⊆ α.carrier ∧
          eBall co.center (p.S.r n ^ (0.20 * p.K.tau p.α) * co.radius) ⊆ α.carrier) ∧
      (∀ γ ∈ c.groups (c.activeAfter n) n, ∀ α ∈ γ.ancestry,
        eBall α.center (4 * (cRad d * α.radius)) ⊆
          closedEBall α.center (2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1)) ∧
        closedEBall α.center (2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1)) ⊆
          closedEBall γ.center γ.radius ∧
        ∀ q ∈ groupRecords γ, c.cluster q ⊆ closedEBall γ.center γ.radius) ∧
      (∀ γ ∈ c.groups (c.activeAfter n) n, (groupCores γ).encard ≤ p.capW0 n ∧ γ.ancestry.encard ≤ p.capW0 n) := by
  have hscales : ForParameters fun (p : ConstructionParams d) =>
      ∀ n : ℕ, 4 * cRad d ≤ p.S.r n ^ (1.76 * p.K.tau p.α) := by
    apply forParameters_of_baseThreshold
    intro K E a ha _
    have ht := K.tau_pos ha
    obtain ⟨M, hM⟩ := ScaleParameters.eventually_const_le_r_rpow K ha (4 * cRad d)
      (show 0 < 1.76 * K.tau a by positivity)
    exact ⟨M, fun S hS _ _ _ _ => hM S hS⟩
  refine forParameters_imp₂ (forParameters_imp₂ admission_mergeInputs repair_sizes
    (fun p h₁ h₂ => show _ from And.intro h₁ h₂)) hscales ?_
  intro p ⟨hinputs, hsizes⟩ hscale c hc n hn hH hc5
  obtain ⟨hin, _, hCand, hGroup⟩ := hinputs c hc n hn hH hc5
  obtain ⟨_, hsizeCand, hsizeGroup⟩ := hsizes c hc n hn hH hc5
  subst p
  let r := c.p.S.r n
  let τ := c.p.K.tau c.p.α
  let u := max (2.3 * c.aRad (n + 1 - 5)) (6 * c.p.S.r (n - 1) ^ (-(2.25 * τ)) * r)
  have hr := hierarchy_radius_pos c.p.S n
  have ht := c.p.K.tau_pos c.p.S.one_lt_alpha
  have hu : 0 ≤ u := (mul_nonneg (mul_nonneg (by norm_num)
    (Real.rpow_nonneg (hierarchy_radius_pos c.p.S _).le _)) hr.le).trans (le_max_right _ _)
  have hiCand := mergeOutput_isolated_of_pos_weight (D := c.p.K.rSep) (W := c.p.capW0 n)
    (fun B hB => (hCand.1 B hB).2.2.1)
  have hiGroup := mergeOutput_isolated_of_pos_weight (D := 4) (W := c.p.capW0 n)
    (fun B hB => (hGroup.1 B hB).2.2.1)
  have hcore (a : CandBall d) (ha : a ∈ c.candidates (c.activeAfter n) n)
      (co : CoreBall d) (hco : co ∈ a.ancestry) :
      co.carrier ⊆ a.carrier ∧ eBall co.center (r ^ (0.20 * τ) * co.radius) ⊆ a.carrier := by
    obtain ⟨hco', hsub⟩ := c.candidate_ancestor hCand ha hco
    have hnonneg := ((coresAfter_input_and_absorption c n hu hin hH (le_max_right _ _) _).1.1
      co hco').1
    have hfac := Real.one_le_rpow (hierarchy_radius_one_le c.p.S n) (show 0 ≤ 0.20 * τ by
      dsimp only [τ]; positivity)
    refine ⟨fun x hx => hsub (show vecEuclideanNorm (x - co.center) ≤ _ from ?_),
      fun x hx => hsub (show vecEuclideanNorm (x - co.center) ≤ _ from hx.le)⟩
    exact (show vecEuclideanNorm (x - co.center) ≤ co.radius from hx).trans
      (le_mul_of_one_le_left hnonneg hfac)
  refine ⟨fun co hco co' hco' hne => lt_of_not_ge (cores_isolated c n _ hco hco' hne),
    fun a ha a' ha' hne => lt_of_not_ge (hiCand ha ha' hne),
    fun γ hγ γ' hγ' hne => lt_of_not_ge (hiGroup hγ hγ' hne),
    hcore, ?_, fun γ hγ => group_counts hGroup hγ⟩
  intro γ hγ a ha
  have hgroup (b : CandBall d) (hb : b ∈ γ.ancestry) :=
    c.group_ancestor hGroup hγ hb
  have hbase (b : CandBall d) (hb : b ∈ γ.ancestry) :
      4 * (cRad d * b.radius) ≤ 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) := by
    have h₁ := four_hat_le_r (hscale n) (hsizeCand b (hgroup b hb).1).2.1
    have h₂ : r ≤ r ^ (1 + 0.37 * τ) := by
      calc
        r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le c.p.S n)
          (by linarith only [ht])
    exact h₁.trans (h₂.trans (hsizeGroup γ hγ).1)
  refine ⟨fun x hx => (show vecEuclideanNorm (x - a.center) < _ from hx).le.trans (hbase a ha),
    (hgroup a ha).2.2, ?_⟩
  intro q hq
  obtain ⟨co, hco, hqco⟩ := hq
  obtain ⟨b, hb, hcob⟩ := mem_iUnion₂.mp hco
  obtain ⟨hco', _⟩ := c.candidate_ancestor hCand (hgroup b hb).1 hcob
  obtain ⟨_, _, _, hqsub⟩ := c.core_record hu hin hH (le_max_right _ _) hco' hqco
  have hb₀ : 0 ≤ b.radius := (mul_nonneg (Real.rpow_nonneg hr.le _)
    (hierarchy_radius_pos c.p.S _).le).trans (hsizeCand b (hgroup b hb).1).1
  have hrad : b.radius ≤ 4 * (cRad d * b.radius) := by
    have h := le_mul_of_one_le_left hb₀ (cRad_one_le (d := d))
    exact h.trans (le_mul_of_one_le_left (hb₀.trans h) (by norm_num))
  have hsub : b.carrier ⊆ closedEBall b.center
      (2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1)) :=
    fun x hx => (show vecEuclideanNorm (x - b.center) ≤ b.radius from hx).trans (hrad.trans (hbase b hb))
  exact hqsub.trans ((hcore b (hgroup b hb).1 co hcob).1.trans (hsub.trans (hgroup b hb).2.2))


end IsotropicDrift.Construction
