/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Construction.Quotient
public import IsotropicDrift.Proofs.UpdateRecords.Prefix
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.ContractionStep.Stopping
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.FixedObstacle.Locality
import IsotropicDrift.Proofs.Hierarchy.QuotientLocal
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# The thresholds for the reach of the repair step (Section 13)

The library deterministic facts used by the locality of the step, gathered at one set of
parameters, and the proof that they hold under the common prefix of the run statements.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The deterministic facts at one set of parameters used by the reach of the step (Section 13). -/
structure RecLocScales (p : ConstructionParams d) : Prop where
  facts : UpdateRecords.Facts p
  sizes : ∀ (c : RepairCtx d), c.p = p →
    ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
      LabelCountFive p.S (c.st n).labels →
    (∀ co ∈ c.cores (c.activeAfter n) n, co.radius ≤ p.S.r n ^ (1 - 1.97 * p.K.tau p.α)) ∧
    (∀ α ∈ c.candidates (c.activeAfter n) n,
      p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9) ≤ α.radius ∧
      α.radius ≤ p.S.r n ^ (1 - 1.76 * p.K.tau p.α) ∧
      4 * (cRad d * α.radius) ≤
        (1 / 100 : ℝ) * p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1)) ∧
    (∀ γ ∈ c.groups (c.activeAfter n) n,
      p.S.r n ^ (1 + 0.37 * p.K.tau p.α) ≤ 2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1) ∧
      2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1) ≤ γ.radius ∧
      γ.radius ≤ p.S.r n ^ (-(0.12 * p.K.tau p.α)) * p.S.r (n + 1))
  inputs : ∀ (c : RepairCtx d), c.p = p →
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
    IsMergeInput (2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1)) (c.groupInputs A n)
  caps : ∀ n : ℕ, 8 ≤ n →
    (p.capW1 n : ℝ) ^ 2 * (4 * p.K.rSep + 4) ^ p.capW1 n ≤ p.S.r n ^ (0.001 * p.K.tau p.α)
  coreRadius : ∀ n : ℕ, 8 ≤ n →
    max (2.3 * (262 * Real.sqrt d * (p.S.capN (n + 1 - 5 + 8) : ℝ) * p.S.r (n + 1 - 5)))
      (6 * p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n) ≤
      p.S.r n ^ (1 - 1.975 * p.K.tau p.α)
  fixed : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
    ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cAttach d → ∀ L : Set (LBall d), IsRescaledList H A L →
    ∀ t : ℝ, 1.05 ≤ t → t ≤ 2.50 → ∀ (H' : Set (Label d)) (L' : Set (LBall d)),
    IsAdmissibleHierarchy p.S n H' → IsRescaledList H' A L' → ∀ E : Set (PDE.Vec d),
    {c ∈ L | eucInfDist c.center E ≤ ENNReal.ofReal (p.S.r n)} =
      {c ∈ L' | eucInfDist c.center E ≤ ENNReal.ofReal (p.S.r n)} →
    ballsMeeting E (obstacleBalls t L) = ballsMeeting E (obstacleBalls t L')
  quot : ∀ (n : ℕ) (H H' : Set (Label d)),
    IsAdmissibleHierarchy p.S n H → IsAdmissibleHierarchy p.S n H' →
    ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cRad d * cAttach d → ∀ L L' : Set (LBall d),
    IsRescaledList H A L → IsRescaledList H' A L' →
    ∀ σ' : ℝ, 0 < σ' → ∀ x : PDE.Vec d,
    meetingRadius (ballsOfList L) (closedEBall x (2 * σ')) ≤ ENNReal.ofReal (σ' / 10) →
    {B ∈ ballsOfList L | (closedEBall B.1 B.2 ∩ closedEBall x (2 * σ')).Nonempty} =
      {B ∈ ballsOfList L' | (closedEBall B.1 B.2 ∩ closedEBall x (2 * σ')).Nonempty} →
    ∀ G G' : Set (PDE.Vec d), IsClosed G → G.Nonempty → IsClosed G' → G'.Nonempty →
    G ∩ closedEBall x (2 * σ') = G' ∩ closedEBall x (2 * σ') →
    min (quotientDistSet (ballsOfList L) G x) (ENNReal.ofReal σ') =
      min (quotientDistSet (ballsOfList L') G' x) (ENNReal.ofReal σ')

private theorem recLoc_forParameters_of_hierarchy
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForHierarchyScales d Ψ) : ForParameters fun p => Ψ p.K p.α p.S := by
  unfold ForHierarchyScales ForParameters EventuallyDim EventuallyScales at *
  iterate 8
    filter_upwards [h] with _ h
  intro K hA hEff hSep hShell h0 E hB hCap hDep α hα hd
  specialize h K hA hEff hSep hShell h0 E hB hCap hDep α hα hd
  iterate 2
    filter_upwards [h] with _ h
  intro S hS Lam _ _
  exact h S hS

private theorem recLoc_forParameters (hd : 3 ≤ d) :
    ForParameters fun p : ConstructionParams d => UpdateRecords.Facts p → RecLocScales p := by
  have hcore : ForParameters fun p : ConstructionParams d => ∀ n : ℕ, 8 ≤ n →
      max (2.3 * (262 * Real.sqrt d * (p.S.capN (n + 1 - 5 + 8) : ℝ) * p.S.r (n + 1 - 5)))
        (6 * p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n) ≤
        p.S.r n ^ (1 - 1.975 * p.K.tau p.α) := by
    apply forParameters_of_baseThreshold
    intro K E α hα _
    obtain ⟨M, hM⟩ := eventually_core_input_radius (d := d) (K := K) hα
    exact ⟨M, fun S hS _ _ _ _ => hM S hS⟩
  obtain ⟨C, hcaps⟩ := merge_caps (d := d)
  have hfix := recLoc_forParameters_of_hierarchy (fixed_local hd)
  have hquot := recLoc_forParameters_of_hierarchy (quotientDist_truncation_local hd)
  have h1 := forParameters_imp₂ (repair_sizes (d := d)) (admission_mergeInputs (d := d))
    (R := fun p => _ ∧ _) (fun _ a b => And.intro a b)
  have h2 := forParameters_imp₂ hcaps hcore (R := fun p => _ ∧ _) (fun _ a b => And.intro a b)
  have h3 := forParameters_imp₂ hfix hquot (R := fun p => _ ∧ _) (fun _ a b => And.intro a b)
  have h12 := forParameters_imp₂ h1 h2 (R := fun p => _ ∧ _) (fun _ a b => And.intro a b)
  refine forParameters_imp₂ h12 h3 fun p a b hF => ?_
  exact
    { facts := hF
      sizes := a.1.1
      inputs := a.1.2
      caps := fun n hn => (a.2.1 n hn).1
      coreRadius := a.2.2
      fixed := fun n H hH A hA hA' L hL t ht ht' => b.1 n H hH A hA hA' L hL t ht ht'
      quot := b.2 }

/-- The facts of the reach hold under the common prefix of the run statements. -/
theorem forConstructionsK_of_recLocScales (hd : 3 ≤ d)
    {Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      Measure Ω → (Ω → Realization d) → Prop}
    (h : ∀ p, RecLocScales p → ∀ (kit : Kit d) (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) (X : Ω → Realization d), Ψ p kit P X) :
    ForConstructionsK Ψ := by
  have hF : ForConstructionsK (d := d) fun p _ _ _ _ _ => UpdateRecords.Facts p :=
    UpdateRecords.forConstructionsK_of_facts fun _ hF _ _ _ _ _ => hF
  have hQ := forConstructionsK_of_forParameters (recLoc_forParameters hd)
  refine (hF.and hQ).mono ?_
  intro p kit Ω _ P X hh
  exact h p (hh.2 hh.1) kit Ω P X

namespace RecLocScales

variable {p : ConstructionParams d} (H : RecLocScales p)

include H

omit H in
theorem recLoc_tau_pos : 0 < p.K.tau p.α := p.K.tau_pos p.S.one_lt_alpha

/-- A large power `r_n^{aτ}`, `a ≥ .05`, dominates the constant `4800`. -/
theorem large (n : ℕ) {a : ℝ} (ha : 0.05 ≤ a) :
    2400 * cRad d ≤ p.S.r n ^ (a * p.K.tau p.α) :=
  (H.facts.const n).trans (Real.rpow_le_rpow_of_exponent_le
    ((by norm_num : (1 : ℝ) ≤ 3).trans (UpdateRecords.three_le_r p.S n))
    (mul_le_mul_of_nonneg_right ha recLoc_tau_pos.le))

omit H in
theorem recLoc_const_large (d : ℕ) : (10000 : ℝ) ≤ 2400 * cRad d := by
  have h : 14 ≤ cRad d ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact Or.inr h
    · refine Or.inl ?_
      have h12 : (12 : ℝ) ^ 1 ≤ 12 ^ d := pow_le_pow_right₀ (by norm_num) h
      unfold cRad
      linarith only [h12]
  rcases h with h | h
  · linarith only [h]
  · subst h
    norm_num [cRad]

/-- `10⁴ C_rad r_n ≤ r_{n+1}`. -/
theorem separation (n : ℕ) : 10000 * (cRad d * p.S.r n) ≤ p.S.r (n + 1) := by
  have hr := hierarchy_radius_pos p.S n
  have hr1 : 1 ≤ p.S.r n := (by norm_num : (1 : ℝ) ≤ 3).trans (UpdateRecords.three_le_r p.S n)
  have hC : 0 ≤ cRad d := by unfold cRad; positivity
  have h1 := H.large n (a := 0.25) (by norm_num)
  have h2 := H.large n (a := 0.25) (by norm_num)
  have hL := (repair_entrance_ratio p.S H.facts.base n).1
  have hsplit : p.S.r n ^ (p.K.tau p.α / 2) =
      p.S.r n ^ (0.25 * p.K.tau p.α) * p.S.r n ^ (0.25 * p.K.tau p.α) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hmain : 10000 * cRad d ≤ p.S.bigL n := by
    refine le_trans ?_ hL
    rw [hsplit]
    refine mul_le_mul ((recLoc_const_large d).trans h1) ?_ hC (Real.rpow_nonneg hr.le _)
    exact le_trans (by linarith only [hC]) h2
  rw [repair_radius_next, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hmain hr.le

theorem ten_thousand_le (n : ℕ) (hd : 0 < d) : 10000 * p.S.r n ≤ p.S.r (n + 1) := by
  have hr := hierarchy_radius_pos p.S n
  have h12 : (12 : ℝ) ^ 1 ≤ 12 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hC : 1 ≤ cRad d := by
    unfold cRad
    linarith only [h12]
  refine le_trans ?_ (H.separation n)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le hC) (by norm_num)

/-- `A_h ≤ T / 7` and `b_h ≤ T / 30` for `h ≤ n`, `T = r_{n+1}`. -/
theorem cluster_radii (c : RepairCtx d) (hc : c.p = p) {h n : ℕ} (hh : h ≤ n) :
    c.aRad h ≤ p.S.r (n + 1) / 7 ∧ c.bRad h ≤ p.S.r (n + 1) / 30 := by
  subst hc
  have hd := H.facts.dim
  have hnext := UpdateRecords.cap_next c.p.S hd H.facts.cap H.facts.base n
  have hr := hierarchy_radius_pos c.p.S h
  have hs : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hN : (1 : ℝ) ≤ c.p.S.capN (n + 8) := by
    exact_mod_cast Nat.succ_le_of_lt (capN_pos hd c.p.S (n + 8))
  have hNh : (c.p.S.capN (h + 8) : ℝ) ≤ c.p.S.capN (n + 8) :=
    Nat.cast_le.mpr (UpdateRecords.capN_monotone c.p.S (by omega))
  let U := Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n
  have hU : 2000 * U ≤ c.p.S.r (n + 1) := by
    refine le_trans (le_of_eq ?_) hnext
    dsimp only [U]
    ring
  have hA : c.aRad h ≤ 262 * U := by
    unfold RepairCtx.aRad
    dsimp only [U]
    rw [show 262 * (Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n) =
      262 * Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hNh (by positivity))
      (hierarchy_radius_mono c.p.S hh)
      hr.le (by positivity)
  have hb : c.bRad h ≤ 66 * U := by
    unfold RepairCtx.bRad
    dsimp only [U]
    rw [show 66 * (Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n) =
      66 * Real.sqrt d * ((c.p.S.capN (n + 8) : ℝ) * c.p.S.r n) by ring]
    exact mul_le_mul_of_nonneg_left ((hierarchy_radius_mono c.p.S hh).trans
      (le_mul_of_one_le_left (hierarchy_radius_pos c.p.S n).le hN)) (by positivity)
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  exact ⟨by linarith only [hA, hU, hT], by linarith only [hb, hU, hT]⟩

end RecLocScales

end IsotropicDrift.Construction

end
