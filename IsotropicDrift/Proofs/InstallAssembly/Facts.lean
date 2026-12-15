/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Construction.LabelCount
import IsotropicDrift.Proofs.UnitB.GeomFacts
import IsotropicDrift.Proofs.InstallProfile.Local
import IsotropicDrift.Proofs.InstallProfile.ProfileFacts
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.Excess.RecordSurvival
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# The geometric facts about the admitted groups used in the proof of `p.install`(ii)–(iv)

Consequences of the construction (Section 13, (b)–(e)), packaged for one admitted group and
one stage: the sizes `e.rep.sizes`, the inclusions of (c) and the caps `e.rep.caps`.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The facts about one admitted group `γ` at stage `n`: sizes of the group, of its cores and of
its candidates, `e.rep.sizes` and (c) (Section 13). -/
structure InstAsmGroup (p : ConstructionParams d) (n : ℕ) (γ : GroupBall d) : Prop where
  radius_pos : 0 < γ.radius
  radius_lo : p.S.r n ^ (1 + 0.37 * p.K.tau p.α) ≤ γ.radius
  radius_hi : γ.radius ≤ p.S.r n ^ (-(0.12 * p.K.tau p.α)) * p.S.r (n + 1)
  radius_le : γ.radius ≤ p.S.r (n + 1)
  anc_fin : γ.ancestry.Finite
  anc_ne : γ.ancestry.Nonempty
  cores_fin : (groupCores γ).Finite
  core_fact : ∀ co ∈ groupCores γ, 0 ≤ co.radius ∧ co.radius ≤ p.S.r n ^ (1 - 1.97 * p.K.tau p.α) ∧
    vecEuclideanNorm (co.center - γ.center) ≤ γ.radius
  cand_fact : ∀ α ∈ γ.ancestry, 0 < α.radius ∧
    4 * (cRad d * α.radius) ≤ (1 / 100 : ℝ) * p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1) ∧
    vecEuclideanNorm (α.center - γ.center) ≤ γ.radius ∧
    eBall α.center (4 * (cRad d * α.radius)) ⊆ closedEBall γ.center γ.radius
  ncard_cores : (groupCores γ).ncard ≤ p.capW0 n
  ncard_anc : γ.ancestry.ncard ≤ p.capW0 n

/-- The candidates of a group and the cores of a group are those of the construction. -/
theorem instAsm_group_members (c : RepairCtx d) (m : ℕ) {γ : GroupBall d}
    (hγ : γ ∈ c.groups (c.activeAfter m) m) :
    (∀ α ∈ γ.ancestry, α ∈ c.candidates (c.activeAfter m) m) ∧
      ∀ co ∈ groupCores γ, co ∈ c.cores (c.activeAfter m) m := by
  have hcand : ∀ α ∈ γ.ancestry, α ∈ c.candidates (c.activeAfter m) m := by
    intro α hα
    obtain ⟨Γ, hΓ, hαΓ⟩ := ancestor_input_of_mergeOutput
      (show γ ∈ mergeOutput 4 (c.p.capW0 m) (c.groupInputs (c.activeAfter m) m) from hγ) hα
    obtain ⟨_, α', hα', _, _, rfl⟩ := hΓ
    have he : α = α' := mem_singleton_iff.mp hαΓ
    exact he ▸ hα'
  refine ⟨hcand, fun co hco => ?_⟩
  obtain ⟨α, hα, hcoα⟩ := mem_iUnion₂.mp hco
  obtain ⟨C, hC, hcoC⟩ := ancestor_input_of_mergeOutput
    (show α ∈ mergeOutput c.p.K.rSep (c.p.capW0 m) (c.candInputs (c.activeAfter m) m) from
      hcand α hα) hcoα
  obtain ⟨co', hco', rfl⟩ := hC
  have he : co = co' := mem_singleton_iff.mp hcoC
  exact he ▸ hco'

/-- **Group facts.** The constant `Ccount` bounds the cap `W₀` by `Ccount log r`
(`e.rep.caps`). -/
theorem instAsm_group_facts :
    ∃ Ccount : ℝ, 0 ≤ Ccount ∧ ForParameters fun (p : ConstructionParams d) =>
      (3 ≤ d ∧ ∀ n : ℕ, 1 ≤ p.S.r n ∧ 0 < p.K.tau p.α ∧ (4 : ℝ) ≤ p.S.r n ^ (0.12 * p.K.tau p.α) ∧
        p.S.r n ^ (p.K.tau p.α / 2) * p.S.r n ≤ p.S.r (n + 1) ∧
        p.S.r (n + 1) ≤ 3 * p.S.r n ^ (p.K.tau p.α / 2) * p.S.r n) ∧
      ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      ((p.capW0 n : ℝ) ≤ Ccount * Real.log (p.S.r n) ∧
        (2 * p.K.cShell) ^ p.capW0 n ≤ p.S.r n ^ (0.0005 * p.K.tau p.α)) ∧
      IsAdmissibleHierarchy p.S (n + 1) (c.nextLabels n) ∧
      (∀ γ ∈ c.admitted n, InstAsmGroup p n γ) ∧
      ∀ γ ∈ c.admitted n, ∀ γ' ∈ c.admitted n, γ ≠ γ' →
        4 * (γ.radius + γ'.radius) < vecEuclideanNorm (γ.center - γ'.center) := by
  obtain ⟨Ccount, hC0, hGeom⟩ := forParameters_repairGeomFacts (d := d)
  refine ⟨Ccount, hC0, ?_⟩
  have hscale : ForParameters fun (p : ConstructionParams d) =>
      3 ≤ d ∧ ∀ n : ℕ, 1 ≤ p.S.r n ∧ 0 < p.K.tau p.α ∧ (4 : ℝ) ≤ p.S.r n ^ (0.12 * p.K.tau p.α) ∧
        p.S.r n ^ (p.K.tau p.α / 2) * p.S.r n ≤ p.S.r (n + 1) ∧
        p.S.r (n + 1) ≤ 3 * p.S.r n ^ (p.K.tau p.α / 2) * p.S.r n := by
    apply forParameters_of_baseThreshold
    intro K E a ha had
    have hd := repair_dim_ge_three ha had
    have ht := K.tau_pos ha
    obtain ⟨M, hM⟩ := ScaleParameters.eventually_const_le_r_rpow K ha 4
      (show 0 < 0.12 * K.tau a by positivity)
    refine ⟨max 40 M, fun S hS _ _ _ _ => ⟨hd, fun n => ⟨?_, ht, hM S ((le_max_right _ _).trans hS) n,
      ?_, ?_⟩⟩⟩
    · unfold ScaleParameters.r
      exact one_le_pow₀ (by norm_num)
    · have h := (repair_entrance_ratio S ((le_max_left _ _).trans hS) n).1
      rw [repair_radius_next]
      exact mul_le_mul_of_nonneg_right h (hierarchy_radius_pos S n).le
    · have h := (repair_entrance_ratio S ((le_max_left _ _).trans hS) n).2
      rw [repair_radius_next]
      calc S.bigL n * S.r n ≤ 3 * S.r n ^ (K.tau a / 2) * S.r n :=
            mul_le_mul_of_nonneg_right h (hierarchy_radius_pos S n).le
        _ = _ := by ring
  refine forParameters_imp₂ (forParameters_imp₂ hscale hGeom (fun p h₁ h₂ => And.intro h₁ h₂))
    (forParameters_imp₂ installProfile_all_facts
      (forParameters_imp₂ installProfile_group_inclusions new_generation
        (fun p h₁ h₂ => And.intro h₁ h₂)) (fun p h₁ h₂ => And.intro h₁ h₂)) ?_
  intro p ⟨hsc, hF⟩ ⟨hall, hincl, hnew⟩
  refine ⟨hsc, fun c hc n hn hH h5 => ?_⟩
  have hcaps := hF.caps n hn
  have hnew' := hnew c hc n hn hH h5
  have hall' := hall c hc n hn hH h5
  have hsz := hF.sizes c hc n hn hH h5
  have his := hF.isolation c hc n hn hH h5
  have hincl' := hincl c hc n hn hH h5
  have hC1 : (1 : ℝ) ≤ cRad d := by
    unfold cRad
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [hp]
  refine ⟨hcaps, hnew'.1, fun γ hγ => ?_, fun γ hγ γ' hγ' hne => ?_⟩
  swap
  · exact his.2.2.1 γ hγ.2.1 γ' hγ'.2.1 hne
  have hg : γ ∈ c.groups (c.activeAfter n) n := hγ.2.1
  have hmem := instAsm_group_members c n hg
  have hgall := hall'.2.2 γ hγ
  obtain ⟨⟨hR, -, -⟩, hanc_fin, hcore_fin, hncc, hcand, hcore⟩ := hgall
  have hszg := hsz.2.2 γ hg
  have hisg := his.2.2.2.2.1 γ hg
  have hcandfact : ∀ α ∈ γ.ancestry, 0 < α.radius ∧
      4 * (cRad d * α.radius) ≤ (1 / 100 : ℝ) * p.S.r n ^ (-(2.25 * p.K.tau p.α)) *
        p.S.r (n + 1) ∧
      vecEuclideanNorm (α.center - γ.center) ≤ γ.radius ∧
      eBall α.center (4 * (cRad d * α.radius)) ⊆ closedEBall γ.center γ.radius := by
    intro α hα
    obtain ⟨hpos, hsmall, -, -⟩ := hcand α hα
    obtain ⟨hb1, hb2, -⟩ := hisg α hα
    refine ⟨hpos, ?_, ((hincl' γ hγ).2.1 α hα).2, hb1.trans hb2⟩
    linarith only [hsmall]
  refine
    { radius_pos := hR
      radius_lo := hszg.1.trans hszg.2.1
      radius_hi := hszg.2.2
      radius_le := hnew'.2.2 γ hγ
      anc_fin := hanc_fin
      anc_ne := (hincl' γ hγ).1
      cores_fin := hcore_fin
      core_fact := ?_
      cand_fact := hcandfact
      ncard_cores := hncc
      ncard_anc := ?_ }
  · intro co hco
    obtain ⟨α, hα, hρ, hsub, -⟩ := hcore co hco
    refine ⟨hρ, hsz.1 co (hmem.2 co hco), ?_⟩
    have hcc : co.center ∈ closedEBall co.center co.radius := by
      change vecEuclideanNorm (co.center - co.center) ≤ co.radius
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hρ
    have h1 := hsub hcc
    obtain ⟨hpos, -, -, hball⟩ := hcandfact α hα
    have h2 : co.center ∈ eBall α.center (4 * (cRad d * α.radius)) := by
      have h1' : vecEuclideanNorm (co.center - α.center) ≤ α.radius := h1
      change vecEuclideanNorm (co.center - α.center) < 4 * (cRad d * α.radius)
      have : α.radius ≤ cRad d * α.radius := le_mul_of_one_le_left hpos.le hC1
      linarith only [h1', this, hpos]
    exact hball h2
  · have h := (his.2.2.2.2.2 γ hg).2
    have h' : (γ.ancestry.ncard : ℕ∞) ≤ (p.capW0 n : ℕ∞) := by
      rw [hanc_fin.cast_ncard_eq]
      exact h
    exact_mod_cast h'

end IsotropicDrift.Construction

end
