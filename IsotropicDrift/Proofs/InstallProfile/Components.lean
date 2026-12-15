/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Enlargement.Attachment
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.RepairConseq.Isolation
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.RepairConseq.Sizes

/-!
# The components of `𝒰_t` near a repair ball

The description of the components used in Section 13: a component of
`𝒰_t = 𝒲_7` meeting `B̄_{1.50 R_rep}(x_γ)` lies in the ball `B_{1.51 r̃}(x)` of one label,
which is an old label or a candidate of `γ`. Also the summation over components of the bounds
of `p.sweep`(ii).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem installProfile_attached_prefix :
    ForParameters fun (p : ConstructionParams d) => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy p.S (n + 1) H →
      ∀ x ∈ wSet n H 7, ∃ β ∈ H,
        connectedComponentIn (wSet n H 7) x ⊆ eBall β.center (1.51 * β.radius) ∧
        β.center ∈ connectedComponentIn (wSet n H 7) x := by
  have hdim : ForParameters fun p : ConstructionParams d => 3 ≤ d := by
    apply forParameters_of_baseThreshold
    intro K E α hα hαd
    exact ⟨0, fun _ _ _ _ _ _ => repair_dim_ge_three hα hαd⟩
  by_cases hd : 3 ≤ d
  swap
  · refine forParameters_imp₂ hdim hdim fun p h _ => ?_
    exact absurd h hd
  have hgeo : ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S (n + 1) H →
      ∀ x ∈ wSet n H 7, ∃ β ∈ H,
        connectedComponentIn (wSet n H 7) x ⊆ eBall β.center (1.51 * β.radius) ∧
        β.center ∈ connectedComponentIn (wSet n H 7) x := by
    apply forHierarchyScales_of_threshold (100000002 * (2 * cRad d * cAttach d))
    intro K hSep α hα _
    obtain ⟨M, hM⟩ := enlargement_attachment_threshold hd hSep hα
    refine ⟨M, fun S hS n H hH x hx => ?_⟩
    obtain ⟨_, hb, hg⟩ := hM S hS n H hH
    let D := connectedComponentIn (wSet n H 7) x
    have hD : D ∈ components (ballsUnion (wBalls n H 7)) := ⟨x, hx, rfl⟩
    have hII := (hb 7).1.2.2
    obtain ⟨⟨R, hr, _⟩, hsub⟩ := hII.1 D hD
    have hbounds := ((hb 7).2 R hr.1).1
    obtain ⟨hcenter, hrad⟩ := ((hb 7).2 R hr.1).2 hr.2.1
    have hpos : 0 < R.label.radius := (hH.1.1 _ hbounds.label_mem).1
    have hRpos : 0 < R.radius :=
      (mul_pos (by norm_num : (0 : ℝ) < 1.10) hpos).trans_le hbounds.radius_lower
    have hSq : Real.sqrt (gHole S) ≤ 1 / 10000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, hg.trans_eq (by norm_num)⟩
    have hprod : (1 + 10 * Real.sqrt (gHole S)) * R.radius ≤ 1.51 * R.label.radius := by
      have hfac : 1 + 10 * Real.sqrt (gHole S) ≤ 1.001 := by linarith only [hSq]
      calc
        _ ≤ 1.001 * R.radius := mul_le_mul_of_nonneg_right hfac hRpos.le
        _ ≤ 1.001 * (1.501 * R.label.radius) := mul_le_mul_of_nonneg_left hrad (by norm_num)
        _ ≤ _ := by linarith only [hpos]
    refine ⟨R.label, hbounds.label_mem, fun y hy => ?_, ?_⟩
    · have h : y ∈ eBall R.center ((1 + 10 * Real.sqrt (gHole S)) * R.radius) :=
        hsub R hr hy
      change vecEuclideanNorm (y - R.label.center) < _
      rw [← hcenter]
      exact (show vecEuclideanNorm (y - R.center) < _ from h).trans_le hprod
    · refine hr.2.2 ?_
      change vecEuclideanNorm (R.label.center - R.center) < R.radius
      rw [hcenter, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hRpos
  have h : ForParameters fun p : ConstructionParams d => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy p.S (n + 1) H →
      ∀ x ∈ wSet n H 7, ∃ β ∈ H,
        connectedComponentIn (wSet n H 7) x ⊆ eBall β.center (1.51 * β.radius) ∧
        β.center ∈ connectedComponentIn (wSet n H 7) x := by
    unfold ForHierarchyScales at hgeo
    unfold ForParameters EventuallyDim EventuallyScales at *
    iterate 8
      filter_upwards [hgeo] with _ hgeo
    intro K hA hEff hSep hShell h0 E hB hCap hDep α hα hd'
    specialize hgeo K hA hEff hSep hShell h0 E hB hCap hDep α hα hd'
    iterate 2
      filter_upwards [hgeo] with _ hgeo
    intro S hS Lam _ _
    exact hgeo S hS
  exact h

/-- **The components of `𝒰_t` near a repair ball** (Section 13): a component of
`𝒱_t = 𝒰_t` through a point of `B̄_{1.50 R}(x_γ)`, contained in `B_{1.51 R}(x_γ)`, lies in
`B_{1.51 r̃_β}(x_β)` for a label `β` which is old or is a candidate of `γ`. -/
theorem installProfile_component_dichotomy :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      ∀ γ ∈ c.admitted n, ∀ x ∈ ballsSet (dilatedBalls p n (c.nextLabels n) 7),
        connectedComponentIn (ballsSet (dilatedBalls p n (c.nextLabels n) 7)) x ⊆
          eBall γ.center (1.51 * γ.radius) →
        ∃ β : Label d,
          connectedComponentIn (ballsSet (dilatedBalls p n (c.nextLabels n) 7)) x ⊆
            eBall β.center (1.51 * β.radius) ∧
          (β ∈ (c.st n).labels ∨
            ∃ α ∈ γ.ancestry, α.center = β.center ∧ α.radius = β.radius) := by
  refine forParameters_imp₂ (forParameters_imp₂ installProfile_attached_prefix new_generation
      (fun p h₁ h₂ => show _ from And.intro h₁ h₂))
    (forParameters_imp₂ (forParameters_imp₂ admission_mergeInputs repair_sizes
        (fun p h₁ h₂ => show _ from And.intro h₁ h₂))
      repair_isolation (fun p h₁ h₂ => show _ from And.intro h₁ h₂)) ?_
  intro p ⟨hatt, hnew⟩ ⟨⟨hinputs, hsizes⟩, hiso⟩ c hc n hn hH h5 γ hγ x hx hsub
  have hnext := (hnew c hc n hn hH h5).1
  obtain ⟨_, _, _, hin⟩ := hinputs c hc n hn hH h5
  obtain ⟨_, _, hsizeGroup⟩ := hsizes c hc n hn hH h5
  obtain ⟨_, _, hgiso, _, hincl, _⟩ := hiso c hc n hn hH h5
  subst hc
  have hset : ballsSet (dilatedBalls c.p n (c.nextLabels n) 7) =
      wSet n (c.nextLabels n) 7 := dilatedSet_eq_wSet c.p n _ 7
  rw [hset] at hx hsub ⊢
  obtain ⟨β, hβ, hβsub, hβc⟩ := hatt n _ hnext x hx
  refine ⟨β, hβsub, ?_⟩
  rcases hβ with hβ | ⟨γ', hγ', α, hα, rfl⟩
  · exact Or.inl hβ
  refine Or.inr ⟨α, ?_, rfl, rfl⟩
  have hγg : γ ∈ c.groups (c.activeAfter n) n := hγ.2.1
  have hγ'g : γ' ∈ c.groups (c.activeAfter n) n := hγ'.2.1
  have hr (m : ℕ) : 0 < c.p.S.r m := by
    unfold ScaleParameters.r
    positivity
  have hRpos (g : GroupBall d) (hg : g ∈ c.groups (c.activeAfter n) n) : 0 < g.radius :=
    (Real.rpow_pos_of_pos (hr n) _).trans_le
      ((hsizeGroup g hg).1.trans (hsizeGroup g hg).2.1)
  by_cases he : γ = γ'
  · rw [he]
    exact hα
  exfalso
  have h1 := hgiso γ hγg γ' hγ'g he
  have h2 : vecEuclideanNorm (α.center - γ.center) < 1.51 * γ.radius := hsub hβc
  have h3 : vecEuclideanNorm (α.center - γ'.center) ≤ γ'.radius := by
    have hmem : α.center ∈ closedEBall α.center
        (2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1)) := by
      change vecEuclideanNorm (α.center - α.center) ≤ _
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      have hL : 0 ≤ c.p.S.bigL n := by
        unfold ScaleParameters.bigL
        exact div_nonneg (hr _).le (hr _).le
      exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hL _)) (hr _).le
    exact (hincl γ' hγ'g α hα).2.1 hmem
  have h4 := vecEuclideanNorm_add_le (γ.center - α.center) (α.center - γ'.center)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm γ.center α.center] at h4
  linarith only [h1, h2, h3, h4, hRpos γ hγg, hRpos γ' hγ'g]

/-! ### Sums over components -/

/-- The components of an open set form a countable, pairwise disjoint family of open sets. -/
theorem installProfile_components_facts {W : Set (Vec d)} (hW : IsOpen W)
    {𝒞 : Set (Set (Vec d))} (h𝒞 : 𝒞 ⊆ components W) :
    𝒞.Countable ∧ 𝒞.PairwiseDisjoint id ∧ (∀ C ∈ 𝒞, IsOpen C) ∧ ∀ C ∈ 𝒞, C.Nonempty := by
  have hdis : 𝒞.PairwiseDisjoint id := by
    intro C hC D hD hne
    obtain ⟨x, _, rfl⟩ := h𝒞 hC
    obtain ⟨y, _, rfl⟩ := h𝒞 hD
    refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
  have hopen : ∀ C ∈ 𝒞, IsOpen C := by
    intro C hC
    obtain ⟨x, _, rfl⟩ := h𝒞 hC
    exact hW.connectedComponentIn
  have hne : ∀ C ∈ 𝒞, C.Nonempty := by
    intro C hC
    obtain ⟨x, hx, rfl⟩ := h𝒞 hC
    exact ⟨x, mem_connectedComponentIn hx⟩
  exact ⟨hdis.countable_of_isOpen hopen hne, hdis, hopen, hne⟩

/-- The union bound over components of `p.sweep`(ii) (Section 13):
if the bound `∫_C G̃ ≤ M ∫_{C∖U} G` holds on every component then it holds on every union of
components. -/
theorem installProfile_component_sum {W U : Set (Vec d)} (hW : IsOpen W) (hU : IsOpen U)
    {𝒞 : Set (Set (Vec d))} (h𝒞 : 𝒞 ⊆ components W) {G G' : Vec d → ℝ≥0∞} {M : ℝ≥0∞}
    (h : ∀ C ∈ components W, ∫⁻ y in C, G' y ≤ M * ∫⁻ y in C \ U, G y) :
    ∫⁻ y in ⋃₀ 𝒞, G' y ≤ M * ∫⁻ y in ⋃₀ 𝒞 \ U, G y := by
  obtain ⟨hcount, hdis, hopen, _⟩ := installProfile_components_facts hW h𝒞
  have : Countable 𝒞 := hcount.to_subtype
  have hd : Pairwise fun C D : 𝒞 => Disjoint (C : Set (Vec d)) D := fun C D hne =>
    hdis C.2 D.2 fun he => hne (Subtype.ext he)
  have hm (C : 𝒞) : MeasurableSet (C : Set (Vec d)) := (hopen C C.2).measurableSet
  have e : ⋃₀ 𝒞 \ U = ⋃ C : 𝒞, (C : Set (Vec d)) \ U := by
    rw [sUnion_eq_iUnion, iUnion_sdiff]
  rw [e, sUnion_eq_iUnion, lintegral_iUnion hm hd,
    lintegral_iUnion (fun C => (hm C).diff hU.measurableSet)
      (fun C D hne => (hd hne).mono sdiff_subset sdiff_subset),
    ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun C => h C (h𝒞 C.2)

end IsotropicDrift.Construction

end
