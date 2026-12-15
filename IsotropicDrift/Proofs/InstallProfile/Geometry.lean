/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Enlargement.ConstructionTheorems
import IsotropicDrift.Proofs.Enlargement.Inclusions
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.Repair.AbsorptionInputs
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.RepairConseq.Isolation
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.RepairConseq.OldRadii
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents

/-!
# Geometry of an admitted group for the local current bounds

The consequences (b)–(f) of the repair construction used in Section 13:
the sizes of the candidates and cores of an admitted group, the old radii near them, and the
removed sets `𝒲_4 ⊆ 𝒲_5` inside the old obstacle.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ### Removed sets -/

private theorem installProfile_wBalls_step (m : ℕ) (H : Set (Label d)) (i : Fin 7)
    (hi : i.val < 5) :
    wBalls m H i.succ = rebuildPhase m m (dilateTop m (wBalls m H i.castSucc))
      (wBalls m H i.castSucc) := by
  fin_cases i <;> first | rfl | exact (False.elim (by revert hi; decide))

private theorem installProfile_wBalls_congr {n : ℕ} {H H' : Set (Label d)}
    (h : removedBalls H n = removedBalls H' n) :
    ∀ (i : ℕ) (hi : i < 6), wBalls n H ⟨i, by omega⟩ = wBalls n H' ⟨i, by omega⟩ := by
  intro i
  induction i with
  | zero => exact fun _ => h
  | succ i ih =>
    intro hi
    have h₁ := installProfile_wBalls_step n H ⟨i, by omega⟩ (show i < 5 by omega)
    have h₂ := installProfile_wBalls_step n H' ⟨i, by omega⟩ (show i < 5 by omega)
    have e : wBalls n H (Fin.castSucc ⟨i, by omega⟩) =
        wBalls n H' (Fin.castSucc ⟨i, by omega⟩) := ih (by omega)
    rw [e] at h₁
    exact h₁.trans h₂.symm

/-- The sets `𝒲_0, …, 𝒲_5` built on `ℋ_{n+1}` depend only on the labels of generation at most
`n` (Section 13, Section 7). -/
theorem installProfile_dilatedSet_next (c : RepairCtx d) {n : ℕ}
    (h : IsHierarchy n (c.st n).labels) (i : Fin 8) (hi : i.val < 6) :
    dilatedSet c.p n (c.nextLabels n) i = dilatedSet c.p n (c.st n).labels i := by
  have hr : removedBalls (c.nextLabels n) n = removedBalls (c.st n).labels n := by
    rw [removedBalls_upTo (c.nextLabels n) n, c.upTo_nextLabels n h]
  have hw : wBalls n (c.nextLabels n) i = wBalls n (c.st n).labels i :=
    installProfile_wBalls_congr hr i.val hi
  rw [dilatedSet_eq_wSet, dilatedSet_eq_wSet, wSet, wSet, hw]

private theorem installProfile_forParameters_of_hierarchy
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

/-- The increasing pair `𝒲_4 ⊆ 𝒲_5` on `ℋ_t` at stage `n`, and `𝒲_4` inside the old obstacle
`𝒦_n` and inside the balls `B_{2.10 r̃_β}(x_β)`, `β ∈ ℋ_n` (Section 13; p.enlargement(c)). -/
theorem installProfile_obstacle_facts :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      IsIncreasingPairBalls p n (dilatedBalls p n (c.nextLabels n) 4)
          (dilatedBalls p n (c.nextLabels n) 5) ∧
        dilatedSet p n (c.nextLabels n) 4 = dilatedSet p n (c.st n).labels 4 ∧
        dilatedSet p n (c.nextLabels n) 4 ⊆ dilatedSet p n (c.nextLabels n) 5 ∧
        dilatedSet p n (c.nextLabels n) 4 ⊆ oldObstacle p (c.st n).labels ∧
        dilatedSet p n (c.nextLabels n) 4 ⊆
          ⋃ β ∈ (c.st n).labels, eBall β.center (2.10 * β.radius) := by
  have hdim : ForParameters fun p : ConstructionParams d => 3 ≤ d := by
    apply forParameters_of_baseThreshold
    intro K E α hα hαd
    exact ⟨0, fun _ _ _ _ _ _ => repair_dim_ge_three hα hαd⟩
  by_cases hd : 3 ≤ d
  swap
  · refine forParameters_imp₂ hdim hdim fun p h _ => ?_
    exact absurd h hd
  have hgeo : ForHierarchyScales d fun K α S =>
      (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S (n + 1) H →
        (wSet n H 4 ⊆ ballUnion 1.51 (upTo H n)) ∧ wSet n H 4 ⊆ wSet n H 5) ∧
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
        ballUnion 2.50 H ⊆ oldObstacleSet H := by
    have h₁ := enlargement_inclusions (d := d) hd
    have h₂ := enlargement_chain (d := d) hd
    have h₃ := obstacle_nesting (d := d) hd
    unfold ForEnlargement at h₁ h₂
    refine (ForHierarchyScales.and (ForHierarchyScales.and h₁ h₂) h₃).mono ?_
    rintro K α S ⟨⟨a, b⟩, e⟩
    refine ⟨fun n H hH => ⟨(a n H hH).1, ?_⟩, fun n H hH => (e n H hH).1⟩
    exact (b n H hH).2.1 4
  have hboth := forParameters_imp₂ (installProfile_forParameters_of_hierarchy hgeo) new_generation
    (R := fun p : ConstructionParams d => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      IsIncreasingPairBalls p n (dilatedBalls p n (c.nextLabels n) 4)
          (dilatedBalls p n (c.nextLabels n) 5) ∧
        dilatedSet p n (c.nextLabels n) 4 = dilatedSet p n (c.st n).labels 4 ∧
        dilatedSet p n (c.nextLabels n) 4 ⊆ dilatedSet p n (c.nextLabels n) 5 ∧
        dilatedSet p n (c.nextLabels n) 4 ⊆ oldObstacle p (c.st n).labels ∧
        dilatedSet p n (c.nextLabels n) 4 ⊆
          ⋃ β ∈ (c.st n).labels, eBall β.center (2.10 * β.radius))
    (fun p hg hn c hc n hn8 hH h5 => by
      have hnext := (hn c hc n hn8 hH h5).1
      subst hc
      obtain ⟨hw, hnest⟩ := hg
      have hup : upTo (c.nextLabels n) n = (c.st n).labels := c.upTo_nextLabels n hH.1
      have h4 := (hw n _ hnext).1
      rw [hup] at h4
      have h45 := (hw n _ hnext).2
      rw [← dilatedSet_eq_wSet c.p, ← dilatedSet_eq_wSet c.p] at h45
      rw [← dilatedSet_eq_wSet c.p] at h4
      have hmono (θ θ' : ℝ) (h : θ ≤ θ') :
          ballUnion θ (c.st n).labels ⊆ ballUnion θ' (c.st n).labels := by
        refine iUnion₂_mono fun β hβ x hx => ?_
        exact lt_of_lt_of_le (show vecEuclideanNorm (x - β.center) < θ * β.radius from hx)
          (mul_le_mul_of_nonneg_right h (hH.1.1 β hβ).1.le)
      refine ⟨?_, installProfile_dilatedSet_next c hH.1 4 (by decide), h45, ?_, ?_⟩
      · exact ⟨hn8, _, hnext, 5, by decide, 4, by decide, rfl, rfl⟩
      · exact h4.trans ((hmono 1.51 2.50 (by norm_num)).trans (hnest n _ hH))
      · exact h4.trans (hmono 1.51 2.10 (by norm_num)))
  exact hboth

/-! ### The candidates and cores of an admitted group -/

/-- Consequences (b)–(d) of the construction for an admitted group (Section 13): the candidates
and their radii, the supports of their cutoffs, the cores inside their candidates, the number of
cores, and the old radii. -/
theorem installProfile_group_facts :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      ∀ γ ∈ c.admitted n,
        0 < γ.radius ∧ γ.ancestry.Finite ∧ (groupCores γ).Finite ∧
        (groupCores γ).ncard ≤ p.capW0 n ∧
        (∀ α ∈ γ.ancestry, 0 < α.radius ∧
          cRad d * α.radius ≤
            p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1) / 400 ∧
          tsupport (c.phi n α) ⊆ closedEBall α.center (3.96 * (cRad d * α.radius)) ∧
          ∀ β ∈ (c.st n).labels,
            cRad d * β.radius ≤ p.S.r n ^ (-(0.25 * p.K.tau p.α)) * α.radius) ∧
        ∀ co ∈ groupCores γ, ∃ α ∈ γ.ancestry, 0 ≤ co.radius ∧
          closedEBall co.center co.radius ⊆ closedEBall α.center α.radius ∧
          eBall co.center (p.S.r n ^ (0.20 * p.K.tau p.α) * co.radius) ⊆
            closedEBall α.center α.radius := by
  refine forParameters_imp₂ (forParameters_imp₂ admission_mergeInputs repair_sizes
      (fun p h₁ h₂ => show _ from And.intro h₁ h₂))
    (forParameters_imp₂ repair_isolation old_radii
      (fun p h₁ h₂ => show _ from And.intro h₁ h₂)) ?_
  intro p ⟨hinputs, hsizes⟩ ⟨hiso, hold⟩ c hc n hn hH hc5 γ hγ
  obtain ⟨hinCore, _, _, hin⟩ := hinputs c hc n hn hH hc5
  obtain ⟨_, hsizeCand, hsizeGroup⟩ := hsizes c hc n hn hH hc5
  obtain ⟨_, _, _, hsub, _, hcount⟩ := hiso c hc n hn hH hc5
  obtain ⟨holdr, hsupp⟩ := hold c hc n hn hH hc5
  subst hc
  have hγg : γ ∈ c.groups (c.activeAfter n) n := hγ.2.1
  have hr (m : ℕ) : 0 < c.p.S.r m := hierarchy_radius_pos c.p.S m
  have hR : 0 < γ.radius :=
    (Real.rpow_pos_of_pos (hr n) _).trans_le
      ((hsizeGroup γ hγg).1.trans (hsizeGroup γ hγg).2.1)
  have hfin : γ.ancestry.Finite := finite_of_encard_le_coe (hcount γ hγg).2
  have hcfin : (groupCores γ).Finite := finite_of_encard_le_coe (hcount γ hγg).1
  have hncard : (groupCores γ).ncard ≤ c.p.capW0 n := by
    have h := (hcount γ hγg).1
    rw [← hcfin.cast_ncard_eq] at h
    exact_mod_cast h
  have hcand (α : CandBall d) (hα : α ∈ γ.ancestry) :
      α ∈ c.candidates (c.activeAfter n) n := (c.group_ancestor hin hγg hα).1
  have hαpos (α : CandBall d) (hα : α ∈ γ.ancestry) : 0 < α.radius :=
    (mul_pos (Real.rpow_pos_of_pos (hr n) _) (hr _)).trans_le (hsizeCand α (hcand α hα)).1
  refine ⟨hR, hfin, hcfin, hncard,
    fun α hα => ⟨hαpos α hα, ?_, (hsupp α (hcand α hα)).2, fun β hβ => ?_⟩,
    fun co hco => ?_⟩
  · have h := (hsizeCand α (hcand α hα)).2.2
    linarith only [h]
  · have h := holdr β hβ α (hcand α hα)
    exact h.1.trans h.2
  · obtain ⟨α, hα, hcoα⟩ := mem_iUnion₂.mp hco
    obtain ⟨hco', -⟩ : co ∈ c.cores (c.activeAfter n) n ∧ True := by
      have hD : 1 ≤ c.p.K.rSep :=
        (by norm_num : (1 : ℝ) ≤ 6).trans (repair_sep_ge_six c.p.K)
      obtain ⟨_, _, hCand, _⟩ := hinputs c rfl n hn hH hc5
      exact ⟨(c.candidate_ancestor hCand (hcand α hα) hcoα).1, trivial⟩
    have hu : 0 ≤ max (2.3 * c.aRad (n + 1 - 5))
        (6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n) :=
      (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (hr _).le _))
        (hr _).le).trans (le_max_right _ _)
    have hρ : 0 ≤ co.radius :=
      ((coresAfter_input_and_absorption c n hu hinCore hH (le_max_right _ _) _).1.1
        co hco').1
    have h := hsub α (hcand α hα) co hcoα
    exact ⟨α, hα, hρ, h.1, h.2⟩

/-- The scale inequalities used in the local current bounds (Section 13): `r^{.2τ}` and `r^{.05τ}`
are large and `H_0^{W_0} ≤ r^{.0005τ}`. -/
theorem installProfile_scale_facts :
    ForParameters fun (p : ConstructionParams d) => 3 ≤ d ∧ ∀ n : ℕ, 8 ≤ n →
      (4 : ℝ) ≤ p.S.r n ^ (0.20 * p.K.tau p.α) ∧
      (20000 : ℝ) ≤ p.S.r n ^ (0.05 * p.K.tau p.α) ∧
      (2 * p.K.cShell) ^ p.capW0 n ≤ p.S.r n ^ (0.0005 * p.K.tau p.α) := by
  have hscales : ForParameters fun (p : ConstructionParams d) => 3 ≤ d ∧ ∀ n : ℕ,
      (4 : ℝ) ≤ p.S.r n ^ (0.20 * p.K.tau p.α) ∧
      (20000 : ℝ) ≤ p.S.r n ^ (0.05 * p.K.tau p.α) := by
    apply forParameters_of_baseThreshold
    intro K E α hα hαd
    have ht := K.tau_pos hα
    obtain ⟨A, hA⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 4
      (show 0 < 0.20 * K.tau α by positivity)
    obtain ⟨B, hB⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 20000
      (show 0 < 0.05 * K.tau α by positivity)
    refine ⟨max A B, fun S hS _ _ _ _ => ⟨repair_dim_ge_three hα hαd, fun n => ?_⟩⟩
    exact ⟨hA S ((le_max_left _ _).trans hS) n, hB S ((le_max_right _ _).trans hS) n⟩
  obtain ⟨_, hcaps⟩ := merge_caps (d := d)
  refine forParameters_imp₂ hscales hcaps fun p h₁ h₂ => ⟨h₁.1, fun n hn => ?_⟩
  exact ⟨(h₁.2 n).1, (h₁.2 n).2, (h₂ n hn).2.1⟩

end IsotropicDrift.Construction

end
