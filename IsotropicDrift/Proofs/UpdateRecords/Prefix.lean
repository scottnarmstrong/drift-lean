/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.Probability.ContactScales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The thresholds of the records

The deterministic facts at large base scales which the records (R1)–(R7) use: the two scale
margins, the geometry of the holes of an admissible stage and the sizes `(e.rep.sizes)` of the
candidates.
-/

public section

open Set

namespace IsotropicDrift.Construction.UpdateRecords

open IsotropicDrift.Construction PDE

variable {d : ℕ}

/-- The geometry of the holes of an admissible stage `h`. -/
structure HoleFacts (p : ConstructionParams d) (h : ℕ) (st : State d) : Prop where
  hole : ∀ D ∈ holes p st.labels, IsOpen D.carrier ∧ D.rootCenter ∈ D.carrier ∧
    D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) ∧
    D.carrier ⊆ eBall D.rootCenter (1.85 * D.rootRadius) ∧
    D.rootRadius ≤ p.S.r h / 4 ∧
    D.rootRadius ≤ 3 * (p.S.r (h - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r h) ∧
    ∃ β ∈ st.labels, D.rootCenter = β.center
  disjoint : ∀ D ∈ holes p st.labels, ∀ D' ∈ holes p st.labels,
    (D.carrier ∩ D'.carrier).Nonempty → D = D'
  finite : ∀ B : Set (Vec d), Bornology.IsBounded B →
    {D ∈ holes p st.labels | D.rootCenter ∈ B}.Finite

/-- The facts at one set of parameters. -/
structure Facts (p : ConstructionParams d) : Prop where
  dim : 3 ≤ d
  base : 40 ≤ p.S.mBase
  cap : ∀ n, 2000 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) ≤
    p.S.r n ^ (p.K.tau p.α / (20 * d))
  const : ∀ n, 2400 * cRad d ≤ p.S.r n ^ (0.05 * p.K.tau p.α)
  holeFacts : ∀ h (st : State d), IsAdmissibleHierarchy p.S h st.labels → HoleFacts p h st
  candidates : ∀ (c : RepairCtx d), c.p = p →
    ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
      LabelCountFive p.S (c.st n).labels →
      ∀ α ∈ c.candidates (c.activeAfter n) n,
        α.radius ≤ p.S.r n ^ (1 - 1.76 * p.K.tau p.α)

private theorem holeFacts_of (p : ConstructionParams d)
    (h40 : ∀ n, 2400 * cRad d ≤ p.S.r n ^ (0.05 * p.K.tau p.α))
    (hroots : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H → ∀ D ∈ holeSet H,
      (∃ β ∈ H, D.rootCenter = β.center ∧ D.rootRadius = 3 * (cRad d * β.radius) ∧
        HasRootGeneration (obstacleBalls 2.50 (holeList H)) D β.generation) ∧
      D.rootRadius ≤ p.S.r n ∧ eBall D.rootCenter D.rootRadius ⊆ D.carrier ∧
        D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hgeo : ∀ (n : ℕ) (st : State d), IsAdmissibleHierarchy p.S n st.labels →
      UpdResGeom p n st)
    (h : ℕ) (st : State d) (hH : IsAdmissibleHierarchy p.S h st.labels) : HoleFacts p h st := by
  have hg := hgeo h st hH
  have hsmall (j : ℕ) : 12 ≤ p.S.r j ^ (2.25 * p.K.tau p.α) := by
    have ht := p.K.tau_pos p.S.one_lt_alpha
    have h12 : (12 : ℝ) ≤ 2400 * cRad d := by linarith only [two_le_cRad d]
    exact (h12.trans (h40 j)).trans (Real.rpow_le_rpow_of_exponent_le
      (hierarchy_radius_one_le p.S j) (by linarith only [ht]))
  refine ⟨fun D hD => ?_, fun D hD D' hD' hne => ?_, hg.finite⟩
  · obtain ⟨⟨β, hβ, hc, hr, _⟩, _, _, hout⟩ := hroots h st.labels hH D hD
    have hD' := hg.hole D hD
    have hβr : 0 < cRad d * β.radius :=
      mul_pos (by linarith only [two_le_cRad d]) (hH.1.1 β hβ).1
    refine ⟨hD'.1, hD'.2.1, hout, hout.trans fun y hy => ?_,
      contact_root_radius_le hH hsmall ⟨β, hβ, hr⟩, ?_, β, hβ, hc⟩
    · have hy' : vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius := hy
      change vecEuclideanNorm (y - D.rootCenter) < 1.85 * D.rootRadius
      exact hy'.trans_le (by linarith only [hr, hβr])
    · obtain ⟨_, h9, hgen⟩ := hH.1.1 β hβ
      rw [hr]
      exact mul_le_mul_of_nonneg_left
        ((hH.2.2.1 β hβ).2.trans (oldRadius_mono p.S (by omega) hgen)) (by norm_num)
  · by_contra h'
    obtain ⟨y, hy, hy'⟩ := hne
    exact Set.disjoint_left.mp (hg.disjoint D hD D' hD' h') hy hy'

private theorem forParameters_of_hierarchy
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

private theorem facts_of_dim (hd : 3 ≤ d) :
    ForParameters fun p : ConstructionParams d => Facts p := by
  have hmargins : ForParameters fun p : ConstructionParams d =>
      40 ≤ p.S.mBase ∧
      (∀ n, 2000 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) ≤
        p.S.r n ^ (p.K.tau p.α / (20 * d))) ∧
      ∀ n, 2400 * cRad d ≤ p.S.r n ^ (0.05 * p.K.tau p.α) := by
    apply forParameters_of_baseThreshold
    intro K E α hα _
    obtain ⟨M, hM⟩ := scale_margins K hd hα
    exact ⟨M, fun S hS _ _ _ _ => hM S hS⟩
  have hgeo : ForHierarchyScales d fun K α S =>
      (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
        (∃ β ∈ H, D.rootCenter = β.center ∧ D.rootRadius = 3 * (cRad d * β.radius) ∧
          HasRootGeneration (obstacleBalls 2.50 (holeList H)) D β.generation) ∧
        D.rootRadius ≤ S.r n ∧ eBall D.rootCenter D.rootRadius ⊆ D.carrier ∧
          D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius)) ∧
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (st : State d),
        IsAdmissibleHierarchy S n st.labels →
        UpdResGeom (⟨K, E, α, S, η, Λ⟩ : ConstructionParams d) n st :=
    ForHierarchyScales.and (hole_roots hd) (updRes_geometry hd)
  have hboth := forParameters_imp₂ hmargins (forParameters_of_hierarchy hgeo)
    (R := fun p => 40 ≤ p.S.mBase ∧
      (∀ n, 2000 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) ≤
        p.S.r n ^ (p.K.tau p.α / (20 * d))) ∧
      (∀ n, 2400 * cRad d ≤ p.S.r n ^ (0.05 * p.K.tau p.α)) ∧
      ∀ h (st : State d), IsAdmissibleHierarchy p.S h st.labels → HoleFacts p h st)
    (fun p hm hg => ⟨hm.1, hm.2.1, hm.2.2, holeFacts_of p hm.2.2 hg.1
      (fun n st hH => hg.2 p.E p.η p.Lam n st hH)⟩)
  refine forParameters_imp₂ hboth repair_sizes (fun p h hs => ?_)
  exact ⟨hd, h.1, h.2.1, h.2.2.1, h.2.2.2, fun c hc n hn hH hcount α hα =>
    ((hs c hc n hn hH hcount).2.1 α hα).2.1⟩

/-- All the facts hold under the common prefix of the run statements, so a statement which
follows from them at each set of parameters holds under that prefix. -/
theorem forConstructionsK_of_facts
    {Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (h : ∀ p, Facts p → ∀ (kit : Kit d) (Ω : Type) [MeasurableSpace Ω]
      (P : MeasureTheory.Measure Ω) (X : Ω → Realization d), Ψ p kit P X) :
    ForConstructionsK Ψ := by
  intro κ
  by_cases hd : 3 ≤ d
  · have hF := facts_of_dim hd
    unfold ForParameters EventuallyDim at hF
    unfold EventuallyDim
    iterate 8
      filter_upwards [hF] with _ hF
    intro K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
    specialize hF K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
    unfold EventuallyScales at hF ⊢
    iterate 2
      filter_upwards [hF] with _ hF
    intro S hS Lam hLam hLamη Ω _ P _ a bs _ _ _ _ _ kit _
    exact h _ (hF S hS Lam hLam hLamη) kit Ω P _
  · unfold EventuallyDim EventuallyScales
    iterate 8
      refine Filter.Eventually.of_forall fun _ => ?_
    intro K _ _ _ _ _ E _ _ _ α hα hαd
    exact (hd (repair_dim_ge_three hα hαd)).elim

end IsotropicDrift.Construction.UpdateRecords
