/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RepairConseq.Scales

/-!
# Passing between the quantifier prefixes

Deterministic facts proved for sufficiently large dimensional constants and scales
(`ForParameters`, `ForHierarchyScales`) give statements under the prefix `ForConstructionsK`.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A scale statement is a statement at all parameters. -/
theorem forParameters_of_hierarchyScales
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

/-- The efficiency constant is eventually below any positive bound. -/
theorem forParameters_cEff_le {c : ℝ} (hc : 0 < c) :
    ForParameters fun p : ConstructionParams d => p.K.cEff ≤ c := by
  unfold ForParameters EventuallyDim EventuallyScales
  filter_upwards with γA
  filter_upwards [(eventually_le_nhds hc).filter_mono nhdsWithin_le_nhds] with cEff hc
  filter_upwards with rSep
  filter_upwards with cShell
  filter_upwards with cB
  filter_upwards with cCap
  filter_upwards with cDep
  filter_upwards with c0
  intro K _ h₂ _ _ _ E _ _ _ α _ _
  filter_upwards with m
  filter_upwards with η
  intro S _ Lam _ _
  exact h₂ ▸ hc

/-- A statement about all constructions that follows from eventual deterministic facts holds
under the prefix `ForConstructionsK`. -/
theorem unitB_forConstructionsK_of_forParameters {R : ConstructionParams d → Prop}
    {Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (hR : ForParameters R)
    (h : ∀ p, R p → ∀ (kit : Kit d) (Ω : Type) [MeasurableSpace Ω]
      (P : MeasureTheory.Measure Ω) (X : Ω → Realization d), Ψ p kit P X) :
    ForConstructionsK Ψ := by
  intro κ
  unfold ForParameters EventuallyDim at hR
  unfold EventuallyDim
  iterate 8
    filter_upwards [hR] with _ hR
  intro K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
  specialize hR K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
  unfold EventuallyScales at hR ⊢
  iterate 2
    filter_upwards [hR] with _ hR
  intro S hS Lam hLam hLamη Ω _ P _ a bs _ _ _ _ _ kit _
  exact h _ (hR S hS Lam hLam hLamη) kit Ω P _

/-- The contrast is at most `1 + c₀` (the contrast `Λ ≤ 1 + η` with `η ≤ c₀` small enough). -/
theorem forParameters_lam_le_c0 :
    ForParameters fun p : ConstructionParams d => 1 ≤ p.Lam ∧ p.Lam ≤ 1 + p.K.c0 := by
  unfold ForParameters EventuallyDim EventuallyScales
  iterate 8
    filter_upwards with _
  intro K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
  filter_upwards with m
  filter_upwards [(eventually_le_nhds K.c0_pos).filter_mono nhdsWithin_le_nhds] with η hη
  intro S _ Lam h1 h2
  exact ⟨h1, h2.trans (by linarith only [hη])⟩

/-- As `unitB_forConstructionsK_of_forParameters`, with the estimate constant chosen after the kit
constants (`ForConstructionsKC`). -/
theorem forConstructionsKC_of_forParameters
    {Ψ : ℝ → ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (h : ∀ κ : KitConstants d, ∃ C : ℝ, ForParameters fun p : ConstructionParams d =>
      ∀ kit : Kit d, KitSpec κ p kit → ∀ (Ω : Type) [MeasurableSpace Ω]
        (P : MeasureTheory.Measure Ω) (X : Ω → Realization d), Ψ C p kit P X) :
    ForConstructionsKC Ψ := by
  intro κ
  obtain ⟨C, hR⟩ := h κ
  refine ⟨C, ?_⟩
  unfold ForParameters EventuallyDim at hR
  unfold EventuallyDim
  iterate 8
    filter_upwards [hR] with _ hR
  intro K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
  specialize hR K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
  unfold EventuallyScales at hR ⊢
  iterate 2
    filter_upwards [hR] with _ hR
  intro S hS Lam hLam hLamη Ω _ P _ a bs _ _ _ _ _ kit hkit
  exact hR S hS Lam hLam hLamη kit hkit Ω P _

end IsotropicDrift.Construction

end
