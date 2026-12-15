/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes

/-!
# Combining a prefix statement with a `κ`-independent deterministic one

A statement under `ForConstructionsK` follows from one under the same prefix and a deterministic
statement `ForParameters R` that does not mention the kit constants `κ`.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem unitC_forConstructionsK_of_forParameters
    {Ψ₁ Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] →
      MeasureTheory.Measure Ω → (Ω → Realization d) → Prop}
    (h₁ : ForConstructionsK Ψ₁) {R : ConstructionParams d → Prop} (hR : ForParameters R)
    (h : ∀ (κ : KitConstants d) (p : ConstructionParams d), R p → ∀ kit : Kit d, KitSpec κ p kit →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (X : Ω → Realization d),
        Ψ₁ p kit P X → Ψ p kit P X) :
    ForConstructionsK Ψ := by
  intro κ
  have h1 := h₁ κ
  unfold ForParameters EventuallyDim at hR
  unfold EventuallyDim at h1 ⊢
  iterate 8
    filter_upwards [hR, h1] with _ hR h1
  intro K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
  have hR' := hR K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
  have h1' := h1 K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
  unfold EventuallyScales at hR' h1' ⊢
  iterate 2
    filter_upwards [hR', h1'] with _ hR' h1'
  intro S hS Lam hLam hLamη Ω _ P _ a bs hE hSt hEl hSc hSy kit hkit
  exact h κ _ (hR' S hS Lam hLam hLamη) kit hkit Ω P _
    (h1' S hS Lam hLam hLamη Ω P a bs hE hSt hEl hSc hSy kit hkit)

end IsotropicDrift.Construction

end
