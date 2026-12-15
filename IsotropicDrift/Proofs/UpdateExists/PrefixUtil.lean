/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Excess.PrefixAlgebra

/-!
# Combining statements in the prefix `ForParamsK`
-/

public section

open Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Two statements in the `ForParamsK` prefix which do not depend on the constant `C(d)` hold
together. -/
theorem linb_forParamsK_and_indep {Ψ₁ Ψ₂ : ConstructionParams d → Kit d → Prop}
    (h₁ : ForParamsK fun _ _ p kit => Ψ₁ p kit) (h₂ : ForParamsK fun _ _ p kit => Ψ₂ p kit) :
    ForParamsK fun _ _ p kit => Ψ₁ p kit ∧ Ψ₂ p kit := by
  intro κ
  obtain ⟨C₁, hC₁, e1⟩ := h₁ κ
  obtain ⟨_, _, e2⟩ := h₂ κ
  refine ⟨C₁, hC₁, ?_⟩
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) (eventuallyDim_and e1 e2)
  refine eventuallyScales_mono (fun S η hh Lam hL1 hL2 kit hk => ?_)
    (eventuallyScales_and (h.1 α hα hαd) (h.2 α hα hαd))
  exact ⟨hh.1 Lam hL1 hL2 kit hk, hh.2 Lam hL1 hL2 kit hk⟩

end IsotropicDrift.Construction

end
