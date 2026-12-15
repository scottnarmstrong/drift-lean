/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.KitMonotone.Specs
public import IsotropicDrift.Proofs.KitMonotone.Conclusions
import IsotropicDrift.Proofs.Clearing.Lift
import IsotropicDrift.Proofs.Clearing.Poincare
import IsotropicDrift.Proofs.KitMisc.FlatteningCurrent

/-!
# One choice of constants for the proved statements of Section 8

`p.clearing`(i), `p.clearing`(ii) and `l.flattening`(ii) are proved with separately chosen
constants. Monotonicity merges them: one `κ` serves the lift operator at every parameter set, the
Poincaré inequality, and the current representative.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- One choice of constants serves `p.clearing`(i) and (ii) and `l.flattening`(ii)
(Section 8). -/
theorem exists_constants_clearing_flattening (hd : 3 ≤ d) :
    ∃ κ : KitConstants d,
      (∃ lift : Set (Label d) → PDE.Vec d → ℝ → ℕ → (PDE.Vec d → ℝ) → PDE.Vec d → PDE.Vec d,
        ∀ p, LiftSpec κ p lift) ∧
      PoincareSpec κ ∧
      ∃ qhat : Set (PDE.Vec d) → Set (Label d) → (Label d → PDE.Vec d → ℝ) →
          (PDE.Vec d → PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → PDE.Vec d,
        FlatSpec κ qhat := by
  refine KitConstants.exists_and
    (P := fun κ => ∃ lift : Set (Label d) → PDE.Vec d → ℝ → ℕ → (PDE.Vec d → ℝ) →
      PDE.Vec d → PDE.Vec d, ∀ p, LiftSpec κ p lift) ?_ ?_ (p_clearing_lift hd)
    (KitConstants.exists_and (P := PoincareSpec)
      (fun _ _ h hs => hs.mono_num h) ?_ (p_clearing_poincare hd) (l_flattening_current hd))
  · rintro _ _ h ⟨lift, hs⟩
    exact ⟨lift, fun p => (hs p).mono_num h⟩
  · rintro _ _ h ⟨hP, qhat, hs⟩
    exact ⟨hP.mono_num h, qhat, hs.mono_num h⟩
  · rintro _ _ h ⟨qhat, hs⟩
    exact ⟨qhat, hs.mono_num h⟩

end IsotropicDrift.Construction

end
