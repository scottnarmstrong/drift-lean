/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.KitMonotone.Order

/-!
# Merging kit constants: both sides, and monotonicity (Section 8)

`KitConstants.merge κ₁ κ₂` (bumps of `κ₁`) is numerically above both arguments
(`numLE_merge_left`, `KitConstants.numLE_merge_right`), below any common numerical upper bound
(`numLE_merge_of`), and monotone in both arguments for the numerical order (`numLE_merge_mono`).
These let a constant `κ₀` chosen by one module be merged into the library kit chosen by another.
-/

@[expose] public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace KitConstants

/-- The first argument is numerically below the merged constants. -/
theorem numLE_merge_left (κ₁ κ₂ : KitConstants d) : NumLE κ₁ (merge κ₁ κ₂) :=
  numLE_of_le (le_merge_left κ₁ κ₂)

/-- The merged constants are numerically below every common numerical upper bound. -/
theorem numLE_merge_of {κ₁ κ₂ κ : KitConstants d} (h₁ : NumLE κ₁ κ) (h₂ : NumLE κ₂ κ) :
    NumLE (merge κ₁ κ₂) κ :=
  ⟨max_le h₁.C_le h₂.C_le, le_min h₁.cStar_le h₂.cStar_le, max_le h₁.RStar_le h₂.RStar_le,
    le_min h₁.gStar_le h₂.gStar_le, le_min h₁.vStar_le h₂.vStar_le,
    fun K α => max_le (h₁.mThr_le K α) (h₂.mThr_le K α)⟩

/-- `merge` is monotone in both arguments for the numerical order. -/
theorem numLE_merge_mono {κ₁ κ₁' κ₂ κ₂' : KitConstants d} (h₁ : NumLE κ₁ κ₁')
    (h₂ : NumLE κ₂ κ₂') : NumLE (merge κ₁ κ₂) (merge κ₁' κ₂') :=
  numLE_merge_of (h₁.trans (numLE_merge_left κ₁' κ₂')) (h₂.trans (numLE_merge_right κ₁' κ₂'))

/-- `merge` is monotone in the first argument. -/
theorem numLE_merge_mono_left {κ₁ κ₁' : KitConstants d} (h : NumLE κ₁ κ₁') (κ₂ : KitConstants d) :
    NumLE (merge κ₁ κ₂) (merge κ₁' κ₂) :=
  numLE_merge_mono h (NumLE.refl κ₂)

/-- `merge` is monotone in the second argument. -/
theorem numLE_merge_mono_right (κ₁ : KitConstants d) {κ₂ κ₂' : KitConstants d}
    (h : NumLE κ₂ κ₂') : NumLE (merge κ₁ κ₂) (merge κ₁ κ₂') :=
  numLE_merge_mono (NumLE.refl κ₁) h

end KitConstants

end IsotropicDrift.Construction

end
