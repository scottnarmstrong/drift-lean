/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch

/-!
# The support of the skew part of a compact correction (Section 11)

`P` of `IsPatchOut` is the sweep correction extended by zero off `B_{1.65 r_D}(x_D)`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem IsPatchOut.P_support {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {H : Set (Label d)}
    {tr : ℕ} {D : Hole d} {c : PDE.Vec d → PDE.Mat d} {F : PDE.Vec d → PDE.Vec d}
    {v : PDE.Vec d → ℝ} {Dv ξ : PDE.Vec d → PDE.Vec d} {out : PatchOut d}
    (h : IsPatchOut p kit n H tr D c F v Dv ξ out) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → out.P x = 0 := by
  unfold IsPatchOut at h
  obtain ⟨-, dF, DdF, Dχ, Dω, -, -, -, -, hw, hP, hE⟩ := h
  filter_upwards [hP] with x hx hxn
  rw [hx]
  exact Set.indicator_of_notMem hxn _

end IsotropicDrift.Construction

end
