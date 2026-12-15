/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments2.Root
public import IsotropicDrift.Proofs.Moments2.Cells
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# The cells tile `Q_top`; the hit data on `E_b` (Section 14)

* The cells of every level `k ≤ i` tile a closed cube centred on `r_iℤ^d` whose side is an odd
  multiple of `r_i`, in particular `Q̄_top` (`i = h_*`).
* On `E_b` there are a hit core, its candidate and its group.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `r_i` is an odd multiple of `r_k` for `k ≤ i`. -/
theorem mom_radius_odd_multiple {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    {k i : ℕ} (h : k ≤ i) : ∃ M : ℕ, S.r i = (2 * (M : ℝ) + 1) * S.r k := by
  induction i, h using Nat.le_induction with
  | base => exact ⟨0, by rw [Nat.cast_zero, mul_zero, zero_add, one_mul]⟩
  | succ i _ ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨N, hN⟩ := mom_ratio_odd S i
      refine ⟨2 * N * M + N + M, ?_⟩
      rw [hN, hM]
      push_cast
      ring

/-- **The cells of level `k ≤ i` tile `Q̄_top`**, for `Q_top` built on the mesh `r_i`. -/
theorem mom_top_tiled {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    {k i : ℕ} (h : k ≤ i) (y : Vec d) {u : ℝ} (hu : 0 ≤ u) :
    ∃ (c : Fin d → ℤ) (M : ℕ),
      momTopCenter (S.r i) y = S.r k • latticePoint c ∧
      momTopSide (S.r i) u = (2 * (M : ℝ) + 1) * S.r k ∧
      closure (cube (momTopCenter (S.r i) y) (momTopSide (S.r i) u)) =
        ⋃ j ∈ {j : Fin d → ℤ | ∀ a, |j a - c a| ≤ (M : ℤ)}, momCell (S.r k) j := by
  obtain ⟨N, hN⟩ := mom_radius_odd_multiple S h
  obtain ⟨s, hs⟩ := (momTopSide_spec (hierarchy_radius_pos S i) hu).1
  set c : Fin d → ℤ := fun a => (2 * (N : ℤ) + 1) * round (y a / S.r i) with hc
  set M : ℕ := 2 * s * N + s + N with hM
  have hcenter : momTopCenter (S.r i) y = S.r k • latticePoint c := by
    funext a
    change S.r i * (round (y a / S.r i) : ℝ) =
      S.r k * (((2 * (N : ℤ) + 1) * round (y a / S.r i) : ℤ) : ℝ)
    generalize round (y a / S.r i) = z
    rw [hN]
    push_cast
    ring
  have hside : momTopSide (S.r i) u = (2 * (M : ℝ) + 1) * S.r k := by
    rw [hs, hN, hM]
    push_cast
    ring
  refine ⟨c, M, hcenter, hside, ?_⟩
  rw [hcenter, hside]
  exact mom_cube_tiled (hierarchy_radius_pos S k) c M

/-- On `E_b` there are `m` with `b = m + 1 ≥ 9`, a group `γ` admitted at `b`, a candidate `ξ`
of `γ` and a core of `ξ` with `□̄_z ∩ B_{3.65 r_core}(y) ≠ ∅`. -/
theorem mom_hit_exists {p : ConstructionParams d} {kit : Kit d} {run : Run d} {b : ℕ}
    {z : Fin d → ℤ} {ω : Realization d} (hω : ω ∈ coreHitEvent p kit run b z) :
    ∃ m : ℕ, b = m + 1 ∧ 8 ≤ m ∧
      ∃ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted m,
        ∃ ξ ∈ γ.ancestry, ∃ co ∈ ξ.ancestry,
          (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty := by
  obtain ⟨h9, γ, hγ, co, hco, hit⟩ := hω
  obtain ⟨ξ, hξ, hcoξ⟩ := mem_iUnion₂.mp hco
  exact ⟨b - 1, by omega, by omega, γ, hγ, ξ, hξ, co, hcoξ, hit⟩

end IsotropicDrift.Construction

end
