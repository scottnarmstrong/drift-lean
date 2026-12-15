/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Potentials
public import IsotropicDrift.Frozen.Defs.Cube
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! # The coarse-grained minimizer and its potentials on a cube -/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

private theorem cube_nonempty (z : PDE.Vec d) {L : ℝ} (hL : 0 < L) :
    (cube z L).Nonempty := by
  rw [PoincareForms.cube_eq_metric_ball z hL]
  exact ⟨z, Metric.mem_ball_self (half_pos hL)⟩

/-- Section 6, the potentials of a given minimizer on a cube, as used
in Section 8, Section 10, Section 11 and Section 12. -/
theorem exists_potentials_of_minimizer_cube (z : PDE.Vec d) {L : ℝ} (hL : 0 < L)
    {c : PDE.Vec d → PDE.Mat d}
    {μ M : ℝ} (h : EllipticOn (cube z L) c μ M) (p q : PDE.Vec d) (φ : PDE.H10Function (cube z L))
    {g : PDE.Vec d → PDE.Vec d} (hg : IsSolenoidalZero (cube z L) g)
    (hmin : ∀ e ∈ cgEnergies (cube z L) c p q,
      (⨍ x in (cube z L), (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) ≤ e) :
    ∃ u v : PDE.H1Function (cube z L),
      (∀ᵐ x ∂volume.restrict (cube z L), p + φ.toH1Function.grad x = u.grad x + v.grad x) ∧
      (∀ᵐ x ∂volume.restrict (cube z L), q + g x = c x *ᵥ u.grad x - (c x)ᵀ *ᵥ v.grad x) ∧
      (∀ ψ : PDE.H10Function (cube z L),
        ∫ x in (cube z L), PDE.vecDot (c x *ᵥ u.grad x) (ψ.toH1Function.grad x) = 0) ∧
      (∀ ψ : PDE.H10Function (cube z L),
        ∫ x in (cube z L), PDE.vecDot ((c x)ᵀ *ᵥ v.grad x) (ψ.toH1Function.grad x) = 0) := by
  have hU := PoincareForms.isOpenBoundedConvexDomain_cube z L
  exact exists_potentials_of_minimizer hU.isOpen hU.isBoundedDomain.isBounded hU.convex
    (cube_nonempty z hL) h p q φ hg hmin

/-- Section 6, the minimizing field, both potentials and the normalized
energy identity on a cube. -/
theorem coarseGrained_minimizer_potentials_cube (z : PDE.Vec d) {L : ℝ} (hL : 0 < L)
    {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ} (h : EllipticOn (cube z L) c μ M)
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained (cube z L) c A)
    (p q : PDE.Vec d) :
    ∃ (φ : PDE.H10Function (cube z L)) (g : PDE.Vec d → PDE.Vec d), IsSolenoidalZero (cube z L) g ∧
      (1 / 2 : ℝ) * (Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q)) =
        ⨍ x in (cube z L), (1 / 2 : ℝ) *
          (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
            (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x))) ∧
      ∃ u v : PDE.H1Function (cube z L),
        (∀ᵐ x ∂volume.restrict (cube z L), p + φ.toH1Function.grad x = u.grad x + v.grad x) ∧
        (∀ᵐ x ∂volume.restrict (cube z L), q + g x = c x *ᵥ u.grad x - (c x)ᵀ *ᵥ v.grad x) ∧
        (∀ ψ : PDE.H10Function (cube z L),
          ∫ x in (cube z L), PDE.vecDot (c x *ᵥ u.grad x) (ψ.toH1Function.grad x) = 0) ∧
        (∀ ψ : PDE.H10Function (cube z L),
          ∫ x in (cube z L), PDE.vecDot ((c x)ᵀ *ᵥ v.grad x) (ψ.toH1Function.grad x) = 0) ∧
        Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q) =
          2 * (p ⬝ᵥ q) + 4 * ⨍ x in (cube z L), v.grad x ⬝ᵥ (PDE.symmPart (c x) *ᵥ v.grad x) := by
  have hU := PoincareForms.isOpenBoundedConvexDomain_cube z L
  exact coarseGrained_minimizer_potentials hU.isOpen hU.isBoundedDomain.isBounded hU.convex
    (cube_nonempty z hL) h hA p q

end IsotropicDrift.Foundations
