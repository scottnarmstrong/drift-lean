/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch

/-!
# Uniqueness of weak gradients and weak divergences up to a.e. equality
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- Weak gradients of the same function agree a.e., if their components are locally
integrable. -/
theorem weakGradient_ae_unique {u : Vec d → ℝ} {Du Dv : Vec d → Vec d}
    (hu : HasWeakGradientOn univ u Du) (hv : HasWeakGradientOn univ u Dv)
    (hDu : ∀ i, LocallyIntegrable (fun x => Du x i) volume)
    (hDv : ∀ i, LocallyIntegrable (fun x => Dv x i) volume) : Du =ᵐ[volume] Dv := by
  have hi (i : Fin d) : (fun x => Du x i) =ᵐ[volume] fun x => Dv x i := by
    simpa only [Measure.restrict_univ] using
      PDE.HasWeakPartialDerivOn.ae_eq isOpen_univ ((hDu i).locallyIntegrableOn _)
        ((hDv i).locallyIntegrableOn _) (hu i) (hv i)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact funext hx

/-- Weak divergences of a.e. equal fields agree a.e. -/
theorem weakDivergence_ae_unique {J J' : Vec d → Vec d} {D D' : Vec d → ℝ}
    (h : IsWeakDivergence J D) (h' : IsWeakDivergence J' D') (hJ : J =ᵐ[volume] J') :
    D =ᵐ[volume] D' := by
  refine ae_eq_of_integral_contDiff_smul_eq h.2.1 h'.2.1 fun g hg hgc => ?_
  have e1 := h.2.2 g (hg.of_le (by exact_mod_cast le_top)) hgc
  have e2 := h'.2.2 g (hg.of_le (by exact_mod_cast le_top)) hgc
  have e3 : ∫ x, PDE.vecDot (J x) (fun i => fderiv ℝ g x (PDE.basisVec i)) =
      ∫ x, PDE.vecDot (J' x) (fun i => fderiv ℝ g x (PDE.basisVec i)) :=
    integral_congr_ae (hJ.mono fun x hx => by simp only [hx])
  calc ∫ x, g x • D x = ∫ x, D x * g x := by simp only [smul_eq_mul, mul_comm]
    _ = ∫ x, D' x * g x := by rw [e1, e2, e3]
    _ = ∫ x, g x • D' x := by simp only [smul_eq_mul, mul_comm]

end IsotropicDrift.Construction

end
