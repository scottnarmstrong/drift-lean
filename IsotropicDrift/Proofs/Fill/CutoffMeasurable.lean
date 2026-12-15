/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.Cutoff
import IsotropicDrift.Foundations.MeasTools.ParamDeriv
import IsotropicDrift.Proofs.Fill.QuotientBorel
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Measurable cutoffs and weak gradients

The ramp of the quotient distance depends measurably on the configuration
of free balls and the evaluation point. Difference quotients give a jointly measurable
representative of the cutoff gradient.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fill_closedEBall_zero (c : Vec d) : closedEBall c 0 = {c} := by
  ext x
  change vecEuclideanNorm (x - c) ≤ 0 ↔ x ∈ ({c} : Set (Vec d))
  constructor
  · intro hx
    exact mem_singleton_iff.mpr (sub_eq_zero.mp
      (vecEuclideanNorm_eq_zero_iff.mp (le_antisymm hx (vecEuclideanNorm_nonneg _))))
  · intro hx
    rw [mem_singleton_iff.mp hx, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]


/-- Joint measurability of a quotient cutoff in the evaluation point and the data: the center,
the two ramp levels and the family of free balls may vary. -/
theorem fillCutoff_measurable {X : Type*} [MeasurableSpace X]
    (F : X → Set (Vec d × ℝ)) (c : X → Vec d) (lo hi : X → ℝ)
    (hF : @Measurable X _ _ (configSigma _) F) (hFpos : ∀ x B, B ∈ F x → 0 ≤ B.2)
    (hc : Measurable c) (hlo : Measurable lo) (hhi : Measurable hi) :
    Measurable (fun p : X × Vec d => fillCutoff (F p.1) (c p.1) (lo p.1) (hi p.1) p.2) := by
  have hpts : Measurable (fun p : X × Vec d => ((p.2, c p.1, (0 : ℝ)) : Vec d × Vec d × ℝ)) :=
    measurable_snd.prodMk ((hc.comp measurable_fst).prodMk measurable_const)
  have hDist := fill_measurable_quotientDistSet_closedEBall hpts
    (F := fun p : X × Vec d => F p.1) (hF.comp measurable_fst)
    (fun p B hB => hFpos p.1 B hB) (fun _ => le_rfl)
  have hR : Measurable (fun p : X × Vec d => quotientDistBalls (F p.1) p.2 (c p.1)) := by
    have hh := ENNReal.measurable_toReal.comp hDist
    convert hh using 1
    funext p
    change _ = (quotientDistSet (F p.1) (closedEBall (c p.1) 0) p.2).toReal
    rw [fill_closedEBall_zero, quotientDistSet_singleton,
      ENNReal.toReal_ofReal (quotientDistBalls_nonneg _ _ _)]
  unfold fillCutoff Foundations.HarnackTools.ramp
  exact measurable_const.min
    ((((hhi.comp measurable_fst).sub hR).max measurable_const).div
      ((hhi.comp measurable_fst).sub (hlo.comp measurable_fst)))

/-- For jointly measurable Lipschitz cutoffs, the weak-gradient
representatives can be chosen jointly measurable. -/
theorem exists_fillCutoff_measurable_gradient {X : Type*} [MeasurableSpace X]
    (ξ : X → Vec d → ℝ)
    (hξ : Measurable (fun p : X × Vec d => ξ p.1 p.2))
    (hLip : ∀ a, ∃ K : NNReal, LipschitzWith K (ξ a)) :
    ∃ G : X × Vec d → Vec d, Measurable G ∧
      ∀ a, (fun x => G (a, x)) =ᵐ[volume] classicalGradient (ξ a) := by
  have h (i : Fin d) : ∃ g : X × Vec d → ℝ, Measurable g ∧
      ∀ a x, DifferentiableAt ℝ (ξ a) x → g (a, x) = classicalGradient (ξ a) x i :=
    Foundations.exists_measurable_eq_fderiv_apply ξ hξ (basisVec i)
  choose g hM hEq using h
  refine ⟨fun p i => g i p, measurable_pi_iff.mpr hM, ?_⟩
  intro a
  obtain ⟨_, hK⟩ := hLip a
  filter_upwards [hK.ae_differentiableAt] with x hx
  exact funext fun i => hEq i a x hx

end IsotropicDrift.Construction

end
