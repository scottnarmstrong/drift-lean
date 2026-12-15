/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.OrthantFlux
public import IsotropicDrift.Foundations.Neumann.ProjectionClosedGraph
public import PDEFoundation.PDE.DirichletGradientConvergence

/-!
# Neumann gradient estimate on a straightened crescent

Section 4 of an earlier version, proof step `e.annular.8`. Apply the
round-shell projection estimate after the finitely many reflections.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann

variable {d : ℕ}

private theorem orthantShell_empty :
    orthantShell (∅ : Finset (Fin d)) 2 = Neumann.roundAnnulus 0 1 2 := by
  rw [Neumann.roundAnnulus_eq_ball_sdiff_closedBall _ (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 2)]
  have h : positiveOrthant (∅ : Finset (Fin d)) = univ := by
    ext x
    simp only [positiveOrthant, mem_ofPred_eq, Finset.notMem_empty, false_implies, implies_true, mem_univ]
  rw [orthantShell, h, inter_univ]
  rfl

/-- The round-shell Neumann projection estimate transfers to every
straightened parent orthant. The constant is independent of the number
and selection of parents. -/
theorem exists_gradient_projection_bound_on_orthantShell (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (I : Finset (Fin d)) (u : H1Function (orthantShell I 2))
      {F : Vec d → Vec d}, IsWeakSolution u 0 F → GradMemLpOn (orthantShell I 2) (ENNReal.ofReal p) F →
        GradMemLpOn (orthantShell I 2) (ENNReal.ofReal p) u.grad ∧
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn (orthantShell I 2)) ≤
          C * eLpNorm (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p) (volumeOn (orthantShell I 2)) := by
  obtain ⟨C, hC, hP⟩ := exists_gradient_projection_bound_on_roundAnnulus_zero hd
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hp
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by
    simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  let D : ℝ≥0∞ := ENNReal.ofReal C
  have bound (I : Finset (Fin d)) (u : H1Function (orthantShell I 2)) {F : Vec d → Vec d}
      (hu : IsWeakSolution u 0 F) (hF : GradMemLpOn (orthantShell I 2) q F) :
      GradMemLpOn (orthantShell I 2) q u.grad ∧
      eLpNorm (fun x => vecEuclideanNorm (u.grad x)) q (volumeOn (orthantShell I 2)) ≤
        (D * 2 ^ I.card) * eLpNorm (fun x => vecEuclideanNorm (F x)) q (volumeOn (orthantShell I 2)) := by
    induction I using Finset.induction_on generalizing F with
    | empty =>
        revert u hF
        simp only [Finset.card_empty, pow_zero, mul_one]
        rw [orthantShell_empty]
        intro u hu hF
        obtain ⟨hG, h⟩ := hP u hu hF
        refine ⟨hG, ?_⟩
        have hfinite := (hG.memLp_vecEuclideanNorm).eLpNorm_lt_top.ne
        have hfinite' : D * eLpNorm (fun x => vecEuclideanNorm (F x)) q
            (volumeOn (Neumann.roundAnnulus 0 1 2)) ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.memLp_vecEuclideanNorm.eLpNorm_lt_top.ne
        refine (ENNReal.toReal_le_toReal hfinite hfinite').mp ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
        simpa only [GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm] using h
    | insert i I hi ih =>
        obtain ⟨w, hw, hOn⟩ := exists_reflected_weakSolution I i hi hu
        obtain ⟨hH, hHn⟩ := reflectedFlux_memLp_and_bound I i hi hq hF
        obtain ⟨hW, hb⟩ := ih w hw hH
        let V := orthantShell (insert i I) 2
        let U := orthantShell I 2
        have hVU : V ⊆ U := by
          dsimp only [V, U]
          rw [orthantShell_insert_eq_levelSide]
          exact Gluing.levelSide_subset _ _ _
        have hμ : volumeOn V ≤ volumeOn U := Measure.restrict_mono hVU le_rfl
        have hae : w.grad =ᵐ[volumeOn V] u.grad :=
          (ae_restrict_mem (isOpen_orthantShell _ _).measurableSet).mono fun _ hx => hOn hx
        refine ⟨fun j => ((hW j).mono_measure hμ).ae_eq
          (hae.mono fun _ hx => congrFun hx j), ?_⟩
        calc
          eLpNorm (fun x => vecEuclideanNorm (u.grad x)) q (volumeOn V) =
              eLpNorm (fun x => vecEuclideanNorm (w.grad x)) q (volumeOn V) :=
            eLpNorm_congr_ae (hae.mono fun _ hx => congrArg vecEuclideanNorm hx.symm)
          _ ≤ eLpNorm (fun x => vecEuclideanNorm (w.grad x)) q (volumeOn U) :=
            eLpNorm_mono_measure _ hμ
          _ ≤ _ := hb
          _ ≤ (D * 2 ^ I.card) * (2 * eLpNorm (fun x => vecEuclideanNorm (F x)) q (volumeOn V)) :=
            mul_le_mul_right hHn _
          _ = _ := by rw [Finset.card_insert_of_notMem hi, pow_succ]; ac_rfl
  refine ⟨D * 2 ^ d, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by finiteness), ?_⟩
  intro I u F hu hF
  obtain ⟨h, hb⟩ := bound I u hu hF
  refine ⟨h, hb.trans ?_⟩
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_right₀ (by norm_num)
    (by simpa only [Fintype.card_fin] using Finset.card_le_univ I)) D) _

end IsotropicDrift.Foundations.Clearing
