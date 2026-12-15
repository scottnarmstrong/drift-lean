/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Steps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Radius and displacement bounds for orthogonal insertion
-/

public section

open Filter Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem forHierarchyScales_of_forall
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ∀ K α (S : ScaleParameters K α), Ψ K α S) : ForHierarchyScales d Ψ := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales
  apply Eventually.of_forall
  intro γA
  apply Eventually.of_forall
  intro cEff
  apply Eventually.of_forall
  intro rSep
  apply Eventually.of_forall
  intro cShell
  apply Eventually.of_forall
  intro cB
  apply Eventually.of_forall
  intro cCap
  apply Eventually.of_forall
  intro cDep
  apply Eventually.of_forall
  intro c0 K _ _ _ _ _ E _ _ _ α _ _
  apply Eventually.of_forall
  intro m
  apply Eventually.of_forall
  intro η S _
  exact h K α S

theorem list_generation_le {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {n : ℕ} {H : Set (Label d)} {A : ℝ} {L : Set (LBall d)} (hH : IsAdmissibleHierarchy S n H)
    (hL : IsRescaledList H A L) (c : LBall d) (hc : c ∈ L) : c.label.generation ≤ n :=
  (hH.1.1 c.label (hL.2 c hc).1).2.2

theorem list_radius_pos {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {n : ℕ} {H : Set (Label d)} {A : ℝ} {L : Set (LBall d)} (hH : IsAdmissibleHierarchy S n H)
    (hL : IsRescaledList H A L) {c : LBall d} (hc : c ∈ L) : 0 < c.radius :=
  (hH.1.1 c.label (hL.2 c hc).1).1.trans_le (hL.2 c hc).2.1

theorem norm_sub_le_path (x y z : PDE.Vec d) :
    PDE.vecEuclideanNorm (x - z) ≤ PDE.vecEuclideanNorm (x - y) + PDE.vecEuclideanNorm (y - z) := by
  simpa only [sub_add_sub_cancel] using PDE.vecEuclideanNorm_add_le (x - y) (y - z)

theorem outcome_bounds {t : ℝ} {higher : Set (LBall d)} {c : LBall d} {Q : Retained d}
    (hd : 3 ≤ d) (hc : 0 < c.radius) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hQ : IsInsertionOutcome t higher c Q) :
    1.05 * c.radius ≤ Q.ball.radius ∧ Q.ball.radius ≤ (12 ^ d + 3) * c.radius ∧
      PDE.vecEuclideanNorm (Q.ball.center - c.center) < 12 ^ d * c.radius ∧
      eBall c.center (t * c.radius) ⊆ Q.ball.ball := by
  have hp : (1 : ℝ) ≤ 12 ^ d := le_trans (by norm_num : (1 : ℝ) ≤ 12 ^ 3) (pow_le_pow_right₀ (by norm_num) hd)
  rcases hQ.2.2 with ⟨_, rfl⟩ | ⟨_, ⟨hm, _, q, hq, hqdist⟩, _, _, hnear, hr⟩
  · refine ⟨mul_le_mul_of_nonneg_right ht hc.le, mul_le_mul_of_nonneg_right ?_ hc.le, ?_, ?_⟩
    · linarith only [hp, ht']
    · change PDE.vecEuclideanNorm (c.center - c.center) < 12 ^ d * c.radius
      rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      positivity
    · exact Subset.rfl
  · have hm1 : (1 : ℝ) ≤ 12 ^ Q.parents.card := one_le_pow₀ (by norm_num)
    have hmd : (12 : ℝ) ^ Q.parents.card ≤ 12 ^ d := pow_le_pow_right₀ (by norm_num) hm
    have hclose := (hnear q hq).trans_lt hqdist
    refine ⟨?_, ?_, hclose.trans_le (mul_le_mul_of_nonneg_right hmd hc.le), ?_⟩
    · rw [hr]
      exact mul_le_mul_of_nonneg_right (by linarith only [hm1]) hc.le
    · rw [hr]
      exact mul_le_mul_of_nonneg_right (add_le_add hmd le_rfl) hc.le
    · intro x hx
      change PDE.vecEuclideanNorm (x - c.center) < t * c.radius at hx
      change PDE.vecEuclideanNorm (x - Q.ball.center) < Q.ball.radius
      rw [hr]
      calc
        _ ≤ PDE.vecEuclideanNorm (x - c.center) +
            PDE.vecEuclideanNorm (c.center - Q.ball.center) := norm_sub_le_path x _ _
        _ < t * c.radius + 12 ^ Q.parents.card * c.radius := by
          rw [PDE.vecEuclideanNorm_sub_comm c.center]
          exact add_lt_add hx hclose
        _ ≤ _ := by
          rw [add_mul, add_comm (t * c.radius)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ht'.trans (by norm_num)) hc.le)

/-- Proof fact of `p.fixed`(f) used at Section 7 and Section 13: the ball retained for `(z, ρ)` lies
in `B_{(2·12^d+3)ρ}(z)`. -/
theorem fixed_ball_reach (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ _ _ _ _ L t => ∀ c ∈ L, ∀ Q ∈ retained t L,
      Q.ball.label = c.label → Q.ball.ball ⊆ eBall c.center ((2 * 12 ^ d + 3) * c.radius) := by
  apply forHierarchyScales_of_forall
  intro K α S n H hH A _ _ L hL t ht ht' c hc Q hQ heq
  obtain ⟨c', hc', ho⟩ := (mem_retained_iff t L n (list_generation_le hH hL) Q).mp hQ
  have hcc : c' = c := hL.1 hc' hc (ho.1.symm.trans heq)
  subst c'
  obtain ⟨_, hr, hdist, _⟩ := outcome_bounds hd (list_radius_pos hH hL hc) ht ht' ho
  intro x hx
  change PDE.vecEuclideanNorm (x - Q.ball.center) < Q.ball.radius at hx
  change PDE.vecEuclideanNorm (x - c.center) < _
  calc
    _ ≤ PDE.vecEuclideanNorm (x - Q.ball.center) +
        PDE.vecEuclideanNorm (Q.ball.center - c.center) := norm_sub_le_path x _ _
    _ < (12 ^ d + 3) * c.radius + 12 ^ d * c.radius :=
      add_lt_add (hx.trans_le hr) hdist
    _ = _ := by ring

end IsotropicDrift.Construction
