/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.Block
import IsotropicDrift.Proofs.UpdateTrialClose.Representative
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# Basic facts on the trials used for the regularity of the linear pair

* a trial solution is bounded a.e. on compact subsets of its ball (Morrey, `trialClose_exists_continuousOn_of_dirichlet`);
* the closed balls `B̄_r(x)` are compact, and the open balls are open.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem linb_isCompact_closedEBall (x : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (closedEBall x r) := by
  have : closedEBall x r = euclideanClosedBall x r :=
    Set.ext fun _ => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm
  rw [this]
  exact isCompact_euclideanClosedBall x hr

theorem linb_isOpen_eBall (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

theorem linb_closedEBall_subset_eBall {x : Vec d} {r R : ℝ} (h : r < R) :
    closedEBall x r ⊆ eBall x R := fun _ hy =>
  lt_of_le_of_lt (show vecEuclideanNorm (_ - x) ≤ r from hy) h

/-- A trial solution is bounded a.e. on a compact subset of its ball. -/
theorem linb_trial_bdd (hd : 3 ≤ d) {B : Set (Vec d)} (hB : IsOpen B) {A : Vec d → Mat d}
    {F : Vec d → Vec d} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hsol : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (hloc : ∀ K : Set (Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K Du)
    {K : Set (Vec d)} (hK : IsCompact K) (hKB : K ⊆ B) :
    ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict K), |u x| ≤ M := by
  obtain ⟨v, hv, hvc⟩ := trialClose_exists_continuousOn_of_dirichlet (by omega) hB hsol hloc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hvc.mono hKB)
  refine ⟨M, ?_⟩
  filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem hK.measurableSet] with x hx hxK
  rw [← hx]
  simpa only [Real.norm_eq_abs] using hM x hxK

end IsotropicDrift.Construction

end
