/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.Repair.InputGeometry
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.RepairConseq.Scales

/-!
# Local finiteness of the admitted repair groups (Section 13)

The admitted groups are outputs of the merge at separation `4`, a locally finite family whose
radii are at most `r_{n+1}`.  Hence only finitely many of them have a repair ball `B_{2R}(x_γ)`
meeting a given ball `B_R(0)`.  This is the finiteness input `hfin` of the installation
(`windowIdx`) along the listing of the admitted groups.
-/

public section

open Set PDE

namespace IsotropicDrift.Proofs.RecordsBorelClose

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

private theorem rbc_groups_isMergeInput (c : RepairCtx d) (n : ℕ) {w : ℝ}
    (hG : IsMergeInput w (c.groupInputs (c.activeAfter n) n)) :
    ∃ u, IsMergeInput u (c.groups (c.activeAfter n) n) := by
  have h := mergeOutput_isBallMerge 4 (by norm_num) (c.p.capW0 n) w _ hG
  exact ⟨_, (ballMerge_retained 4 (by norm_num) (c.p.capW0 n) w _ _ hG h).2⟩

/-- **Only finitely many admitted groups have a repair ball meeting a given ball.** -/
theorem rbc_admitted_window_finite :
    ForParameters fun p : ConstructionParams d => ∀ c : RepairCtx d, c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels → ∀ R : ℝ,
      {γ ∈ c.admitted n | (repairBall γ ∩ eBall 0 R).Nonempty}.Finite := by
  refine forParameters_imp₂ admission_mergeInputs new_generation ?_
  intro p hin hnew c hc n hn hH hc5 R
  obtain ⟨-, -, -, hG⟩ := hin c hc n hn hH hc5
  obtain ⟨-, -, hrad⟩ := hnew c hc n hn hH hc5
  obtain ⟨u, hu⟩ := rbc_groups_isMergeInput c n hG
  refine (hu.finite_centers (R + 2 * p.S.r (n + 1))).subset ?_
  rintro γ ⟨hγ, x, hx1, hx2⟩
  refine ⟨hγ.2.1, ?_⟩
  have h1 : vecEuclideanNorm (x - γ.center) < 2 * γ.radius := hx1
  have h2 : vecEuclideanNorm (x - 0) < R := hx2
  have h3 := hrad γ hγ
  have h4 : ‖γ.center - x‖ ≤ vecEuclideanNorm (x - γ.center) := by
    rw [norm_sub_rev]
    exact norm_le_vecEuclideanNorm _
  have h5 : ‖x‖ ≤ vecEuclideanNorm (x - 0) := by
    simpa only [sub_zero] using norm_le_vecEuclideanNorm x
  calc ‖γ.center‖ ≤ ‖γ.center - x‖ + ‖x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (γ.center - x) x
    _ ≤ R + 2 * p.S.r (n + 1) := by linarith only [h1, h2, h3, h4, h5]

end IsotropicDrift.Proofs.RecordsBorelClose

end
