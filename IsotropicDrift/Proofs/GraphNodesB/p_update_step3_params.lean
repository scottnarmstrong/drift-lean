/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Proofs.UpdateNewResidual.Defs
import IsotropicDrift.Proofs.UpdateTrialCap.Scales
import IsotropicDrift.Proofs.UpdateOverlapRun.Load
import IsotropicDrift.Proofs.UpdateSubstepLocal.Reach
import IsotropicDrift.Proofs.UpdateWeights.FamilyScales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.BaseRows
import IsotropicDrift.Foundations.Params.Exponents
import PDEFoundation.Ambient.EuclideanNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Graph node `p.update#step3-params`

Section 11: with `s = s_ν`, `S = s_{ν+1}`, `l = l_ν = S / s` one has
`l ∈ [L^{1/n_sub}/3, 3 L^{1/n_sub}]`; the working sides are `R_{n_sub-1} = 34 T`,
`R_μ = 53 T + 20 ∑_{μ < j ≤ n_sub-2} s_{j+1}` and `R_{-1} = R_0 + 20 s_1 ≤ 54 T`
(`workSideBefore p n 0`), so that `R_{ν-1} ≥ R_ν + 19 S`; the profile `π` of the cells is
smooth, invariant under signed permutations, supported in `1.4 □₀`, a partition of unity over the
lattice, with `|∇π| + |∇²π| ≤ C`.

The scales are `substepScale`, the ratios `substepRatio`, the tolerances `d_ν` `substepD`, the
profile `KitConstants.partition`.  `R_{-1} ≤ 54 T` needs a large base scale.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction

variable {d : ℕ}

private theorem graphNodeB_m_mono (p : ConstructionParams d) (n : ℕ) :
    p.S.m n ≤ p.S.m (n + 1) := by
  change p.S.mShifted (n + 2) ≤ p.S.mShifted (n + 2 + 1)
  have ht := p.K.tau_pos p.S.one_lt_alpha
  nth_rewrite 2 [ScaleParameters.mShifted]
  exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (p.S.mShifted (n + 2)))
    (by linarith only [ht] : 1 ≤ 1 + p.K.tau p.α / 2)).trans (Nat.le_ceil _)

/-- The ratios and working sides of Step 3, for all parameters:
`l_ν ∈ [L^{1/n_sub}/3, 3 L^{1/n_sub}]`, `R_{n_sub-1} = 34 T`, the formula of `R_μ`, and
`R_{ν-1} ≥ R_ν + 19 s_{ν+1}` for `ν < n_sub`. -/
theorem graphNodeB_step3_sides (hd : 0 < d) (p : ConstructionParams d) (n : ℕ) :
    (∀ ν, p.S.bigL n ^ (1 / ((nSub d) : ℝ)) / 3 ≤ substepRatio p n ν ∧
        substepRatio p n ν ≤ 3 * p.S.bigL n ^ (1 / ((nSub d) : ℝ))) ∧
      workSide p n (nSub d - 1) = 34 * p.S.r (n + 1) ∧
      (∀ μ, μ + 1 < nSub d → workSide p n μ = 53 * p.S.r (n + 1) +
        20 * ∑ j ∈ Finset.Ico (μ + 1) (nSub d - 1), substepScale p n (j + 1)) ∧
      workSideBefore p n 0 = workSide p n 0 + 20 * substepScale p n 1 ∧
      (∀ ν, 0 < ν → workSideBefore p n ν = workSide p n (ν - 1)) ∧
      ∀ ν < nSub d,
        workSide p n ν + 19 * substepScale p n (ν + 1) ≤ workSideBefore p n ν := by
  have hN : 0 < nSub d := by unfold nSub; omega
  refine ⟨fun ν => trialCap_substepRatio_bounds hd p n ν, ?_, fun μ hμ => ?_, ?_, fun ν hν => ?_,
    fun ν hν => ?_⟩
  · unfold workSide
    rw [ite_eq_left (by omega)]
  · unfold workSide
    rw [ite_eq_right (by omega)]
  · rfl
  · unfold workSideBefore
    rw [ite_eq_right (by omega)]
  · exact UpdateOverlapRun.ovrun_workSideBefore_margin p (graphNodeB_m_mono p n) hν

private theorem graphNodeB_workSideBefore_le (hd : 3 ≤ d) (p : ConstructionParams d) (n : ℕ)
    (hratio : 1000 * substepScale p n (nSub d - 1) ≤ substepScale p n (nSub d - 1 + 1))
    (hsum : ∑ μ ∈ Finset.range (nSub d - 1), substepScale p n (μ + 1) ≤
      1.1 * substepScale p n (nSub d - 1)) :
    workSideBefore p n 0 ≤ 54 * p.S.r (n + 1) := by
  have hN : 30 ≤ nSub d := by unfold nSub; omega
  have hlast : substepScale p n (nSub d - 1 + 1) = p.S.r (n + 1) := by
    rw [show nSub d - 1 + 1 = nSub d by omega]
    exact subLoc_substepScale_last p (by omega) n
  have hsplit : ∑ μ ∈ Finset.range (nSub d - 1), substepScale p n (μ + 1) =
      substepScale p n 1 +
        ∑ j ∈ Finset.Ico 1 (nSub d - 1), substepScale p n (j + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < nSub d - 1),
      Nat.zero_add]
  have hT : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  have h1 : workSideBefore p n 0 = workSide p n 0 + 20 * substepScale p n 1 := rfl
  have h2 : workSide p n 0 = 53 * p.S.r (n + 1) +
      20 * ∑ j ∈ Finset.Ico 1 (nSub d - 1), substepScale p n (j + 1) := by
    unfold workSide
    rw [ite_eq_right (by omega), Nat.zero_add]
  rw [hlast] at hratio
  rw [h1, h2]
  linarith only [hsum, hratio, hsplit, hT]

/-- `R_{-1} = R_0 + 20 s_1 ≤ 54 T` for every large base scale. -/
theorem graphNodeB_step3_workSide_initial (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ}
    (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ (E : ExtraConstants d) (S : ScaleParameters K α) (η Lam : ℝ),
      mbar ≤ S.mBase → ∀ n : ℕ,
        workSideBefore ⟨K, E, α, S, η, Lam⟩ n 0 ≤ 54 * S.r (n + 1) := by
  obtain ⟨mbar, H⟩ := ScaleParameters.eventually_substep_scales K hd hα
  refine ⟨mbar, fun E S η Lam hS n => ?_⟩
  have h := H S hS n
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun ν : ℕ =>
      S.r n * (3 : ℝ) ^ (ν * (S.m (n + 1) - S.m n) / nSub d) := ⟨_, rfl⟩
  have h' : ∀ ν : ℕ, 1000 ≤ s (ν + 1) / s ν ∧
      (∑ μ ∈ Finset.range ν, s (μ + 1)) ≤ 1.1 * s ν := by
    rw [hs]
    exact h.2
  have he : ∀ j, substepScale ⟨K, E, α, S, η, Lam⟩ n j = s j := fun j => by
    rw [hs]
    rfl
  have hpos : 0 < s (nSub d - 1) := by
    rw [← he]
    exact zero_lt_one.trans_le (one_le_substepScale _ _ _)
  refine graphNodeB_workSideBefore_le hd ⟨K, E, α, S, η, Lam⟩ n ?_ ?_
  · rw [he, he]
    exact (le_div_iff₀ hpos).mp (h' (nSub d - 1)).1
  · simp only [he]
    exact (h' (nSub d - 1)).2

/-- The profile `π` of the cells: smooth, invariant under signed permutations, supported in
`1.4 □₀`, a partition of unity over `ℤ^d`, with bounded first and second derivatives. -/
theorem graphNodeB_step3_partition (κ : KitConstants d) :
    ContDiff ℝ (⊤ : ℕ∞) κ.partition ∧
      (∀ O : Mat d, Homogenization.IsSignedPermutationMatrix O →
        ∀ x, κ.partition (matVecMul O x) = κ.partition x) ∧
      tsupport κ.partition ⊆ cube 0 1.4 ∧
      (∀ x, ∑ᶠ k : Fin d → ℤ, κ.partition (x - latticePoint k) = 1) ∧
      ∃ C : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ 1 κ.partition x‖ + ‖iteratedFDeriv ℝ 2 κ.partition x‖ ≤ C := by
  obtain ⟨hsmooth, hperm, hsupp, hsum⟩ := κ.partition_spec
  have hcompact : HasCompactSupport κ.partition := by
    have hb : Bornology.IsBounded (cube (0 : Vec d) 1.4) :=
      Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _
    exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hb.subset hsupp)
  have hbound (k : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k κ.partition x‖ ≤ C :=
    (hsmooth.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top))
      |>.bounded_above_of_compact_support (hcompact.iteratedFDeriv k)
  obtain ⟨C1, hC1⟩ := hbound 1
  obtain ⟨C2, hC2⟩ := hbound 2
  exact ⟨hsmooth, hperm, hsupp, hsum, C1 + C2, fun x => add_le_add (hC1 x) (hC2 x)⟩

end IsotropicDrift.GraphNodesB

end
