/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Foundations.HarnackTools.Ramp
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Cutoffs on the sublevels of the quotient distance

The power and logarithmic ramps in Section 9.
-/

public section

open Set PDE PDE.Ch4Infra

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

variable {d : ℕ} {ψ : Vec d → ℝ}

private theorem eucLip_ramp_comp (hψ : EucLip 1 ψ) {r R : ℝ} (h : r < R) :
    EucLip (R - r)⁻¹ (ramp r R ∘ ψ) := by
  intro x y
  calc
    |ramp r R (ψ x) - ramp r R (ψ y)| ≤ |ψ x - ψ y| / (R - r) :=
      abs_ramp_sub_le r R _ _ h
    _ ≤ vecEuclideanNorm (x - y) / (R - r) := by
      refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr h.le)
      simpa only [one_mul] using hψ x y
    _ = (R - r)⁻¹ * vecEuclideanNorm (x - y) := by rw [div_eq_inv_mul]

private theorem tsupport_ramp_comp_subset (hψ : EucLip 1 ψ) (r R : ℝ) :
    tsupport (ramp r R ∘ ψ) ⊆ {x | ψ x ≤ R} :=
  closure_minimal (fun _ hx => (lt_of_not_ge fun h => hx (ramp_eq_zero (r := r) h)).le)
    (isClosed_le (hψ.continuous zero_le_one) continuous_const)

private theorem hasCompactSupport_ramp_comp (hψ : EucLip 1 ψ) {r R b : ℝ} (hb0 : 0 < b)
    (hb : {x | ψ x ≤ R} ⊆ eBall 0 b) : HasCompactSupport (ramp r R ∘ ψ) := by
  refine (isCompact_euclideanClosedBall (0 : Vec d) hb0.le).of_isClosed_subset isClosed_closure ?_
  intro x hx
  exact euclideanBall_subset_euclideanClosedBall 0 b
    ((mem_euclideanBall_iff_vecEuclideanNorm_lt hb0).mpr
      (by simpa only [eBall, mem_ofPred_eq, sub_zero] using
        hb (tsupport_ramp_comp_subset hψ r R hx)))

/-- The power cutoff of Section 9 is supported in `B₀.₉`. -/
theorem power_ramp (hψ : EucLip 1 ψ) {σ σ' : ℝ} (hσσ' : σ < σ') (hσ' : σ' ≤ 2 / 3)
    (hSublevelTwoThirds : {x | ψ x ≤ 2 / 3} ⊆ eBall 0 0.9) :
    EucLip (σ' - σ)⁻¹ (ramp σ σ' ∘ ψ) ∧
      HasCompactSupport (ramp σ σ' ∘ ψ) ∧
      tsupport (ramp σ σ' ∘ ψ) ⊆ eBall 0 0.9 ∧
      EqOn (ramp σ σ' ∘ ψ) (fun _ => 1) {x | ψ x < σ} ∧
      EqOn (ramp σ σ' ∘ ψ) (fun _ => 0) {x | ψ x < σ'}ᶜ := by
  have hSupport : {x | ψ x ≤ σ'} ⊆ eBall 0 0.9 :=
    fun x hx => hSublevelTwoThirds ((show ψ x ≤ σ' from hx).trans hσ')
  exact ⟨eucLip_ramp_comp hψ hσσ', hasCompactSupport_ramp_comp hψ (by norm_num) hSupport,
    (tsupport_ramp_comp_subset hψ σ σ').trans hSupport,
    fun _ hx => ramp_eq_one hσσ' (show ψ _ < σ from hx).le,
    fun _ hx => ramp_eq_zero (r := σ) (le_of_not_gt hx)⟩

/-- The logarithmic cutoff of Section 9 equals one on `B₁.₂₅` and is
supported in `B₁.₈₇`. The sublevel inclusion at radius `2/3` suffices for the first claim. -/
theorem log_ramp (hψ : EucLip 1 ψ)
    (hBallTwoThirds : eBall 0 (2 / 3) ⊆ {x | ψ x < 2 / 3})
    (hSublevelLog : {x | ψ x ≤ 1.42} ⊆ eBall 0 1.87) :
    EucLip 6 (ramp 1.25 1.42 ∘ ψ) ∧
      HasCompactSupport (ramp 1.25 1.42 ∘ ψ) ∧
      tsupport (ramp 1.25 1.42 ∘ ψ) ⊆ eBall 0 1.87 ∧
      EqOn (ramp 1.25 1.42 ∘ ψ) (fun _ => 1) (eBall 0 1.25) := by
  have hr : (1.25 : ℝ) < 1.42 := by norm_num
  refine ⟨(eucLip_ramp_comp hψ hr).mono (by norm_num),
    hasCompactSupport_ramp_comp hψ (by norm_num) hSublevelLog,
    (tsupport_ramp_comp_subset hψ _ _).trans hSublevelLog, ?_⟩
  intro x hx
  apply ramp_eq_one hr
  have hnorm : vecEuclideanNorm x < (1.25 : ℝ) := by simpa only [eBall, mem_ofPred_eq, sub_zero] using hx
  by_cases hi : vecEuclideanNorm x < (2 : ℝ) / 3
  · have hh : ψ x < (2 : ℝ) / 3 := hBallTwoThirds (by simpa only [eBall, mem_ofPred_eq, sub_zero])
    linarith only [hh]
  have hi' : (2 : ℝ) / 3 ≤ vecEuclideanNorm x := le_of_not_gt hi
  have hpos : 0 < vecEuclideanNorm x := by linarith only [hi']
  let c : ℝ := ((2 : ℝ) / 3 - (1.25 - vecEuclideanNorm x) / 2) / vecEuclideanNorm x
  have hcnorm : c * vecEuclideanNorm x = (2 : ℝ) / 3 - (1.25 - vecEuclideanNorm x) / 2 :=
    div_mul_cancel₀ _ hpos.ne'
  have hc0 : 0 ≤ c := by
    apply (div_nonneg ?_ hpos.le)
    linarith only [hi']
  have hc1 : c ≤ 1 := by
    apply (div_le_iff₀ hpos).mpr
    linarith only [hi', hnorm]
  have hy : c • x ∈ eBall 0 (2 / 3) := by
    change vecEuclideanNorm (c • x - 0) < _
    rw [sub_zero, vecEuclideanNorm_smul, abs_of_nonneg hc0, hcnorm]
    linarith only [hnorm]
  have hdist : vecEuclideanNorm (x - c • x) = vecEuclideanNorm x - c * vecEuclideanNorm x := by
    rw [show x - c • x = (1 - c) • x by rw [sub_smul, one_smul],
      vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr hc1), sub_mul, one_mul]
  have hlip := (le_abs_self (ψ x - ψ (c • x))).trans (hψ x (c • x))
  rw [one_mul, hdist, hcnorm] at hlip
  have hsub : ψ (c • x) < (2 : ℝ) / 3 := hBallTwoThirds hy
  linarith only [hlip, hnorm, hsub]

end IsotropicDrift.Foundations.HarnackCore

end
