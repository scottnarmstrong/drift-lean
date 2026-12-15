/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.SobolevAdapt.Truncation
import PDEFoundation.Sobolev.Ch4.H10Truncation
import PDEFoundation.PDE.DGNM.Bridge
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A conductor potential is a supersolution across its conductor

For the comparisons of Section 13, the barrier can be made
constant in a collar by padding the conductor. The resulting potential
is harmonic off the padded conductor and a supersolution on the entire ball.
The weak sign follows by capping a nonnegative variation at one.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped Topology

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift

variable {d : ℕ} {B G : Set (Vec d)} {a : CoeffField d} {κ M : ℝ}

private theorem nonneg_on_inactive_levels (hB : IsOpen B) (hfin : volume B ≠ ⊤)
    (hGB : G ⊆ B) (hκ : 0 ≤ κ) (ha : IsBoundedCoercive a B κ M)
    (p φ : H10Function B) (hp : ∀ᵐ x ∂volumeOn G, p x = 1)
    (hEq : ∀ v : H10Function B, (∀ᵐ x ∂volumeOn G, v x = 0) →
      ∫ x in B, vecDot (matVecMul (a x) (p.grad x)) (v.grad x) = 0)
    (hφ : ∀ᵐ x ∂volumeOn B, 0 ≤ φ x) {t : ℝ} (ht : 0 < t) :
    0 ≤ ∫ x in B, {x | p x + t * φ x ≤ 1}.indicator
      (fun x => vecDot (matVecMul (a x) (p.grad x)) (φ.grad x)) x := by
  classical
  obtain ⟨s, hs⟩ := exists_h10_smul t φ
  let q := h10Sub p (h10Sub (h10Sub s s) s)
  let w := positivePartH10 hB hfin q (show 0 ≤ (1 : ℝ) by norm_num)
  let v := h10Sub s w
  have hs₀ (x : Vec d) : s x = t * φ x := by
    rw [hs]
    rfl
  have hs₁ (x : Vec d) : s.grad x = t • φ.grad x := by
    rw [hs]
    rfl
  have hq (x : Vec d) : q x = p x + t * φ x := by
    change p x - (s x - s x - s x) = _
    rw [hs₀]
    ring
  have hqg (x : Vec d) : q.grad x = p.grad x + s.grad x := by
    change p.grad x - (s.grad x - s.grad x - s.grad x) = _
    abel
  have hv : ∀ᵐ x ∂volumeOn G, v x = 0 := by
    filter_upwards [hp, ae_mono (Measure.restrict_mono_set volume hGB) hφ] with x hx hy
    change s x - max (q x - 1) 0 = 0
    rw [hq, hx, add_sub_cancel_left, hs₀, max_eq_left (mul_nonneg ht.le hy), sub_self]
  let S := {x | p x + t * φ x ≤ 1}
  have hS : NullMeasurableSet S (volumeOn B) :=
    nullMeasurableSet_le (p.memL2.aemeasurable.add (φ.memL2.aemeasurable.const_mul t)) aemeasurable_const
  let J := fun x => matVecMul (a x) (p.grad x)
  let f := fun x => vecDot (J x) (φ.grad x)
  let e := fun x => vecDot (J x) (p.grad x)
  have hJ := ha.memVectorL2On_matVecMul p.gradMemL2
  have hf := (integrableOn_vecDot_of_memVectorL2On hJ φ.gradMemL2).indicator₀ hS
  have he := (integrableOn_vecDot_of_memVectorL2On hJ p.gradMemL2).indicator₀ hS.compl
  have htest := hEq v hv
  have hcalc (x : Vec d) : vecDot (J x) (v.grad x) =
      t * S.indicator f x - Sᶜ.indicator e x := by
    change vecDot (J x) (s.grad x - {y | 1 < q y}.indicator q.grad x) = _
    by_cases hx : x ∈ S
    · have hx' : x ∉ {y | 1 < q y} := by
        change ¬ 1 < q x
        rw [hq]
        exact not_lt_of_ge hx
      rw [indicator_of_notMem hx', sub_zero, hs₁, DGNM.vecDot_smul_right,
        indicator_of_mem hx, indicator_of_notMem (show x ∉ Sᶜ from not_not_intro hx), sub_zero]
    · have hx' : x ∈ {y | 1 < q y} := by
        change 1 < q x
        rw [hq]
        exact lt_of_not_ge hx
      rw [indicator_of_mem hx', hqg, indicator_of_notMem hx, indicator_of_mem (show x ∈ Sᶜ from hx),
        mul_zero, zero_sub, show s.grad x - (p.grad x + s.grad x) = -p.grad x by abel]
      simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, e]
  change (∫ x in B, vecDot (J x) (v.grad x)) = 0 at htest
  simp_rw [hcalc] at htest
  rw [integral_sub (hf.const_mul _) he, integral_const_mul] at htest
  have hnon : 0 ≤ ∫ x in B, Sᶜ.indicator e x := by
    apply integral_nonneg_of_ae
    filter_upwards [ha.coercive] with x hx
    by_cases hs : x ∈ Sᶜ
    · rw [indicator_of_mem hs, show e x = vecDot (J x) (p.grad x) from rfl, vecDot_comm]
      exact (mul_nonneg hκ (vecNormSq_nonneg _)).trans (hx _)
    · rw [indicator_of_notMem hs, Pi.zero_apply]
  exact nonneg_of_mul_nonneg_left (by linarith only [htest, hnon]) ht

/-- The potential of the paper has a nonnegative flux pairing against
nonnegative zero-trace tests, including those that touch its conductor. -/
theorem conductor_supersolution (hB : IsOpen B) (hfin : volume B ≠ ⊤)
    (hGB : G ⊆ B) (hκ : 0 ≤ κ) (ha : IsBoundedCoercive a B κ M)
    (p : H10Function B) (hp : ∀ᵐ x ∂volumeOn G, p x = 1)
    (hupper : ∀ᵐ x ∂volumeOn B, p x ≤ 1)
    (hEq : ∀ v : H10Function B, (∀ᵐ x ∂volumeOn G, v x = 0) →
      ∫ x in B, vecDot (matVecMul (a x) (p.grad x)) (v.grad x) = 0)
    (φ : H10Function B) (hφ : ∀ᵐ x ∂volumeOn B, 0 ≤ φ x) :
    0 ≤ ∫ x in B, vecDot (matVecMul (a x) (p.grad x)) (φ.grad x) := by
  classical
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  let S (n : ℕ) := {x | p x + t n * φ x ≤ 1}
  let F := fun x => vecDot (matVecMul (a x) (p.grad x)) (φ.grad x)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hFt : IntegrableOn F B :=
    integrableOn_vecDot_of_memVectorL2On (ha.memVectorL2On_matVecMul p.gradMemL2) φ.gradMemL2
  have hS (n : ℕ) : NullMeasurableSet (S n) (volumeOn B) :=
    nullMeasurableSet_le (p.memL2.aemeasurable.add (φ.memL2.aemeasurable.const_mul (t n)))
      aemeasurable_const
  have hlim : Tendsto (fun n => ∫ x in B, (S n).indicator F x) atTop (𝓝 (∫ x in B, F x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun n => (hFt.indicator₀ (hS n)).aestronglyMeasurable) hFt.norm ?_ ?_
    · intro n
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ S n
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
    · filter_upwards [hupper, SobolevAdapt.grad_ae_zero_on_level_set hB p.toH1Function 1] with x hx hp₀
      rcases hx.lt_or_eq with hx | hx
      · have he : Tendsto (fun n => p x + t n * φ x) atTop (𝓝 (p x)) := by
          simpa only [zero_mul, add_zero] using
            (tendsto_const_nhds (x := p x)).add
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (φ x))
        apply tendsto_const_nhds.congr'
        filter_upwards [he.eventually (gt_mem_nhds hx)] with n hn
        exact (indicator_of_mem (show x ∈ S n from hn.le) _).symm
      · have hf : F x = 0 := by
          dsimp [F]
          rw [hp₀ hx, show matVecMul (a x) 0 = 0 from Matrix.mulVec_zero _, DGNM.vecDot_zero_left]
        simp only [hf, indicator_apply, ite_self]
        exact tendsto_const_nhds
  exact ge_of_tendsto' hlim fun n => nonneg_on_inactive_levels hB hfin hGB hκ ha p φ hp hEq hφ (ht n)

end IsotropicDrift.Foundations.UnitCore
