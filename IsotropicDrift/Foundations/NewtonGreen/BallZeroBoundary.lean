/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.Compact
public import PDEFoundation.Sobolev.H1.DerivedTruncations
public import PDEFoundation.Sobolev.H1.LevelSets
public import PDEFoundation.Sobolev.H1.ZeroBoundaryLimit
public import PDEFoundation.Measure.LpDominatedConvergence
public import PDEFoundation.Measure.BallVolume

/-! # Zero boundary values on a ball

Section 9 of an earlier version. A representative continuous at the
sphere with zero boundary values belongs to the supported smooth closure.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE Set MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem mem_sphere_of_mem_closed_of_notMem_ball {c x : Vec d} {R : ℝ}
    (hxc : x ∈ euclideanClosedBall c R) (hxo : x ∉ euclideanBall c R) :
    x ∈ euclideanSphere c R := by
  change euclideanSqDist x c = R ^ 2
  exact le_antisymm hxc (le_of_not_gt hxo)

private theorem sublevel_support {c : Vec d} {R : ℝ}
    (u : Vec d → ℝ)
    (hc : ∀ x ∈ euclideanSphere c R, ContinuousWithinAt u (euclideanClosedBall c R) x)
    (hz : ∀ x ∈ euclideanSphere c R, u x = 0) {ε : ℝ} (hε : 0 < ε) :
    closure {x | x ∈ euclideanBall c R ∧ ε ≤ |u x|} ⊆ euclideanBall c R := by
  let A : Set (Vec d) := {x | x ∈ euclideanBall c R ∧ ε ≤ |u x|}
  have hAc : A ⊆ euclideanClosedBall c R := fun _ hx =>
    euclideanBall_subset_euclideanClosedBall _ _ hx.1
  intro x hx
  by_contra hxo
  have hxc := closure_minimal hAc (isClosed_euclideanClosedBall c R) hx
  have hxs := mem_sphere_of_mem_closed_of_notMem_ball hxc hxo
  have hlt : |u x| < ε := by rw [hz x hxs, abs_zero]; exact hε
  have he := ((hc x hxs).abs.tendsto.eventually_lt_const hlt).filter_mono
    (nhdsWithin_mono x hAc)
  let : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  obtain ⟨y, hy, hy'⟩ := (he.and (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[A] x, y ∈ A)).exists
  exact (not_lt_of_ge hy'.2) hy

/-- A Sobolev representative with continuous zero values at the sphere belongs to
the zero-boundary Sobolev space. -/
theorem memH10_of_zero_on_sphere {c : Vec d} {R : ℝ} (hR : 0 < R)
    (u : H1Function (euclideanBall c R))
    (hc : ∀ x ∈ euclideanSphere c R, ContinuousWithinAt u.toFun (euclideanClosedBall c R) x)
    (hz : ∀ x ∈ euclideanSphere c R, u.toFun x = 0) :
    MemH10 (euclideanBall c R) u.toFun := by
  let B := euclideanBall c R
  let μ := volumeOn B
  let : IsFiniteMeasure μ := ⟨by simpa [μ, B, volumeOn] using
    (volume_euclideanBall_ne_top c hR.le).lt_top⟩
  have hB : IsOpen B := isOpen_euclideanBall _ _
  have hD : IsOpenBoundedConvexDomain B := isOpenBoundedConvexDomain_euclideanBall c hR
  let ε := unitConvexApproxScale
  have hε (n : ℕ) : 0 < ε n := unitConvexApproxScale_pos n
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_unitConvexApproxScale_zero
  let F (n : ℕ) : H1Function B :=
    u.positivePartSubConst hD (ε n) - u.negativePartConstSub hD (-ε n)
  have hval (n : ℕ) (x : Vec d) :
      (F n).toFun x = max (u.toFun x - ε n) 0 - max (-ε n - u.toFun x) 0 := by
    dsimp only [F]
    rw [H1Function.sub_toFun, H1Function.positivePartSubConst_toFun,
      H1Function.negativePartConstSub_toFun]
  have hgrad (n : ℕ) (x : Vec d) (i : Fin d) :
      (F n).grad x i = if ε n < |u.toFun x| then u.grad x i else 0 := by
    dsimp only [F]
    rw [H1Function.sub_grad, H1Function.positivePartSubConst_grad,
      H1Function.negativePartConstSub_grad]
    simp only [Pi.sub_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hu : 0 ≤ u.toFun x
    · have hn : ¬ u.toFun x < -ε n := by linarith [hε n]
      rw [abs_of_nonneg hu, ite_eq_right hn]
      split <;> simp_all
    · have hp : ¬ ε n < u.toFun x := by linarith [hε n, not_le.mp hu]
      rw [abs_of_neg (not_le.mp hu), ite_eq_right hp]
      by_cases hn : u.toFun x < -ε n
      · have ht : ε n < -u.toFun x := by linarith
        simp [hn, ht]
      · have ht : ¬ ε n < -u.toFun x := by linarith
        simp [hn, ht]
  refine memH10_of_tendsto_H1 hB u F ?_ ?_ ?_
  · intro n
    let A : Set (Vec d) := {x | x ∈ B ∧ ε n ≤ |u.toFun x|}
    have hA := sublevel_support u.toFun hc hz (hε n)
    have hAc : IsCompact (closure A) :=
      (isCompact_euclideanClosedBall c hR.le).of_isClosed_subset isClosed_closure
        (hA.trans (euclideanBall_subset_euclideanClosedBall _ _))
    apply (F n).memH10_of_hasSupportedSmoothApproximation
    exact Ch4Infra.nonempty_supportedSmoothApproximation_of_compact hB (F n) hA hAc
      (fun x hx hn => by
        have hsmall : |u.toFun x| < ε n := lt_of_not_ge fun hh => hn (subset_closure ⟨hx, hh⟩)
        have h := abs_lt.mp hsmall
        rw [hval, max_eq_right (by linarith), max_eq_right (by linarith), sub_self])
  · have ht : Tendsto (fun n => eLpNorm ((F n).toFun - u.toFun) 2 μ) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated (by norm_num) (by norm_num)
        (fun n => (F n).memL2.aestronglyMeasurable) u.memL2 u.memL2 ?_ ?_
      · intro n
        filter_upwards with x
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hval]
        by_cases hp : ε n ≤ u.toFun x
        · rw [max_eq_left (sub_nonneg.mpr hp), max_eq_right (by linarith [hε n]),
            sub_zero, abs_of_nonneg (by linarith [hε n])]
          exact (sub_le_self _ (hε n).le).trans (le_abs_self _)
        · by_cases hn : u.toFun x ≤ -ε n
          · rw [max_eq_right (by linarith), max_eq_left (sub_nonneg.mpr hn),
              abs_of_nonpos (by linarith [hε n])]
            linarith [hε n, neg_le_abs (u.toFun x)]
          · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
            simpa only [abs_zero] using abs_nonneg (u.toFun x)
      · filter_upwards with x
        let g : ℝ → ℝ := fun t => max (u.toFun x - t) 0 - max (-t - u.toFun x) 0
        have hgc : Continuous g :=
          ((continuous_const.sub continuous_id).max continuous_const).sub
            ((continuous_id.neg.sub continuous_const).max continuous_const)
        have hg : g 0 = u.toFun x := by
          simp only [g, sub_zero, neg_zero, zero_sub]
          rcases le_total 0 (u.toFun x) with hu | hu
          · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu), sub_zero]
          · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu), zero_sub, neg_neg]
        have ht : Tendsto (fun n => g (ε n)) atTop (𝓝 (g 0)) :=
          hgc.continuousAt.tendsto.comp hε₀
        rw [hg] at ht
        exact ht.congr fun n => (hval n x).symm
    exact ht.congr fun n => eLpNorm_sub_swap (F n).toFun u.toFun
  · intro i
    have ht : Tendsto (fun n => eLpNorm
      ((fun x => (F n).grad x i) - fun x => u.grad x i) 2 μ) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated (by norm_num) (by norm_num)
        (fun n => ((F n).gradMemL2 i).aestronglyMeasurable) (u.gradMemL2 i) (u.gradMemL2 i) ?_ ?_
      · intro n
        filter_upwards with x
        rw [hgrad]
        split <;> simp
      · filter_upwards [u.grad_ae_zero_on_level_set hD 0] with x hx
        by_cases hu : u.toFun x = 0
        · have hgi : u.grad x i = 0 := congrFun (hx hu) i
          simpa only [hgrad, hgi, ite_self] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε₀.eventually_lt_const (abs_pos.mpr hu)] with n hn
          rw [hgrad, ite_eq_left hn]
    exact ht.congr fun n => eLpNorm_sub_swap (fun x => (F n).grad x i) (fun x => u.grad x i)

end

end IsotropicDrift.Foundations.NewtonGreen
