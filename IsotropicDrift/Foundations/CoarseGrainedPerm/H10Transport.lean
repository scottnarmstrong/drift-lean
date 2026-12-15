/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Linear
public import PDEFoundation.Sobolev.H1.ZeroBoundary

/-!
# Transport of `H¹₀` under a linear change of variables

For an invertible continuous linear map `e` of `Vec d`, the pull-forward
`u ↦ u ∘ e⁻¹` of `PDE.H1Function.compLinearEquiv` sends `H¹₀(U)` to `H¹₀(e '' U)`:
the supported smooth approximants are composed with `e⁻¹`, and the `L²` convergence of
their values and gradients follows from the exact Jacobian of `e`.
-/

@[expose] public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Filter
open scoped ENNReal Topology

variable {d : ℕ}

private theorem eLpNorm_comp_symm_eq (e : Vec d ≃L[ℝ] Vec d) (U : Set (Vec d)) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : Vec d → ℝ,
      eLpNorm (fun x => f (e.symm x)) 2 (volumeOn (e '' U)) = c * eLpNorm f 2 (volumeOn U) := by
  set k : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| with hk
  have hdet : (LinearMap.det e.toLinearMap) ≠ 0 := isUnit_iff_ne_zero.mp e.toLinearEquiv.isUnit_det'
  have hk0 : k ≠ 0 := by
    rw [hk]
    exact (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hdet))).ne'
  have hkt : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ∀ m : ℝ≥0∞, m ≠ 0 → m ≠ ⊤ → (∀ f : Vec d → ℝ,
      m * eLpNorm (fun x => f (e.symm x)) 2 (volumeOn (e '' U)) = eLpNorm f 2 (volumeOn U)) →
      ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : Vec d → ℝ,
        eLpNorm (fun x => f (e.symm x)) 2 (volumeOn (e '' U)) = c * eLpNorm f 2 (volumeOn U) := by
    intro m hm0 hmt h
    refine ⟨m⁻¹, ENNReal.inv_ne_top.2 hm0, fun f => ?_⟩
    rw [← h f, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hmt, one_mul]
  refine key (k ^ (1 / (2 : ℝ≥0∞).toReal)) ?_ ?_ fun f => ?_
  · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hk0) hkt).ne'
  · exact ENNReal.rpow_ne_top_of_nonneg (by simp) hkt
  have h1 : eLpNorm (fun x => f (e.symm x)) 2 (Measure.map e (volumeOn U)) =
      eLpNorm f 2 (volumeOn U) := by
    have := e.toHomeomorph.measurableEmbedding.eLpNorm_map_measure (p := 2)
      (g := fun x => f (e.symm x)) (μ := volumeOn U)
    simpa [Function.comp_def] using this
  rw [map_linearEquiv_volumeOn, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by simp) (by simp)] at h1
  simpa [hk] using h1

private theorem tendsto_comp_symm {e : Vec d ≃L[ℝ] Vec d} {U : Set (Vec d)} {f : ℕ → Vec d → ℝ}
    (h : Tendsto (fun n => eLpNorm (f n) 2 (volumeOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n (e.symm x)) 2 (volumeOn (e '' U))) atTop (𝓝 0) := by
  obtain ⟨c, hc, hn⟩ := eLpNorm_comp_symm_eq e U
  simp_rw [hn]
  simpa using ENNReal.Tendsto.const_mul h (Or.inr hc)

private theorem fderiv_approx_comp (e : Vec d ≃L[ℝ] Vec d) {f : Vec d → ℝ}
    (x : Vec d) (i : Fin d) :
    fderiv ℝ (fun y => f (e.symm y)) x (basisVec i) =
      ∑ j, (fderiv ℝ f (e.symm x) (basisVec j)) * e.symm (basisVec i) j := by
  have h : fderiv ℝ (fun y => f (e.symm y)) x = (fderiv ℝ f (e.symm x)).comp (e.symm : Vec d →L[ℝ] Vec d) :=
    (e.symm.comp_right_fderiv (f := f) (x := x))
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_eq_vecDot_basisValues]
  rfl

/-- Linear change of variables on `H¹₀`: the pull-forward `u ∘ e⁻¹`, with approximants
`approx n ∘ e⁻¹`. -/
noncomputable def h10CompLinearEquiv {U : Set (Vec d)} (e : Vec d ≃L[ℝ] Vec d)
    (u : H10Function U) : H10Function (e '' U) where
  toH1Function := u.toH1Function.compLinearEquiv e
  approx := fun n x => u.approx n (e.symm x)
  approx_smooth := fun n => (u.approx_smooth n).comp e.symm.contDiff
  approx_hasCompactSupport := fun n => by
    show HasCompactSupport (u.approx n ∘ e.symm.toHomeomorph)
    exact (u.approx_hasCompactSupport n).comp_homeomorph e.symm.toHomeomorph
  approx_support_subset := fun n x hx => by
    have hx' : e.symm x ∈ tsupport (u.approx n) := by
      rw [show (fun y => u.approx n (e.symm y)) = u.approx n ∘ e.symm.toHomeomorph by rfl,
        tsupport_comp_eq_preimage (u.approx n) e.symm.toHomeomorph] at hx
      exact hx
    exact ⟨e.symm x, u.approx_support_subset n hx', by simp⟩
  tendsto_approx := by
    have := tendsto_comp_symm (e := e) (U := U) u.tendsto_approx
    simpa [H1Function.compLinearEquiv_apply] using this
  tendsto_approx_grad := fun i => by
    set z : Vec d := e.symm (basisVec i) with hz
    let D : Fin d → ℕ → Vec d → ℝ := fun j n y =>
      fderiv ℝ (u.approx n) y (basisVec j) - u.toH1Function.grad y j
    have hD : ∀ j, Tendsto (fun n => eLpNorm (fun x => D j n (e.symm x)) 2 (volumeOn (e '' U)))
        atTop (𝓝 0) := fun j => tendsto_comp_symm (e := e) (f := D j) (u.tendsto_approx_grad j)
    have heq : ∀ n, (fun x => fderiv ℝ (fun y => u.approx n (e.symm y)) x (basisVec i) -
        (u.toH1Function.compLinearEquiv e).grad x i) =
        ∑ j, z j • (fun x => D j n (e.symm x)) := by
      intro n
      funext x
      rw [fderiv_approx_comp e x i]
      simp only [H1Function.compLinearEquiv_grad_apply, Finset.sum_apply, Pi.smul_apply, D,
        smul_eq_mul, vecDot, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hbound : ∀ n, eLpNorm (fun x => fderiv ℝ (fun y => u.approx n (e.symm y)) x (basisVec i) -
        (u.toH1Function.compLinearEquiv e).grad x i) 2 (volumeOn (e '' U)) ≤
        ∑ j, ‖z j‖ₑ * eLpNorm (fun x => D j n (e.symm x)) 2 (volumeOn (e '' U)) := by
      intro n
      rw [heq n]
      refine (eLpNorm_sum_le (by simp)).trans (Finset.sum_le_sum fun j _ => ?_)
      exact eLpNorm_const_smul_le
    have hsum : Tendsto (fun n => ∑ j, ‖z j‖ₑ *
        eLpNorm (fun x => D j n (e.symm x)) 2 (volumeOn (e '' U))) atTop (𝓝 0) := by
      have := tendsto_finsetSum Finset.univ fun j _ =>
        ENNReal.Tendsto.const_mul (hD j) (Or.inr (by simp : ‖z j‖ₑ ≠ ⊤))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) hbound

@[simp] theorem h10CompLinearEquiv_toH1Function {U : Set (Vec d)} (e : Vec d ≃L[ℝ] Vec d)
    (u : H10Function U) :
    (h10CompLinearEquiv e u).toH1Function = u.toH1Function.compLinearEquiv e := rfl

@[simp] theorem h10CompLinearEquiv_grad {U : Set (Vec d)} (e : Vec d ≃L[ℝ] Vec d)
    (u : H10Function U) (x : Vec d) (i : Fin d) :
    (h10CompLinearEquiv e u).grad x i =
      vecDot (u.grad (e.symm x)) (e.symm (basisVec i)) := rfl

end IsotropicDrift.Foundations
