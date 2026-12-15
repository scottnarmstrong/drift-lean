/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.RawOperators
public import IsotropicDrift.Frozen.Defs.EBall
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import IsotropicDrift.Foundations.HarnackCore.BallTools
import PDEFoundation.Sobolev.Ch4.Compact

/-! # Local support of flattened tests

The partition formula preserves constants on a ball whose points and
meeting sampling balls lie in the same plateau. A compact test grows
in support by at most the maximum diameter of a sampling ball.
-/

public section

open PDE Filter MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Flattening.SamplingFamily

open IsotropicDrift.GoodLambda
open IsotropicDrift.Foundations.HarnackCore

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ} [Fintype ι]
variable (A : SamplingFamily d ι Ω C₁)

private theorem weight_eq_zero_off_ball {i : ι} {y : Vec d} (hy : y ∉ A.ball i) :
    A.weight i y = 0 :=
  A.weight_eq_zero_of_cutoff_eq_zero (A.cutoff_eq_zero_of_not_mem_ball hy)

/-- Flattening preserves a value at a point if the original value and the
averages on all sampling balls containing that point have that value. -/
theorem flat_eq_of_average_eq {v : Vec d → ℝ} {y : Vec d} {c : ℝ}
    (hy : v y = c) (havg : ∀ i, y ∈ A.ball i → integralAverage (A.ball i) v = c) :
    A.flat v y = c := by
  classical
  have he : ∀ i, A.weight i y * integralAverage (A.ball i) v = A.weight i y * c := by
    intro i
    by_cases h : y ∈ A.ball i
    · rw [havg i h]
    · rw [A.weight_eq_zero_off_ball h, zero_mul, zero_mul]
  simp only [flat, hy, he, ← Finset.sum_mul, ← add_mul, A.pi_add_sum_weight, one_mul]

/-- Gradients agree off the union of sampling balls. -/
theorem flatH1_grad_eq_of_notMem_union (hΩ : IsOpen Ω) (v : H1Function Ω)
    {y : Vec d} (hy : y ∉ ⋃ i, A.ball i) : (A.flatH1 hΩ v).grad y = v.grad y := by
  have hnot (i : ι) : y ∉ A.ball i := fun hi => hy (mem_iUnion.mpr ⟨i, hi⟩)
  have hπ : A.pi y = 1 := by
    rw [pi]
    simp only [fun i => A.cutoff_eq_zero_of_not_mem_ball (hnot i), sub_zero, Finset.prod_const_one]
  rw [A.flatH1_grad hΩ v, hπ, one_smul]
  have hzero (i : ι) : classicalGradient (A.weight i) y = 0 := by
    ext j
    rw [classicalGradient_apply,
      fderiv_of_notMem_tsupport ℝ (fun h => hnot i (A.support_subset i (A.weight_tsupport_subset i h)))]
    rfl
  simp only [hzero, smul_zero, Finset.sum_const_zero, add_zero]

/-- The weak gradient vanishes almost everywhere on the cores. -/
theorem ae_flatH1_grad_eq_zero_on_coreUnion (hd : 0 < d) (hΩ : IsOpen Ω) (v : H1Function Ω) :
    ∀ᵐ y ∂volumeOn Ω, y ∈ A.coreUnion → (A.flatH1 hΩ v).grad y = 0 := by
  filter_upwards [A.gradientOperator_eq_flatH1_grad hd hΩ v,
    ae_restrict_of_ae (A.ae_gradientOperator_eq_zero_on_cores v.grad)] with y hy hcore hc
  exact hy.symm.trans (hcore hc)

omit [Fintype ι] in
private theorem ball_dist_lt (i : ι) {x y : Vec d} (hx : x ∈ A.ball i) (hy : y ∈ A.ball i) :
    vecEuclideanNorm (x - y) < 2 * A.radius i := by
  have hx' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (A.radius_pos i)).mp hx
  have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (A.radius_pos i)).mp hy
  have h := norm_sub_triangle x (A.center i) y
  rw [vecEuclideanNorm_sub_comm (A.center i) y] at h
  linarith only [hx', hy', h]

/-- A plateau of the original function persists after shrinking its radius
by an upper bound on the sampling diameters. -/
theorem flat_eqOn_ball_of_eqOn_ball {v : Vec d → ℝ} {x : Vec d} {r R : ℝ} {c : ℝ}
    (hR : ∀ i, r + 2 * A.radius i ≤ R) (hr : r ≤ R)
    (hv : EqOn v (fun _ => c) (eBall x R)) :
    EqOn (A.flat v) (fun _ => c) (eBall x r) := by
  intro y hy
  apply A.flat_eq_of_average_eq (hv (eBall_mono_radius x hr hy))
  intro i hi
  have hL : A.ball i ⊆ eBall x R := by
    intro z hz
    have h := norm_sub_triangle z y x
    have hzy := A.ball_dist_lt i hz hi
    change vecEuclideanNorm (y - x) < r at hy
    change vecEuclideanNorm (z - x) < R
    linarith only [h, hzy, hy, hR i]
  unfold integralAverage
  have hmeas : MeasurableSet (A.ball i) := measurableSet_euclideanBall _ _
  rw [setIntegral_congr_fun hmeas (fun z hz => hv (hL hz)),
    setIntegral_const, smul_eq_mul, measureReal_def]
  have hvol : 0 < (volume (A.ball i)).toReal :=
    volume_euclideanBall_toReal_pos (A.center i) (A.radius_pos i)
  rw [← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul]

/-- A function vanishing off a ball still vanishes outside that ball
enlarged by an upper bound on the sampling diameters. -/
theorem flat_eq_zero_off_ball {v : Vec d → ℝ} {x : Vec d} {r R : ℝ}
    (hR : ∀ i, r + 2 * A.radius i ≤ R) (hr : r ≤ R)
    (hv : ∀ y ∉ eBall x r, v y = 0) :
    ∀ y ∉ eBall x R, A.flat v y = 0 := by
  intro y hy
  apply A.flat_eq_of_average_eq (hv y fun h => hy (eBall_mono_radius x hr h))
  intro i hi
  have hzero : ∀ z ∈ A.ball i, v z = 0 := by
    intro z hz
    apply hv
    intro hz'
    have h := norm_sub_triangle y z x
    have hyz := A.ball_dist_lt i hi hz
    apply hy
    change vecEuclideanNorm (z - x) < r at hz'
    change vecEuclideanNorm (y - x) < R
    linarith only [h, hyz, hz', hR i]
  unfold integralAverage
  have hmeas : MeasurableSet (A.ball i) := measurableSet_euclideanBall _ _
  rw [setIntegral_congr_fun hmeas hzero, integral_zero, mul_zero]

/-- A compactly supported flattening can be used as a zero-trace test on
the ambient ball, keeping the weak gradient of the flattened function. -/
theorem exists_flatH10_on_ball {x : Vec d} {r R T : ℝ} (hΩ : Ω = eBall x T)
    (hR : 0 < R) (hRT : R < T) (hrR : r ≤ R)
    (hdiam : ∀ i, r + 2 * A.radius i ≤ R)
    (v : H1Function Ω) (hv : ∀ y ∉ eBall x r, v y = 0) :
    ∃ f : H10Function Ω, ∃ h : IsOpen Ω,
      f.toH1Function = A.flatH1 h v ∧ ∀ y ∉ eBall x R, f y = 0 := by
  have hT : 0 < T := hR.trans hRT
  have hΩopen : IsOpen Ω := hΩ ▸ isOpen_eBall x hT
  let f := A.flatH1 hΩopen v
  have hzero (y : Vec d) (hy : y ∉ eBall x R) : f y = 0 := by
    rw [A.flatH1_apply]
    exact A.flat_eq_zero_off_ball hdiam hrR hv y hy
  have hK : IsCompact (closure (eBall x R)) := eBall_closure_compact x hR
  have hsub : closure (eBall x R) ⊆ Ω := hΩ ▸ eBall_closure_subset x hR hRT
  exact ⟨PDE.Ch4Infra.toH10OfCompact hΩopen f hsub hK (fun y _ hy =>
    hzero y (fun h => hy (subset_closure h))), hΩopen, rfl, hzero⟩

end IsotropicDrift.Foundations.Flattening.SamplingFamily

end
