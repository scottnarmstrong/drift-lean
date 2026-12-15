/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenSolve
public import IsotropicDrift.Foundations.NewtonGreen.KernelEnergy
public import EllipticRegularity.Ch4.GreenDecay.Dirichlet
public import PDEFoundation.Monotonicity.ACF.WeightedWeakSub
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundaryBall
public import PDEFoundation.Measure.LpDominatedConvergence
public import PDEFoundation.Measure.LpPower
public import PDEFoundation.Euler.L2Limit

/-! # Green kernel energy for square-integrable compact loads

Section 16 of an earlier version. Approximate a bounded-support L² load
by bounded loads and pass from their explicit Green solutions to the
variational solution on each enclosing ball.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Restricting the source indicator in an integral restricts the integration region. -/
theorem setIntegral_indicator_mul {A B : Set (Vec d)}
    (hA : MeasurableSet A) (hAB : A ⊆ B) (f g : Vec d → ℝ) :
    (∫ x in B, A.indicator f x * g x) = ∫ x in A, f x * g x := by
  have heq : (fun x => A.indicator f x * g x) = A.indicator (fun x => f x * g x) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [heq, integral_indicator hA, Measure.restrict_restrict_of_subset hAB]

/-- Weak Poisson equation tested by a zero-boundary Sobolev function. -/
theorem integral_grad_pair_eq_load {B : Set (Vec d)} {f : Vec d → ℝ}
    {u : H10Function B} (hu : IsWeakDivergenceFormH10SolutionOn
      (fun _ => (1 : Mat d)) B u.toH1Function f 0) (v : H10Function B) :
    (∫ x in B, vecDot (u.toH1Function.grad x) (v.toH1Function.grad x)) =
      ∫ x in B, f x * v x := by
  have hzero (z : Vec d) : vecDot 0 z = 0 := by
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  simpa only [matVecMul_one_apply, Pi.zero_apply, hzero, integral_zero, sub_zero] using (hu v).2

private theorem energy_eq_kernelForm {c : Vec d} {R θ : ℝ}
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAS : A ⊆ euclideanBall c (θ * R))
    (hSB : euclideanBall c (θ * R) ⊆ euclideanBall c R) {f : Vec d → ℝ}
    {u : H10Function (euclideanBall c R)}
    (hu : IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
      u.toH1Function (A.indicator f) 0)
    (hv : u.toH1Function.toFun = ballGreenPotential c R θ (A.indicator f)) :
    (∫ x in euclideanBall c R, vecNormSq (u.toH1Function.grad x)) =
      kernelForm A (fun z => ballGreen c R z.1 z.2) f := by
  rw [show (fun x => vecNormSq (u.toH1Function.grad x)) =
      (fun x => vecDot (u.toH1Function.grad x) (u.toH1Function.grad x)) from rfl,
    integral_grad_pair_eq_load hu u, setIntegral_indicator_mul hA (hAS.trans hSB)]
  unfold kernelForm
  apply integral_congr_ae
  filter_upwards with x
  rw [hv]
  unfold ballGreenPotential
  have hi : (∫ y in euclideanBall c (θ * R), ballGreen c R x y * A.indicator f y) =
      ∫ y in A, f y * ballGreen c R x y := by
    simp_rw [mul_comm (ballGreen c R x _)]
    exact setIntegral_indicator_mul hA hAS f (ballGreen c R x)
  rw [hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

private def clipLoad (f : Vec d → ℝ) (n : ℕ) (x : Vec d) : ℝ :=
  max (-(n : ℝ)) (min (n : ℝ) (f x))

private theorem abs_clipLoad_le (f : Vec d → ℝ) (n : ℕ) (x : Vec d) :
    |clipLoad f n x| ≤ |f x| := by
  rw [clipLoad, abs_le]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine ⟨le_max_of_le_right (le_min ?_ (neg_abs_le _)), max_le ?_ ?_⟩
  · linarith [abs_nonneg (f x)]
  · linarith [abs_nonneg (f x)]
  · exact (min_le_right _ _).trans (le_abs_self _)

private theorem aesm_clipLoad {A : Set (Vec d)} {f : Vec d → ℝ}
    (hf : MemL2On A f) (n : ℕ) : AEStronglyMeasurable (clipLoad f n) (volumeOn A) :=
  (aemeasurable_const.max (aemeasurable_const.min hf.aemeasurable)).aestronglyMeasurable

private theorem memL2_clipLoad {A : Set (Vec d)} {f : Vec d → ℝ}
    (hf : MemL2On A f) (n : ℕ) : MemL2On A (clipLoad f n) :=
  hf.norm.mono' (aesm_clipLoad hf n) (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using abs_clipLoad_le f n x)

private theorem tendsto_clipLoad (f : Vec d → ℝ) (x : Vec d) :
    Tendsto (fun n => clipLoad f n x) atTop (𝓝 (f x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|f x|))] with n hn
  rw [clipLoad, min_eq_right ((le_abs_self _).trans hn), max_eq_right]
  linarith [neg_abs_le (f x)]

private theorem tendsto_eLpNorm_clipLoad {A : Set (Vec d)}
    [IsFiniteMeasure (volumeOn A)] {f : Vec d → ℝ} (hf : MemL2On A f) :
    Tendsto (fun n => eLpNorm (clipLoad f n - f) 2 (volumeOn A)) atTop (𝓝 0) :=
  tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated (by norm_num) (by norm_num)
    (aesm_clipLoad hf) hf hf (fun n => Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using abs_clipLoad_le f n x)
    (Eventually.of_forall (tendsto_clipLoad f))

private theorem exists_ballGreen_clipLoad (hd : 3 ≤ d) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) {A : Set (Vec d)}
    (hA : MeasurableSet A) [IsFiniteMeasure (volumeOn A)]
    (hAS : A ⊆ euclideanBall (0 : Vec d) (θ * R)) {f : Vec d → ℝ}
    (hf : MemL2On A f) (n : ℕ) :
    ∃ u : H10Function (euclideanBall (0 : Vec d) R),
      IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall (0 : Vec d) R)
        u.toH1Function (A.indicator (clipLoad f n)) 0 ∧
      (∫ x in euclideanBall (0 : Vec d) R, vecNormSq (u.toH1Function.grad x)) =
        kernelForm A (fun z => ballGreen 0 R z.1 z.2) (clipLoad f n) := by
  let S := euclideanBall (0 : Vec d) (θ * R)
  let g := clipLoad f n
  let F := A.indicator g
  have hwc (x : Vec d) : ‖g x‖ ≤ (n : ℝ) := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have hwLp : MemLp g (ENNReal.ofReal (2 * (d : ℝ))) (volumeOn A) :=
    MemLp.of_bound (aesm_clipLoad hf n) (n : ℝ) (Eventually.of_forall hwc)
  have hwS : MemLp F (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict S) :=
    ((memLp_indicator_iff_restrict hA).2 hwLp).mono_measure Measure.restrict_le_self
  have hsInd : S.indicator F = F := by
    funext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem (hAS hx)]
    · by_cases hy : x ∈ S
      · exact Set.indicator_of_mem hy F
      · rw [Set.indicator_of_notMem hy]
        exact (Set.indicator_of_notMem hx g).symm
  obtain ⟨u, hval, _, heq⟩ := exists_ballGreen_h10_solution hd hR hθ hθ' hwS
  rw [hsInd] at heq
  have hSB := (euclideanBall_subset_euclideanClosedBall (0 : Vec d) (θ * R)).trans
    (euclideanClosedBall_source_subset hR hθ hθ')
  exact ⟨u, heq, energy_eq_kernelForm hA hAS hSB heq hval⟩

private theorem exists_ballGreen_energy_approx (hd : 3 ≤ d) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) {A : Set (Vec d)}
    (hA : MeasurableSet A) (hAS : A ⊆ euclideanBall (0 : Vec d) (θ * R))
    {f : Vec d → ℝ} (hf : MemL2On A f) :
    ∃ (w : ℕ → Vec d → ℝ) (u : ℕ → H10Function (euclideanBall (0 : Vec d) R)),
      (∀ n, MemL2On A (w n)) ∧
      Tendsto (fun n => eLpNorm (w n - f) 2 (volumeOn A)) atTop (𝓝 0) ∧
      (∀ n, IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d))
        (euclideanBall (0 : Vec d) R) (u n).toH1Function (A.indicator (w n)) 0) ∧
      Tendsto (fun n => ∫ x in euclideanBall (0 : Vec d) R, vecNormSq ((u n).toH1Function.grad x))
        atTop (𝓝 (kernelForm A (fun z => ballGreen 0 R z.1 z.2) f)) := by
  let : IsFiniteMeasure (volumeOn A) := ⟨by
    change volume.restrict A univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono hAS).trans_lt (volume_euclideanBall_ne_top _
      (mul_nonneg hθ.le hR.le)).lt_top⟩
  choose u hu hE using exists_ballGreen_clipLoad hd hR hθ hθ' hA hAS hf
  obtain ⟨M, hM⟩ := ballGreen_column_mass hd hR hθ hθ' hAS
  have hkt := tendsto_kernelForm_of_dominated hA (measurable_ballGreen (0 : Vec d) R)
    (ballGreen_comm 0 R) hM hf (aesm_clipLoad hf) (abs_clipLoad_le f) (tendsto_clipLoad f)
  exact ⟨clipLoad f, u, memL2_clipLoad hf, tendsto_eLpNorm_clipLoad hf, hu,
    hkt.congr fun n => (hE n).symm⟩

private theorem eventually_eLpNorm_h10_le (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {A : Set (Vec d)} (hAB : A ⊆ euclideanBall (0 : Vec d) R)
    (u : ℕ → H10Function (euclideanBall (0 : Vec d) R)) {b : ℝ}
    (hEt : Tendsto (fun n => ∫ x in euclideanBall (0 : Vec d) R,
      vecNormSq ((u n).toH1Function.grad x)) atTop (𝓝 b)) :
    ∀ᶠ n in atTop, (eLpNorm (u n).toH1Function.toFun 2 (volumeOn A)).toReal ≤
      2 * R * Real.sqrt (max b 0 + 1) := by
  let E := fun n => ∫ x in euclideanBall (0 : Vec d) R, vecNormSq ((u n).toH1Function.grad x)
  have hb : ∀ᶠ n in atTop, E n ≤ max b 0 + 1 :=
    (hEt.eventually_lt_const (show b < max b 0 + 1 by linarith [le_max_left b 0])).mono
    fun _ h => h.le
  filter_upwards [hb] with n hn
  let un := (u n).toH1Function
  have hmem : MemL2On A un.toFun := un.memL2.mono_measure (Measure.restrict_mono_set volume hAB)
  have hnorm := toReal_eLpNorm_two_sq_eq_integral_sq hmem
  have hP := h10_setIntegral_sq_le_four_mul_radius_sq_setIntegral_vecNormSq_grad_on_euclideanBall
    hd hR (u n)
  have hmon := integral_mono_measure (Measure.restrict_mono_set volume hAB)
    (Eventually.of_forall fun x => sq_nonneg (un.toFun x)) (un.memL2.integrable_sq)
  have hP' : (eLpNorm un.toFun 2 (volumeOn A)).toReal ^ 2 ≤ (2 * R) ^ 2 * (max b 0 + 1) :=
    hnorm.le.trans (hmon.trans (hP.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg _))))
  have hs := Real.sq_sqrt (show 0 ≤ max b 0 + 1 by positivity)
  have ht : (2 * R * Real.sqrt (max b 0 + 1)) ^ 2 = (2 * R) ^ 2 * (max b 0 + 1) := by
    rw [mul_pow, hs]
  rw [← ht] at hP'
  exact le_of_sq_le_sq hP' (by positivity)

private theorem tendsto_error_pair {R : ℝ} {A : Set (Vec d)}
    (hAB : A ⊆ euclideanBall (0 : Vec d) R)
    (u : ℕ → H10Function (euclideanBall (0 : Vec d) R)) {f : Vec d → ℝ}
    {w : ℕ → Vec d → ℝ} (hf : MemL2On A f) (hw₂ : ∀ n, MemL2On A (w n))
    (hwLp : Tendsto (fun n => eLpNorm (w n - f) 2 (volumeOn A)) atTop (𝓝 0))
    {C : ℝ} (huBound : ∀ᶠ n in atTop,
      (eLpNorm (u n).toH1Function.toFun 2 (volumeOn A)).toReal ≤ C) :
    Tendsto (fun n => ∫ x in A, (w n x - f x) * (u n) x) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (f := fun n => ∫ x in A, (w n x - f x) * (u n) x)
    (a := fun n => (eLpNorm (w n - f) 2 (volumeOn A)).toReal * C)
  · filter_upwards [huBound] with n hn
    have hm := (u n).toH1Function.memL2.mono_measure (Measure.restrict_mono_set volume hAB)
    rw [Real.norm_eq_abs]
    exact (abs_integral_mul_le_eLpNorm_two ((hw₂ n).sub hf) hm).trans
      (mul_le_mul_of_nonneg_left hn ENNReal.toReal_nonneg)
  · simpa only [ENNReal.toReal_zero, zero_mul, Function.comp_def] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hwLp).mul_const C

/-- The centered ball's Green quadratic form equals the energy of its
variational solution for an L² load carried by a strictly interior region. -/
theorem exists_dirichlet_energy_eq_ballGreenForm (hd : 3 ≤ d) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) {A : Set (Vec d)}
    (hA : MeasurableSet A) (hAS : A ⊆ euclideanBall (0 : Vec d) (θ * R))
    {f : Vec d → ℝ} (hf : MemL2On A f) :
    ∃ v : H10Function (euclideanBall (0 : Vec d) R),
      IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall (0 : Vec d) R)
        v.toH1Function (A.indicator f) 0 ∧
      (∫ x in euclideanBall (0 : Vec d) R, vecNormSq (v.toH1Function.grad x)) =
        kernelForm A (fun z => ballGreen 0 R z.1 z.2) f := by
  let B := euclideanBall (0 : Vec d) R
  let S := euclideanBall (0 : Vec d) (θ * R)
  have hSB : S ⊆ B := (euclideanBall_subset_euclideanClosedBall _ _).trans
    (euclideanClosedBall_source_subset hR hθ hθ')
  have hAB := hAS.trans hSB
  have hL : MemL2On B (A.indicator f) :=
    ((memLp_indicator_iff_restrict hA).2 hf).mono_measure Measure.restrict_le_self
  obtain ⟨v, hv⟩ := Ch4GreenDecay.exists_dirichlet_solution (by omega : 0 < d) (Λ := 1)
    hR (b := fun _ => (1 : Mat d)) (fun _ _ => aemeasurable_const)
    (fun _ _ => isEllipticMatrix_one) (F := 0) hL (fun _ => MemLp.zero)
  refine ⟨v, hv, ?_⟩
  obtain ⟨w, u, hw₂, hwLp, hu, hEt⟩ := exists_ballGreen_energy_approx hd hR hθ hθ' hA hAS hf
  let E : ℕ → ℝ := fun n => ∫ x in B, vecNormSq ((u n).toH1Function.grad x)
  have herror := tendsto_error_pair hAB u hf hw₂ hwLp
    (eventually_eLpNorm_h10_le (by omega : 0 < d) hR hAB u hEt)
  have hvA : MemL2On A v.toH1Function.toFun :=
    v.toH1Function.memL2.mono_measure (Measure.restrict_mono_set volume hAB)
  have hvpair := tendsto_setIntegral_mul_of_tendsto_eLpNorm hvA hw₂ hf hwLp
  have halg (n : ℕ) : E n = (∫ x in A, (w n x - f x) * (u n) x) +
      ∫ x in A, v x * w n x := by
    have he₁ := integral_grad_pair_eq_load (hu n) (u n)
    have he₂ := integral_grad_pair_eq_load hv (u n)
    have he₃ := integral_grad_pair_eq_load (hu n) v
    rw [setIntegral_indicator_mul hA hAB] at he₁ he₂ he₃
    have he₄ : (∫ x in A, f x * (u n) x) = ∫ x in A, v x * w n x := by
      rw [← he₂, ← integral_congr_ae (Eventually.of_forall fun x =>
        vecDot_comm ((u n).toH1Function.grad x) (v.toH1Function.grad x)), he₃]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    have hm := (u n).toH1Function.memL2.mono_measure (Measure.restrict_mono_set volume hAB)
    change E n = _
    change E n = _ at he₁
    simp_rw [sub_mul]
    rw [integral_sub (integrableOn_mul_of_memL2On (hw₂ n) hm)
      (integrableOn_mul_of_memL2On hf hm), he₄, sub_add_cancel, he₁]
  have hvE := integral_grad_pair_eq_load hv v
  rw [setIntegral_indicator_mul hA hAB] at hvE
  have hfin := tendsto_nhds_unique hEt
    ((herror.add hvpair).congr fun n => (halg n).symm)
  rw [zero_add] at hfin
  calc
    _ = ∫ x in A, f x * v x := hvE
    _ = ∫ x in A, v x * f x := integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    _ = _ := hfin.symm

/-- Completing the energy square bounds the quadratic dual functional by the
energy of the Dirichlet solution. -/
theorem dirichlet_objective_le_energy {B : Set (Vec d)} {f : Vec d → ℝ}
    {u : H10Function B} (hu : IsWeakDivergenceFormH10SolutionOn
      (fun _ => (1 : Mat d)) B u.toH1Function f 0) (v : H10Function B) :
    2 * (∫ x in B, f x * v x) - (∫ x in B, vecNormSq (v.toH1Function.grad x)) ≤
      ∫ x in B, vecNormSq (u.toH1Function.grad x) := by
  let U := u.toH1Function.grad
  let V := v.toH1Function.grad
  have hu₂ := u.toH1Function.gradMemL2
  have hv₂ := v.toH1Function.gradMemL2
  have hUV : IntegrableOn (fun x => vecDot (U x) (V x)) B :=
    integrableOn_vecDot_of_memVectorL2On hu₂ hv₂
  have hU₂ : IntegrableOn (fun x => vecNormSq (U x)) B :=
    integrableOn_vecDot_of_memVectorL2On hu₂ hu₂
  have hV₂ : IntegrableOn (fun x => vecNormSq (V x)) B :=
    integrableOn_vecDot_of_memVectorL2On hv₂ hv₂
  have hpoint (a b : Vec d) : 2 * vecDot a b ≤ vecNormSq a + vecNormSq b := by
    simp only [vecNormSq, vecDot]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (a i - b i)]
  have h : (∫ x in B, 2 * vecDot (U x) (V x)) ≤
      ∫ x in B, vecNormSq (U x) + vecNormSq (V x) :=
    integral_mono (hUV.const_mul 2) (hU₂.add hV₂) (fun x => hpoint (U x) (V x))
  rw [integral_const_mul, integral_add hU₂ hV₂] at h
  rw [← integral_grad_pair_eq_load hu v]
  change 2 * (∫ x in B, vecDot (U x) (V x)) - (∫ x in B, vecNormSq (V x)) ≤ _
  linarith

end

end IsotropicDrift.Foundations.NewtonGreen
