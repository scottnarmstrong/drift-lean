/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.KernelEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Convergence of ball Green energies to Newtonian energy

Section 16 of an earlier version. On a fixed bounded source region the
Kelvin correction disappears as the solve ball exhausts the whole space.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE MeasureTheory Set Filter Topology

noncomputable section

variable {d : ℕ}

/-- The form of the Laplace fundamental solution on a scalar load. -/
def newtonEnergy (A : Set (Vec d)) (f : Vec d → ℝ) : ℝ :=
  kernelForm A (fun z => fundamental (z.1 - z.2)) f

/-- The Newton integrand on a square-integrable load of finite-volume support
is absolutely integrable on the product region. -/
theorem integrable_newtonEnergy (hd : 3 ≤ d) {A : Set (Vec d)}
    (hA : MeasurableSet A) (hV : volume A ≠ ⊤) {f : Vec d → ℝ} (hf : MemL2On A f) :
    Integrable (fun z : Vec d × Vec d => fundamental (z.1 - z.2) * f z.1 * f z.2)
      ((volume.restrict A).prod (volume.restrict A)) := by
  obtain ⟨M, hM⟩ := fundamental_column_mass hd hV
  apply integrable_kernelForm hA (measurable_fundamental.comp (measurable_fst.sub measurable_snd))
    (M := M) ?_ hM hf
  intro x y
  change fundamental (x - y) = fundamental (y - x)
  rw [← neg_sub y x, fundamental_neg]

/-- Along any exhausting sequence containing twice the source radius, the ball
Green forms converge to the free-space Newton form. -/
theorem tendsto_ballGreenForm_atTop (hd : 3 ≤ d) {c : Vec d} {a : ℝ} (ha : 0 < a)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hsub : A ⊆ euclideanBall c a)
    {f : Vec d → ℝ} (hf : MemL2On A f) {R : ℕ → ℝ}
    (hR : ∀ n, max 1 (2 * a) ≤ R n) (hRt : Tendsto R atTop atTop) :
    Tendsto (fun n => kernelForm A (fun z => ballGreen c (R n) z.1 z.2) f) atTop
      (𝓝 (newtonEnergy A f)) := by
  let μ := volume.restrict A
  have hV : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_euclideanBall_ne_top c ha.le) (measure_mono hsub)
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hV.lt_top⟩
  have hf₁ : Integrable f μ := hf.integrable (by norm_num)
  have hpos (n : ℕ) : 0 < R n := one_pos.trans_le ((le_max_left _ _).trans (hR n))
  have hhalf (n : ℕ) : A ⊆ euclideanBall c ((1 / 2 : ℝ) * R n) := by
    apply hsub.trans
    intro x hx
    have hr : a ≤ (1 / 2 : ℝ) * R n := by linarith [(le_max_right 1 (2 * a)).trans (hR n)]
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) (hpos n))).2
      (((mem_euclideanBall_iff_vecEuclideanNorm_lt ha).1 hx).trans_le hr)
  have hclosed (n : ℕ) : A ⊆ euclideanClosedBall c (R n) :=
    (hhalf n).trans ((euclideanBall_subset_euclideanClosedBall _ _).trans
      ((euclideanClosedBall_source_subset (hpos n) (by norm_num) (by norm_num)).trans
        (euclideanBall_subset_euclideanClosedBall _ _)))
  obtain ⟨C, hC, hbound⟩ := norm_iteratedFDeriv_ballGreenImage_le d 0
    (θ := 1 / 2) (by norm_num) (by norm_num)
  have hI (n : ℕ) (x y : Vec d) (hx : x ∈ A) (hy : y ∈ A) :
      |ballGreenImage c (R n) x y| ≤ C * (R n) ^ (2 - (d : ℝ)) := by
    have h := hbound c x y (hpos n) (hclosed n hx)
      (euclideanBall_subset_euclideanClosedBall _ _ (hhalf n hy))
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] using h
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (2 : ℝ) - d < 0 := by linarith
  have hpow : Tendsto (fun n => R n ^ (2 - (d : ℝ))) atTop (𝓝 0) := by
    have hd₂ : 0 < (d : ℝ) - 2 := by linarith
    simpa only [neg_sub, Function.comp_def] using (tendsto_rpow_neg_atTop hd₂).comp hRt
  let J (n : ℕ) (z : Vec d × Vec d) := ballGreen c (R n) z.1 z.2 * f z.1 * f z.2
  let F (z : Vec d × Vec d) := fundamental (z.1 - z.2) * f z.1 * f z.2
  have hF : Integrable F (μ.prod μ) := integrable_newtonEnergy hd hA hV hf
  have hJ (n : ℕ) : Integrable (J n) (μ.prod μ) := by
    obtain ⟨M, hM⟩ := ballGreen_column_mass hd (hpos n) (by norm_num) (by norm_num) (hhalf n)
    exact integrable_kernelForm hA (measurable_ballGreen c (R n)) (ballGreen_comm c (R n)) hM hf
  have hmem : ∀ᵐ z ∂μ.prod μ, z.1 ∈ A ∧ z.2 ∈ A := by
    have h := ae_restrict_mem (μ := volume) hA
    exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  let G (z : Vec d × Vec d) := |F z| + C * (|f z.1| * |f z.2|)
  have hG : Integrable G (μ.prod μ) := hF.abs.add ((hf₁.abs.mul_prod hf₁.abs).const_mul C)
  have ht : Tendsto (fun n => ∫ z, J n z ∂μ.prod μ) atTop (𝓝 (∫ z, F z ∂μ.prod μ)) := by
    refine tendsto_integral_of_dominated_convergence G (fun n => (hJ n).aestronglyMeasurable)
      hG ?_ ?_
    · intro n
      filter_upwards [hmem] with z hz
      have hP : (R n) ^ (2 - (d : ℝ)) ≤ 1 := by
        rw [← Real.one_rpow (2 - (d : ℝ))]
        exact Real.rpow_le_rpow_of_nonpos one_pos ((le_max_left _ _).trans (hR n)) hs.le
      have hi := (hI n z.1 z.2 hz.1 hz.2).trans (mul_le_of_le_one_right hC hP)
      have hdecomp : J n z = F z - ballGreenImage c (R n) z.1 z.2 * f z.1 * f z.2 := by
        dsimp [J, F, ballGreen]
        ring
      rw [hdecomp, Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hi (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · filter_upwards [hmem] with z hz
      have hIm : Tendsto (fun n => ballGreenImage c (R n) z.1 z.2) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n => C * R n ^ (2 - (d : ℝ))) (fun n => ?_) ?_
        · simpa only [Real.norm_eq_abs] using hI n z.1 z.2 hz.1 hz.2
        · simpa only [mul_zero] using hpow.const_mul C
      have h₀ : Tendsto (fun _ : ℕ => fundamental (z.1 - z.2)) atTop
          (𝓝 (fundamental (z.1 - z.2))) := tendsto_const_nhds
      have h₁ : Tendsto (fun _ : ℕ => f z.1) atTop (𝓝 (f z.1)) := tendsto_const_nhds
      have h₂ : Tendsto (fun _ : ℕ => f z.2) atTop (𝓝 (f z.2)) := tendsto_const_nhds
      simpa only [sub_zero, ballGreen, J, F] using (((h₀.sub hIm).mul h₁).mul h₂)
  rw [integral_prod _ hF] at ht
  exact ht.congr fun n => integral_prod _ (hJ n)

end

end IsotropicDrift.Foundations.NewtonGreen
