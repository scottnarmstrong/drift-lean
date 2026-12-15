/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.ChainRule
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import PDEFoundation.Sobolev.Ch4.Compact
import PDEFoundation.Sobolev.H1.ZeroBoundaryLimit
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Lipschitz composition in Sobolev spaces

Including the Lipschitz primitives in
Section 13 of an earlier version and Section 16 of an earlier version.
The continuous approximations of the outer derivative use both Lebesgue
measure and the distribution of the Sobolev function. This allows passage
to the chain rule even when the distribution charges nondifferentiability
points of the outer map.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open Filter MeasureTheory
open scoped ENNReal NNReal Topology Interval
open PDE

private theorem exists_continuous_ae_tendsto_of_bounded {ν : Measure ℝ} [IsFiniteMeasure ν]
    {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : 0 ≤ K)
    (hgK : ∀ t, ‖g t‖ ≤ K) :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n t, ‖f n t‖ ≤ K) ∧
      ∀ᵐ t ∂ν, Tendsto (fun n => f n t) atTop (𝓝 (g t)) := by
  have hmem : MemLp g 1 ν :=
    (memLp_const K).mono hg.aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa only [Real.norm_of_nonneg hK] using hgK t)
  have hex (n : ℕ) := hmem.exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (pow_ne_zero n (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0))
  choose f hf _ using hex
  have hnorm : Tendsto (fun n => eLpNorm ((f n : ℝ → ℝ) - g) 1 ν) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num)) (fun _ => bot_le) ?_
    intro n
    change eLpNorm ((f n : ℝ → ℝ) - g) 1 ν ≤ (1 / 2 : ℝ≥0∞) ^ n
    rw [← eLpNorm_neg, neg_sub]
    exact hf n
  obtain ⟨σ, _, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hnorm).exists_seq_tendsto_ae
  let clamp (t : ℝ) := max (-K) (min K t)
  have hclamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  refine ⟨fun n t => clamp (f (σ n) t), fun n => hclamp.comp (f (σ n)).continuous, ?_, ?_⟩
  · intro n t
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hae] with t ht
    have hgt := abs_le.mp (by simpa only [Real.norm_eq_abs] using hgK t)
    have hfix : clamp (g t) = g t := by simp [clamp, hgt.1, hgt.2]
    simpa only [Function.comp_def, hfix] using (hclamp.tendsto (g t)).comp ht

private theorem tendsto_primitive_of_ae {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {K : ℝ}
    (hf : ∀ n, Continuous (f n)) (hfK : ∀ n t, ‖f n t‖ ≤ K)
    (hae : ∀ᵐ t : ℝ ∂volume, Tendsto (fun n => f n t) atTop (𝓝 (g t))) (s : ℝ) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..s, f n t) atTop (𝓝 (∫ t in (0 : ℝ)..s, g t)) := by
  have h (a b : ℝ) : Tendsto (fun n => ∫ t in Set.Ioc a b, f n t) atTop
      (𝓝 (∫ t in Set.Ioc a b, g t)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => (hf n).aestronglyMeasurable)
    · exact integrableOn_const (measure_Ioc_lt_top.ne)
    · exact fun n => Eventually.of_forall (hfK n)
    · exact ae_mono Measure.restrict_le_self hae
  unfold intervalIntegral
  exact (h 0 s).sub (h s 0)

private theorem memLp_comp_sub_origin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {u : α → ℝ} (hu : MemLp u p μ) {G : ℝ → ℝ} {K : ℝ≥0}
    (hG : LipschitzWith K G) :
    MemLp (fun x => G (u x) - G 0) p μ := by
  refine (hu.const_mul (K : ℝ)).mono
    ((hG.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).sub
      aestronglyMeasurable_const) (Eventually.of_forall fun x => ?_)
  simpa only [Real.dist_eq, sub_zero, norm_mul, Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg]
    using hG.dist_le_mul (u x) 0

/-- A Lipschitz composition is square integrable if its value at zero vanishes
or the underlying domain has finite measure. -/
theorem memL2_comp_lipschitz {d : ℕ} {U : Set (Vec d)} (u : H1Function U)
    {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G)
    (h0 : G 0 = 0 ∨ volume U ≠ ⊤) : MemL2On U (fun x => G (u.toFun x)) := by
  have h := memLp_comp_sub_origin u.memL2 hG
  rcases h0 with h0 | hfin
  · simpa only [h0, sub_zero] using h
  · let : IsFiniteMeasure (volumeOn U) := ⟨by simpa only [volumeOn, Measure.restrict_apply_univ]
      using hfin.lt_top⟩
    have heq : (fun x => G (u.toFun x) - G 0) + (fun _ => G 0) =
        (fun x => G (u.toFun x)) := by
      funext x
      exact sub_add_cancel _ _
    rw [← heq]
    exact h.add (memLp_const (G 0))

/-- The candidate gradient of a Lipschitz composition is square integrable. -/
theorem gradMemL2_deriv_comp {d : ℕ} {U : Set (Vec d)} (u : H1Function U)
    {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    GradMemL2On U (fun x i => deriv G (u.toFun x) * u.grad x i) := by
  intro i
  refine ((u.grad_memL2 i).const_mul (K : ℝ)).mono
    (((measurable_deriv G).comp_aemeasurable u.memL2.aemeasurable).aestronglyMeasurable.mul
      (u.grad_memL2 i).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Real.norm_of_nonneg K.coe_nonneg]
  exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hG) (norm_nonneg _)

private theorem exists_compOpen_approx {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) (u : H1Function U)
    {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    ∃ (F : ℕ → ℝ → ℝ) (hF : ∀ n, ContDiff ℝ 1 (F n))
      (hK : ∀ n t, |deriv (F n) t| ≤ (K : ℝ)),
      (∀ n, F n 0 = G 0) ∧
      (let v (n : ℕ) := Ch4Infra.compOpen hU hfin u (hF n) K.coe_nonneg (hK n)
       Tendsto (fun n => eLpNorm ((v n).toFun - fun x => G (u.toFun x))
          2 (volumeOn U)) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun n => eLpNorm (fun x => (v n).grad x i -
          deriv G (u.toFun x) * u.grad x i) 2 (volumeOn U)) atTop (𝓝 0)) := by
  let μ := volumeOn U
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, volumeOn, Measure.restrict_apply_univ]
    using hfin.lt_top⟩
  let : IsFiniteMeasure (μ.map u.toFun) := μ.isFiniteMeasure_map u.toFun
  let ν := (volume : Measure ℝ).toFinite + μ.map u.toFun
  have hgK (t : ℝ) : ‖deriv G t‖ ≤ (K : ℝ) := norm_deriv_le_of_lipschitz hG
  obtain ⟨f, hf, hfK, hae⟩ :=
    exists_continuous_ae_tendsto_of_bounded (ν := ν) (measurable_deriv G) K.coe_nonneg hgK
  have haepair := ae_add_measure_iff.mp hae
  have hLeb : ∀ᵐ t : ℝ ∂volume, Tendsto (fun n => f n t) atTop (𝓝 (deriv G t)) := by
    rw [← ae_toFinite (μ := (volume : Measure ℝ))]
    exact haepair.1
  have hcomp := ae_of_ae_map u.memL2.aemeasurable haepair.2
  let Gs (n : ℕ) (t : ℝ) := (∫ s in (0 : ℝ)..t, f n s) + G 0
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (Gs n) (f n t) t :=
    (intervalIntegral.integral_hasDerivAt_right ((hf n).intervalIntegrable _ _)
      (hf n).aestronglyMeasurable.stronglyMeasurableAtFilter (hf n).continuousAt).add_const _
  have hderiv (n : ℕ) : deriv (Gs n) = f n := funext fun t => (hd n t).deriv
  have hGs (n : ℕ) : ContDiff ℝ 1 (Gs n) :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hd n t).differentiableAt, hderiv n ▸ hf n⟩
  have hGsK (n : ℕ) (t : ℝ) : |deriv (Gs n) t| ≤ (K : ℝ) := by
    rw [hderiv n, ← Real.norm_eq_abs]
    exact hfK n t
  let v (n : ℕ) := Ch4Infra.compOpen hU hfin u (hGs n) K.coe_nonneg (hGsK n)
  have hpoint (t : ℝ) : Tendsto (fun n => Gs n t) atTop (𝓝 (G t)) := by
    have hFTC : (∫ s in (0 : ℝ)..t, deriv G s) = G t - G 0 :=
      hG.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    simpa only [Gs, hFTC, sub_add_cancel] using
      (tendsto_primitive_of_ae hf hfK hLeb t).add_const (G 0)
  refine ⟨Gs, hGs, hGsK, fun n => by simp [Gs], ?_, ?_⟩
  · apply tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated (by norm_num) (by norm_num)
      (fun n => (v n).memL2.aestronglyMeasurable) (memL2_comp_lipschitz u hG (Or.inr hfin))
      (bound := fun x => (K : ℝ) * ‖u.toFun x‖ + ‖G 0‖)
      (((u.memL2.norm).const_mul (K : ℝ)).add (memLp_const ‖G 0‖))
    · intro n
      refine Eventually.of_forall fun x => ?_
      change ‖Gs n (u.toFun x)‖ ≤ _
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u.toFun x)
        (fun t _ => hfK n t)
      rw [sub_zero, ← Real.norm_eq_abs] at hb
      rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _)) (norm_nonneg _))]
      exact (norm_add_le _ _).trans (add_le_add_left hb _)
    · exact Eventually.of_forall fun x => hpoint (u.toFun x)
  · intro i
    apply tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated (by norm_num) (by norm_num)
      (fun n => ((v n).grad_memL2 i).aestronglyMeasurable) (gradMemL2_deriv_comp u hG i)
      (bound := fun x => (K : ℝ) * u.grad x i) ((u.grad_memL2 i).const_mul (K : ℝ))
    · intro n
      refine Eventually.of_forall fun x => ?_
      change ‖deriv (Gs n) (u.toFun x) * u.grad x i‖ ≤ _
      rw [hderiv n, norm_mul, norm_mul, Real.norm_of_nonneg K.coe_nonneg]
      exact mul_le_mul_of_nonneg_right (hfK n _) (norm_nonneg _)
    · filter_upwards [hcomp] with x hx
      change Tendsto (fun n => deriv (Gs n) (u.toFun x) * u.grad x i) _ _
      simpa only [hderiv] using hx.mul_const (u.grad x i)

private theorem hasWeakGradientOn_comp_lipschitz_finite {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) (u : H1Function U)
    {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    HasWeakGradientOn U (fun x => G (u.toFun x))
      (fun x i => deriv G (u.toFun x) * u.grad x i) := by
  obtain ⟨F, hF, hK, _, hval, hgrad⟩ := exists_compOpen_approx hU hfin u hG
  let v (n : ℕ) := Ch4Infra.compOpen hU hfin u (hF n) K.coe_nonneg (hK n)
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact HasWeakGradientOn.of_tendsto_eLpNorm
    (memL2_comp_lipschitz u hG (Or.inr hfin)) (gradMemL2_deriv_comp u hG)
    (fun n => (v n).memL2) (fun n => (v n).gradMemL2)
    (fun n => (v n).hasWeakGradient) hval hgrad

/-- The weak chain rule for a Lipschitz outer map on an open set. The outer
map can have arbitrary value at zero when the domain has finite measure. -/
theorem hasWeakGradientOn_comp_lipschitz {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (u : H1Function U) {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G)
    (h0 : G 0 = 0 ∨ volume U ≠ ⊤) :
    HasWeakGradientOn U (fun x => G (u.toFun x))
      (fun x i => deriv G (u.toFun x) * u.grad x i) := by
  refine Ch4Infra.hasWeakGradientOn_of_local_ball hU
    (Ch4Infra.locallyIntegrableOn_of_memL2On (memL2_comp_lipschitz u hG h0))
    (fun i => Ch4Infra.locallyIntegrableOn_of_memL2On (gradMemL2_deriv_comp u hG i)) ?_
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Ch4Infra.exists_ball_subset hU hx
  exact ⟨r, hr, hsub, hasWeakGradientOn_comp_lipschitz_finite Metric.isOpen_ball
    Metric.isBounded_ball.measure_lt_top.ne (u.restrict Metric.isOpen_ball hsub) hG⟩

/-- The Lipschitz composition, with gradient `G'(u) ∇u` as its representative. -/
noncomputable def compLipschitz {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (u : H1Function U) {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G)
    (h0 : G 0 = 0 ∨ volume U ≠ ⊤) : H1Function U where
  toFun := fun x => G (u.toFun x)
  grad := fun x i => deriv G (u.toFun x) * u.grad x i
  memL2 := memL2_comp_lipschitz u hG h0
  gradMemL2 := gradMemL2_deriv_comp u hG
  hasWeakGradient := hasWeakGradientOn_comp_lipschitz hU u hG h0

private theorem tendsto_eLpNorm_two_of_le_mul {d : ℕ} {U : Set (Vec d)}
    {f g : ℕ → Vec d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ n, AEStronglyMeasurable (f n) (volumeOn U))
    (hfg : ∀ n x, ‖f n x‖ ≤ M * ‖g n x‖)
    (hg : Tendsto (fun n => eLpNorm (g n) 2 (volumeOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 (volumeOn U)) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (a := ‖M‖ₑ) hg (Or.inr enorm_ne_top)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    (fun n => ?_)
  have h₁ : eLpNorm (f n) 2 (volumeOn U) ≤ eLpNorm (M • g n) 2 (volumeOn U) :=
    eLpNorm_mono (hf n) (fun x => by
      simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg hM] using hfg n x)
  exact h₁.trans eLpNorm_const_smul_le

private theorem memH10_compOpen_of_zero {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) (u : H10Function U)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {M : ℝ} (hM : 0 ≤ M) (hGK : ∀ t, |deriv G t| ≤ M)
    (hG0 : G 0 = 0) :
    MemH10 U (Ch4Infra.compOpen hU hfin u.toH1Function hG hM hGK).toFun := by
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hfin.lt_top⟩
  obtain ⟨σ, hσ, hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      u.tendsto_approx).exists_seq_tendsto_ae
  let z (n : ℕ) := (H10Function.ofContDiff hU (u.approx_smooth (σ n))
    (u.approx_hasCompactSupport (σ n)) (u.approx_support_subset (σ n))).toH1Function
  let v := Ch4Infra.compOpen hU hfin u.toH1Function hG hM hGK
  let F (n : ℕ) := Ch4Infra.compOpen hU hfin (z n) hG hM hGK
  have hval := (u.tendsto_approx.comp hσ.tendsto_atTop).congr fun n => eLpNorm_sub_swap _ _
  refine memH10_of_tendsto_H1 hU v F (fun n => ?_) ?_ ?_
  · refine ⟨Ch4Infra.toH10OfCompact hU (F n) (u.approx_support_subset (σ n))
      (u.approx_hasCompactSupport (σ n)) (fun x _ hx => ?_), rfl⟩
    change G (u.approx (σ n) x) = 0
    rwa [image_eq_zero_of_notMem_tsupport hx]
  · apply tendsto_eLpNorm_two_of_le_mul hM
      (fun n => v.memL2.aestronglyMeasurable.sub (F n).memL2.aestronglyMeasurable) _ hval
    intro n x
    have h := (lipschitzWith_of_abs_deriv_le hM (hG.differentiable (by simp)) hGK).dist_le_mul
      (u.toH1Function.toFun x) (u.approx (σ n) x)
    change ‖G (u.toH1Function.toFun x) - G (u.approx (σ n) x)‖ ≤ _
    simpa only [Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal M hM] using h
  · intro i
    let A (n : ℕ) (x : Vec d) :=
      deriv G ((z n).toFun x) * (u.toH1Function.grad x i - (z n).grad x i)
    let B (n : ℕ) (x : Vec d) :=
      (deriv G (u.toH1Function.toFun x) - deriv G ((z n).toFun x)) * u.toH1Function.grad x i
    have hderiv := hG.continuous_deriv le_rfl
    have hAmeas (n : ℕ) : AEStronglyMeasurable (A n) (volumeOn U) :=
      (hderiv.comp_aestronglyMeasurable (z n).memL2.aestronglyMeasurable).mul
        ((u.toH1Function.gradMemL2 i).aestronglyMeasurable.sub
          ((z n).gradMemL2 i).aestronglyMeasurable)
    have hA : Tendsto (fun n => eLpNorm (A n) 2 (volumeOn U)) atTop (𝓝 0) := by
      apply tendsto_eLpNorm_two_of_le_mul hM hAmeas
      · intro n x
        simp only [A, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hGK _) (abs_nonneg _)
      · exact ((u.tendsto_approx_grad i).comp hσ.tendsto_atTop).congr fun _ => eLpNorm_sub_swap _ _
    have hBmeas (n : ℕ) : AEStronglyMeasurable (B n) (volumeOn U) :=
      ((hderiv.comp_aestronglyMeasurable u.toH1Function.memL2.aestronglyMeasurable).sub
        (hderiv.comp_aestronglyMeasurable (z n).memL2.aestronglyMeasurable)).mul
        (u.toH1Function.gradMemL2 i).aestronglyMeasurable
    have hB : Tendsto (fun n => eLpNorm (B n) 2 (volumeOn U)) atTop (𝓝 0) := by
      have ht := tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hBmeas MemLp.zero
        ((u.toH1Function.gradMemL2 i).const_mul (2 * M)) (bound := fun x => 2 * M * u.toH1Function.grad x i)
      simp only [sub_zero] at ht
      apply ht
      · intro n
        refine Eventually.of_forall fun x => ?_
        simp only [B, norm_mul, Real.norm_eq_abs, abs_of_nonneg hM, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact (abs_sub _ _).trans (by linarith only [hGK (u.toH1Function.toFun x), hGK ((z n).toFun x)])
      · filter_upwards [hpoint] with x hx
        have hc := (hderiv.tendsto (u.toH1Function.toFun x)).comp hx
        have hconst : Tendsto (fun _ : ℕ => deriv G (u.toH1Function.toFun x)) atTop
            (𝓝 (deriv G (u.toH1Function.toFun x))) := tendsto_const_nhds
        have hl := (hconst.sub hc).mul_const (u.toH1Function.grad x i)
        simpa only [B, z, H10Function.ofContDiff_toFun, Function.comp_apply, sub_self, zero_mul, Pi.zero_apply] using hl
    have ht := hA.add hB
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun n => ?_)
    have he : (fun x => v.grad x i - (F n).grad x i) = A n + B n := by
      funext x
      simp only [v, F, Ch4Infra.compOpen_grad, A, B, Pi.add_apply]
      ring
    rw [he]
    exact eLpNorm_add_le (by norm_num)

/-- A Lipschitz composition fixing zero preserves zero Dirichlet trace on
finite-measure open sets. This applies to the shifted test primitives in
Section 16 of an earlier version by starting with `m - 1`. -/
theorem memH10_compLipschitz {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (hfin : volume U ≠ ⊤) (u : H10Function U)
    {G : ℝ → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) (hG0 : G 0 = 0) :
    MemH10 U (fun x => G (u.toH1Function.toFun x)) := by
  obtain ⟨F, hF, hK, hzero, hval, hgrad⟩ := exists_compOpen_approx hU hfin u.toH1Function hG
  let v := compLipschitz hU u.toH1Function hG (Or.inl hG0)
  let w (n : ℕ) := Ch4Infra.compOpen hU hfin u.toH1Function (hF n) K.coe_nonneg (hK n)
  exact memH10_of_tendsto_H1 hU v w
    (fun n => memH10_compOpen_of_zero hU hfin u (hF n) K.coe_nonneg (hK n) ((hzero n).trans hG0))
    (hval.congr fun n => eLpNorm_sub_swap _ _)
    (fun i => (hgrad i).congr fun n => eLpNorm_sub_swap _ _)

end IsotropicDrift.Foundations.SobolevAdapt
