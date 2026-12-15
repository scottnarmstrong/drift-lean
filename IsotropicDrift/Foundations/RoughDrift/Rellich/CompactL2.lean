/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import IsotropicDrift.Foundations.RoughDrift.Rellich.FiniteNets
import IsotropicDrift.Foundations.RoughDrift.Rellich.Mollification
import PDEFoundation.Sobolev.W1p.RepresentativeGraph
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceSmooth
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Compact inclusion into `L²`

Rellich compactness of `H¹₀(U)` into `L²(U)` on arbitrary bounded open sets.
-/

public section

open Filter Set MeasureTheory PDE
open scoped ENNReal ENat Topology

namespace IsotropicDrift.Foundations.RoughDrift.Rellich

noncomputable section

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} {W : Set (Vec d)}

/-- The canonical zero-trace graph inherits the normed group structure of its closed submodule. -/
instance h10GraphNormedAddCommGroup (hW : IsOpen W) :
    NormedAddCommGroup (H10Graph hW) :=
  Submodule.normedAddCommGroup (h10GraphClosedSubmodule hW).toSubmodule

/-- The canonical zero-trace graph inherits real scalar multiplication with its graph norm. -/
instance h10GraphNormedSpace (hW : IsOpen W) : NormedSpace ℝ (H10Graph hW) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (h10GraphClosedSubmodule hW).toSubmodule

/-- Scalar `L²` projection from the canonical zero-trace Sobolev graph. -/
@[expose] def h10ToL2 (hW : IsOpen W) : H10Graph hW →L[ℝ] ScalarLp W 2 :=
  (ContinuousLinearMap.fst ℝ (ScalarLp W 2) (HilbertVectorLp W 2)).comp
    (((weakGradientGraph W 2).toSubmodule.subtypeL).comp
      (h10GraphClosedSubmodule hW).toSubmodule.subtypeL)

/-- The scalar projection returns the `L²` class of the original representative. -/
theorem h10ToL2_toH10Graph (hW : IsOpen W) (u : H10Function W) :
    h10ToL2 hW (u.toH10Graph hW) = u.memL2.toLp u.toFun := rfl

private theorem dist_toLp_eq {μ : Measure (Vec d)} {f g : Vec d → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) = lpNorm (f - g) 2 μ := by
  rw [Lp.dist_edist, Lp.edist_toLp_toLp, toReal_eLpNorm]

private theorem lpNorm_sub_le_of_ae_bound {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    {f g : Vec d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ D) :
    dist (hf.toLp f) (hg.toLp g) ≤ D * μ.real univ ^ (1 / 2 : ℝ) := by
  rw [dist_toLp_eq]
  have hconst : MemLp (fun _ : Vec d => D) 2 μ := memLp_const D
  calc
    lpNorm (f - g) 2 μ ≤ lpNorm (fun _ : Vec d => D) 2 μ := by
      simp only [← toReal_eLpNorm]
      apply ENNReal.toReal_mono hconst.eLpNorm_ne_top
      exact eLpNorm_mono_ae_real (hf.sub hg).aestronglyMeasurable h
    _ = _ := by
      rw [lpNorm_const' (by norm_num) (by simp), Real.norm_of_nonneg hD]
      norm_num

private theorem lpNorm_one_le_two {f : Vec d → ℝ} {μ : Measure (Vec d)}
    [IsFiniteMeasure μ] (hf : MemLp f 2 μ) :
    (∫ t, ‖f t‖ ∂μ) ≤ lpNorm f 2 μ * μ.real univ ^ (1 / 2 : ℝ) := by
  rw [← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := 2) (by norm_num) hf.aestronglyMeasurable
  have hfin : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hfin) h
  norm_num [toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.toReal_rpow, Measure.real] at hreal ⊢
  exact hreal

private theorem norm_mollify_error_on {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a) :
    lpNorm (f - wholeSpaceMollify a f) 2 (volumeOn W) ≤
      a * lpNorm (fderiv ℝ f) 2 volume := by
  have hfLp := hf.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
  obtain ⟨_, hm, -⟩ := contDiff_memLp_convolution_scaledConvexApproxKernel
    (isConvexApproxKernel_unitConvexApproxKernel (d := d)) ha (by norm_num) (by simp) hfLp
  have hfg : MemLp (f - wholeSpaceMollify a f) 2 volume := hfLp.sub hm
  calc
    lpNorm (f - wholeSpaceMollify a f) 2 (volumeOn W) ≤
        lpNorm (f - wholeSpaceMollify a f) 2 volume := by
      simp only [← toReal_eLpNorm]
      exact ENNReal.toReal_mono hfg.eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
    _ = lpNorm (wholeSpaceMollify a f - f) 2 volume := lpNorm_sub_comm ..
    _ ≤ _ := lpNorm_mollify_sub_le hf hc ha

private theorem totallyBounded_smooth_values {ι : Type*} (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) (φ : ι → WeakTestFunction W) {R M : ℝ}
    (hM : 0 ≤ M)
    (hvalue : ∀ i, lpNorm (φ i).toFun 2 volume ≤ R)
    (hgrad : ∀ i, lpNorm (fderiv ℝ (φ i).toFun) 2 volume ≤ M) :
    TotallyBounded (range fun i => (φ i).toScalarLp 2) := by
  let μ := volumeOn W
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hWB.measure_lt_top.ne)
  let K := closure W
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hWB.isCompact_closure
  let V := μ.real univ ^ (1 / 2 : ℝ)
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let f := fun i => (φ i).toFun
  have hf (i : ι) : MemLp (f i) 2 volume :=
    (φ i).contDiff.continuous.memLp_of_hasCompactSupport (φ i).hasCompactSupport
  have hint (i : ι) : Integrable (f i) volume :=
    (φ i).contDiff.continuous.integrable_of_hasCompactSupport (φ i).hasCompactSupport
  have hL1 (i : ι) : (∫ t, ‖f i t‖) ≤ R * V := by
    have hi := lpNorm_one_le_two ((hf i).restrict W)
    rw [← integral_indicator hW.measurableSet] at hi
    have heq : W.indicator (fun t => ‖f i t‖) = fun t => ‖f i t‖ := by
      apply indicator_eq_self.mpr
      intro x hx
      exact (φ i).tsupport_subset (subset_tsupport _ (by
        rwa [Function.mem_support, norm_ne_zero_iff] at hx))
    rw [heq] at hi
    have hn : lpNorm (f i) 2 μ = lpNorm (f i) 2 volume := by
      simp only [μ, volumeOn, ← toReal_eLpNorm]
      rw [eLpNorm_restrict_eq_of_support_subset (hf i).aestronglyMeasurable
        ((subset_tsupport _).trans (φ i).tsupport_subset)]
    exact hi.trans (mul_le_mul_of_nonneg_right ((le_of_eq hn).trans (hvalue i)) hV)
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  let a := ε / (4 * (M + 1))
  have ha : 0 < a := div_pos hε (by positivity)
  have haM : 2 * (a * M) < ε := by
    have hden : 0 < 4 * (M + 1) := by positivity
    rw [show 2 * (a * M) = (2 * ε * M) / (4 * (M + 1)) by dsimp [a]; ring]
    exact (div_lt_iff₀ hden).mpr (by nlinarith [mul_nonneg hε.le hM])
  obtain ⟨C, hC, hCbound⟩ := exists_mollify_bounds d ha
  let G := fun i => wholeSpaceMollify a (f i)
  have hG (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (G i) ∧ MemLp (G i) 2 volume :=
    let h := contDiff_memLp_convolution_scaledConvexApproxKernel
      (isConvexApproxKernel_unitConvexApproxKernel (d := d)) ha (by norm_num) (by simp) (hf i)
    ⟨h.1, h.2.1⟩
  have hm (i : ι) : MemLp (G i) 2 (volumeOn W) := (hG i).2.restrict W
  have hpoint (i : ι) (x : Vec d) : ‖G i x‖ ≤ C * (R * V) :=
    ((hCbound (hint i)).1 x).trans (mul_le_mul_of_nonneg_left (hL1 i) hC)
  have hdist (i : ι) (x y : Vec d) : dist (G i x) (G i y) ≤ (C * (R * V)) * dist x y :=
    ((hCbound (hint i)).2 x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL1 i) hC) dist_nonneg)
  let b : ι → BoundedContinuousFunction K ℝ := fun i =>
    ⟨⟨fun x => G i x, (hG i).1.continuous.comp continuous_subtype_val⟩,
      ⟨2 * (C * (R * V)), fun x y => by
        calc
          dist (G i x) (G i y) ≤ ‖G i x‖ + ‖G i y‖ := dist_le_norm_add_norm _ _
          _ ≤ _ := by linarith [hpoint i x, hpoint i y]⟩⟩
  have hb : TotallyBounded (range b) := totallyBounded_range_of_lipschitz
    (fun i x => hpoint i x) (fun i x y => hdist i x y)
  let p := fun i => (φ i).toScalarLp 2
  let m := fun i => (hm i).toLp (G i)
  have herr (i : ι) : dist (p i) (m i) ≤ a * M := by
    change dist (((φ i).memLp_toFun 2).toLp (f i))
      ((hm i).toLp (G i)) ≤ _
    rw [dist_toLp_eq]
    exact (norm_mollify_error_on ((φ i).contDiff.of_le (by simp))
      (φ i).hasCompactSupport ha).trans (mul_le_mul_of_nonneg_left (hgrad i) ha.le)
  have hmdiff (i j : ι) : dist (m i) (m j) ≤ V * dist (b i) (b j) := by
    rw [mul_comm]
    apply lpNorm_sub_le_of_ae_bound _ _ dist_nonneg
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    exact BoundedContinuousFunction.dist_coe_le_dist (f := b i) (g := b j) ⟨x, subset_closure hx⟩
  apply exists_finite_cover_of_dist_le (f := p) hb haM hV
  intro i j
  have hk := dist_triangle4 (p i) (m i) (m j) (p j)
  rw [dist_comm (m j) (p j)] at hk
  linarith [herr i, herr j, hmdiff i j]

private theorem smooth_value_bound (hW : IsOpen W) (φ : WeakTestFunction W) :
    lpNorm φ.toFun 2 volume ≤ ‖smoothCompactlySupportedH1Graph hW φ‖ := by
  rw [H1Graph.norm_eq_max]
  apply le_max_of_le_left
  change lpNorm φ.toFun 2 volume ≤ ‖(φ.memLp_toFun 2).toLp φ.toFun‖
  rw [Lp.norm_toLp, ← toReal_eLpNorm, volumeOn,
    eLpNorm_restrict_eq_of_support_subset φ.contDiff.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans φ.tsupport_subset)]

private theorem smooth_grad_bound (hW : IsOpen W) (φ : WeakTestFunction W) :
    lpNorm (fderiv ℝ φ.toFun) 2 volume ≤
      (d : ℝ) * ‖smoothCompactlySupportedH1Graph hW φ‖ := by
  let D := fun x => toHilbertVecField (fun x i => fderiv ℝ φ.toFun x (basisVec i)) x
  let w := W1pFunction.ofContDiff hW (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (2 : ℝ≥0∞)
  let z := smoothCompactlySupportedH1Graph hW φ
  have hD : MemLp D 2 (volumeOn W) :=
    gradMemLpOn_iff_memLp_toHilbertVecField.mp w.gradMemLp
  have hn : lpNorm D 2 (volumeOn W) = ‖z.1.2‖ := by
    change lpNorm D 2 (volumeOn W) = ‖hD.toLp D‖
    rw [Lp.norm_toLp, toReal_eLpNorm]
  have hC : Continuous (fderiv ℝ φ.toFun) :=
    φ.contDiff.continuous_fderiv (by simp)
  have hsupport : Function.support (fderiv ℝ φ.toFun) ⊆ W :=
    (support_fderiv_subset ℝ).trans φ.tsupport_subset
  have hnorm : lpNorm (fderiv ℝ φ.toFun) 2 volume =
      lpNorm (fderiv ℝ φ.toFun) 2 (volumeOn W) := by
    simp only [← toReal_eLpNorm, volumeOn, eLpNorm_restrict_eq_of_support_subset hC.aestronglyMeasurable hsupport]
  rw [hnorm]
  calc
    lpNorm (fderiv ℝ φ.toFun) 2 (volumeOn W) ≤ lpNorm ((d : ℝ) • D) 2 (volumeOn W) := by
      simp only [← toReal_eLpNorm]
      apply ENNReal.toReal_mono (hD.const_smul (d : ℝ)).eLpNorm_ne_top
      refine eLpNorm_mono hC.aestronglyMeasurable fun x => ?_
      rw [Pi.smul_apply, norm_smul, Real.norm_natCast]
      calc
        ‖fderiv ℝ φ.toFun x‖ ≤ ∑ i : Fin d, ‖fderiv ℝ φ.toFun x (basisVec i)‖ :=
          norm_clm_le_sum_basisVec _
        _ ≤ ∑ _i : Fin d, ‖D x‖ := Finset.sum_le_sum fun i _ => PiLp.norm_apply_le (D x) i
        _ = _ := by simp
    _ = (d : ℝ) * ‖z.1.2‖ := by rw [lpNorm_const_smul, coe_nnnorm, Real.norm_natCast, hn]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [H1Graph.norm_eq_max]; exact le_max_right _ _)
      (Nat.cast_nonneg _)

/-- The zero-trace Sobolev inclusion into `L²(W)` is compact on every
bounded open set, in every finite dimension. -/
theorem isCompactOperator_h10ToL2 (hW : IsOpen W) (hWB : Bornology.IsBounded W) :
    IsCompactOperator (h10ToL2 hW) := by
  let S := {φ : WeakTestFunction W // ‖smoothCompactlySupportedH1Graph hW φ‖ ≤ 2}
  let T := range fun φ : S => φ.val.toScalarLp 2
  have hT : TotallyBounded T := totallyBounded_smooth_values hW hWB Subtype.val
    (by positivity : 0 ≤ (d : ℝ) * 2)
    (fun φ => (smooth_value_bound hW φ.val).trans φ.property) fun φ =>
      (smooth_grad_bound hW φ.val).trans
        (mul_le_mul_of_nonneg_left φ.property (Nat.cast_nonneg _))
  have hcompact : IsCompact (closure T) :=
    hT.closure.isCompact_of_isClosed isClosed_closure
  let P := (h10ToL2 hW).toLinearMap
  suffices hP : IsCompactOperator P by exact hP
  refine (isCompactOperator_iff_image_closedBall_subset_compact P (r := 1) zero_lt_one).mpr
    ⟨closure T, hcompact, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu' : ‖(u : H1Graph W)‖ ≤ 1 := by
    change ‖u‖ ≤ 1
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  obtain ⟨φ, hφ⟩ := H10Graph.exists_tendsto_smooth hW u
  let proj : H1Graph W →L[ℝ] ScalarLp W 2 :=
    (ContinuousLinearMap.fst ℝ (ScalarLp W 2) (HilbertVectorLp W 2)).comp
      (weakGradientGraph W 2).toSubmodule.subtypeL
  have hlim : Tendsto (fun n => (φ n).toScalarLp 2) atTop (𝓝 (h10ToL2 hW u)) :=
    (proj.continuous.tendsto _).comp hφ
  apply mem_closure_of_tendsto hlim
  have hb := (continuous_norm.tendsto _).comp hφ
  filter_upwards [hb.eventually (gt_mem_nhds (show ‖(u : H1Graph W)‖ < 2 by linarith))] with n hn
  exact ⟨⟨φ n, hn.le⟩, rfl⟩

/-- Every sequence bounded in the canonical `H¹₀(W)` norm admits a
subsequence converging in `L²(W)`. -/
theorem exists_subseq_tendsto_l2 (hW : IsOpen W) (hWB : Bornology.IsBounded W)
    (u : ℕ → H10Function W) (hu : ∃ C : ℝ, ∀ n, ‖(u n).toH10Graph hW‖ ≤ C) :
    ∃ v : ScalarLp W 2, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => (u (k n)).memL2.toLp (u (k n)).toFun) atTop (𝓝 v) := by
  obtain ⟨C, hC⟩ := hu
  have hP : IsCompactOperator (h10ToL2 hW).toLinearMap := isCompactOperator_h10ToL2 hW hWB
  have hc := hP.isCompact_closure_image_closedBall (f := (h10ToL2 hW).toLinearMap) C
  have hm (n : ℕ) : h10ToL2 hW ((u n).toH10Graph hW) ∈
      closure (Set.image (h10ToL2 hW).toLinearMap (Metric.closedBall 0 C)) :=
    subset_closure ⟨_, by simpa only [Metric.mem_closedBall, dist_zero_right] using hC n, rfl⟩
  obtain ⟨v, -, k, hk, hv⟩ := hc.tendsto_subseq hm
  refine ⟨v, k, hk, ?_⟩
  simpa only [Function.comp_def, h10ToL2_toH10Graph] using hv

end

end IsotropicDrift.Foundations.RoughDrift.Rellich
