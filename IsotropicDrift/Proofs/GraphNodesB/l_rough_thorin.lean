/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GraphNodesB.l_rough_riesz
import IsotropicDrift.Proofs.GraphNodesB.l_rough_riesz_lp
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The norms `A_p` of the Riesz operator and Riesz–Thorin

Support for the proof step `l.rough#perturb` (Section 6): `ℛ` has norm `1` on `L²`, a
finite norm `A_p(d)` on `L^p`, `1 < p < ∞`, and `A_p ≤ max {1, A_q}` for `2 ≤ p ≤ q`
(Riesz–Thorin, from the three lines lemma).

`A_p` is `graphNodeBRieszNorm d p`, the norm of `ℛ` on complex valued fields in `L² ∩ L^p`.
-/

public section

open MeasureTheory Set Filter PDE Complex
open scoped ENNReal Topology InnerProductSpace

namespace IsotropicDrift.GraphNodesB

variable {d : ℕ}

/-- The constants bounding `ℛ` on `L² ∩ L^p`. -/
@[expose] def graphNodeBRieszBounds (d : ℕ) (p : ℝ) : Set ℝ :=
  {A | 0 ≤ A ∧ ∀ G : GraphNodeBL2 d, MemLp G (ENNReal.ofReal p) volume →
    eLpNorm (graphNodeBRiesz d G) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm G (ENNReal.ofReal p) volume}

/-- The norm `A_p(d)` of `ℛ` on `L^p`. -/
@[expose] noncomputable def graphNodeBRieszNorm (d : ℕ) (p : ℝ) : ℝ :=
  sInf (graphNodeBRieszBounds d p)

theorem graphNodeB_rieszBounds_bddBelow (d : ℕ) (p : ℝ) :
    BddBelow (graphNodeBRieszBounds d p) :=
  ⟨0, fun _ h => h.1⟩

theorem graphNodeB_rieszBounds_closed (d : ℕ) (p : ℝ) :
    IsClosed (graphNodeBRieszBounds d p) := by
  have h : graphNodeBRieszBounds d p = Ici 0 ∩ ⋂ (G : GraphNodeBL2 d)
      (_ : MemLp G (ENNReal.ofReal p) volume),
      {A : ℝ | eLpNorm (graphNodeBRiesz d G) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal A * eLpNorm G (ENNReal.ofReal p) volume} := by
    ext A
    simp only [graphNodeBRieszBounds, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter]
  rw [h]
  refine isClosed_Ici.inter (isClosed_iInter fun G => isClosed_iInter fun hG => ?_)
  exact isClosed_le continuous_const
    ((ENNReal.continuous_mul_const hG.eLpNorm_ne_top).comp ENNReal.continuous_ofReal)

/-- When some constant bounds `ℛ` on `L^p`, the norm `A_p` does. -/
theorem graphNodeB_rieszNorm_mem {p : ℝ} (h : (graphNodeBRieszBounds d p).Nonempty) :
    graphNodeBRieszNorm d p ∈ graphNodeBRieszBounds d p :=
  (graphNodeB_rieszBounds_closed d p).csInf_mem h (graphNodeB_rieszBounds_bddBelow d p)

/-- The components of an `L^p` field are in `L^p`. -/
theorem graphNodeB_memLp_apply {f : Vec d → GraphNodeBCVec d} {p : ℝ≥0∞}
    {μ : Measure (Vec d)} (hf : MemLp f p μ) (i : Fin d) : MemLp (fun x => f x i) p μ :=
  hf.mono ((PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) i).comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (Eventually.of_forall fun x => PiLp.norm_apply_le (f x) i)

/-- `ℛ` is bounded by `1` on `L²`. -/
theorem graphNodeB_one_mem_rieszBounds_two (d : ℕ) :
    (1 : ℝ) ∈ graphNodeBRieszBounds d 2 := by
  refine ⟨zero_le_one, fun G _ => ?_⟩
  rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_ofNat]
  have h := graphNodeB_riesz_norm_le G
  rw [Lp.norm_def, Lp.norm_def] at h
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp h

/-- The real and imaginary parts of a gradient field `ℛ G` solve the real equation. -/
private theorem graphNodeB_riesz_real_equation (G : GraphNodeBL2 d)
    (χ : WeakTestFunction (univ : Set (Vec d))) (L : ℂ →L[ℝ] ℝ) :
    ∫ x, vecDot (fun i => L (graphNodeBRiesz d G x i)) (χ.grad x) =
      -∫ x, vecDot (fun i => L (G x i)) (χ.grad x) := by
  have horth := ((graphNodeB_riesz_unique G _).mp rfl).2
  rw [graphNodeB_mem_orthogonal_iff] at horth
  have h0 := horth χ
  have htest (i : Fin d) : MemLp (fun x => (χ.grad x i : ℂ)) 2 (volume : Measure (Vec d)) := by
    have h : MemLp (fun x => χ.grad x i) 2 (volume.restrict (univ : Set (Vec d))) :=
      χ.memLp_partialDeriv i 2
    rw [Measure.restrict_univ] at h
    exact h.ofReal
  have hcomp (F : GraphNodeBL2 d) (i : Fin d) :
      MemLp (fun x => F x i) 2 (volume : Measure (Vec d)) :=
    graphNodeB_memLp_apply (Lp.memLp F) i
  have hint : Integrable (fun x => ∑ i, (χ.grad x i : ℂ) *
      (G x i + graphNodeBRiesz d G x i)) (volume : Measure (Vec d)) :=
    integrable_finsetSum _ fun i _ =>
      (htest i).integrable_mul ((hcomp G i).add (hcomp _ i))
  have h1 : ∫ x, ∑ i, (χ.grad x i : ℂ) * (G x i + graphNodeBRiesz d G x i) = 0 := by
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add G (graphNodeBRiesz d G)] with x hx
    exact Finset.sum_congr rfl fun i _ => by
      rw [hx, Pi.add_apply, PiLp.add_apply]
  have h2 : ∫ x, L (∑ i, (χ.grad x i : ℂ) * (G x i + graphNodeBRiesz d G x i)) = 0 := by
    rw [L.integral_comp_comm hint, h1, map_zero]
  have hreal (F : GraphNodeBL2 d) :
      Integrable (fun x => vecDot (fun i => L (F x i)) (χ.grad x))
        (volume : Measure (Vec d)) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have htr : MemLp (fun x => χ.grad x i) 2 (volume : Measure (Vec d)) := by
      have h : MemLp (fun x => χ.grad x i) 2 (volume.restrict (univ : Set (Vec d))) :=
        χ.memLp_partialDeriv i 2
      rwa [Measure.restrict_univ] at h
    exact (L.comp_memLp' (hcomp F i)).integrable_mul htr
  have h3 : (fun x => L (∑ i, (χ.grad x i : ℂ) * (G x i + graphNodeBRiesz d G x i))) =
      fun x => vecDot (fun i => L (G x i)) (χ.grad x) +
        vecDot (fun i => L (graphNodeBRiesz d G x i)) (χ.grad x) := by
    funext x
    unfold vecDot
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.real_smul, map_smul, map_add, smul_eq_mul]
    ring
  rw [h3, integral_add (hreal G) (hreal _)] at h2
  linarith only [h2]

/-- **`ℛ` is bounded on `L^p`, `p > 2`.** -/
theorem graphNodeB_rieszBounds_nonempty_of_two_lt (hd : 0 < d) {p : ℝ} (hp : 2 < p) :
    (graphNodeBRieszBounds d p).Nonempty := by
  obtain ⟨C, hC, hbound⟩ := graphNodeB_whole_space_gradient_bound d hd
  have hCp : 0 ≤ C * p := mul_nonneg (zero_le_one.trans hC) (by linarith only [hp])
  refine ⟨2 * (C * p), mul_nonneg two_pos.le hCp, fun G hG => ?_⟩
  set F := graphNodeBRiesz d G with hF
  obtain ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := graphNodeB_gradSpace_seq (graphNodeB_riesz_mem G)
  have hcomp (H : GraphNodeBL2 d) (i : Fin d) :
      MemLp (fun x => H x i) 2 (volume : Measure (Vec d)) :=
    graphNodeB_memLp_apply (Lp.memLp H) i
  have hmeas (H : GraphNodeBL2 d) (L : ℂ →L[ℝ] ℝ) :
      Measurable fun x : Vec d => fun i => L (H x i) := by
    refine measurable_pi_iff.mpr fun i => L.continuous.measurable.comp ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) i).measurable.comp
      (Lp.stronglyMeasurable H).measurable
  have hpart (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
      (χ : ℕ → WeakTestFunction (univ : Set (Vec d)))
      (hχ : ∀ i, Tendsto (fun n => eLpNorm (fun x => (χ n).grad x i - L (F x i)) 2
        (volume : Measure (Vec d))) atTop (𝓝 0)) :
      eLpNorm (fun x => vecEuclideanNorm (fun i => L (F x i))) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * p) * eLpNorm G (ENNReal.ofReal p) volume := by
    have hle (x : Vec d) : vecEuclideanNorm (fun i => L (G x i)) ≤ ‖G x‖ := by
      rw [PiLp.norm_eq_of_L2, vecEuclideanNorm, vecNormSq_eq_sum_sq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hL _) 2
    have hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (fun i => L (G x i)))
        (volume : Measure (Vec d)) :=
      (measurable_vecEuclideanNorm.comp (hmeas G L)).aestronglyMeasurable
    have hGL : MemLp (fun x => vecEuclideanNorm (fun i => L (G x i))) (ENNReal.ofReal p)
        volume :=
      hG.norm.mono hm (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), norm_norm]
        exact hle x)
    refine (hbound hp (hmeas F L) (fun i => L.comp_memLp' (hcomp F i))
      (fun i => L.comp_memLp' (hcomp G i)) hGL χ hχ
      (fun θ => graphNodeB_riesz_real_equation G θ L)).trans
      (mul_le_mul_right (eLpNorm_mono_ae hm (Eventually.of_forall fun x => ?_)) _)
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact hle x
  have hre := hpart Complex.reCLM (fun z => Complex.abs_re_le_norm z) φ hφ
  have him := hpart Complex.imCLM (fun z => Complex.abs_im_le_norm z) ψ hψ
  have hm (L : ℂ →L[ℝ] ℝ) :
      AEStronglyMeasurable (fun x => vecEuclideanNorm (fun i => L (F x i)))
        (volume : Measure (Vec d)) :=
    (measurable_vecEuclideanNorm.comp (hmeas F L)).aestronglyMeasurable
  have hsum : ∀ᵐ x ∂(volume : Measure (Vec d)), ‖F x‖ ≤
      ‖vecEuclideanNorm (fun i => Complex.reCLM (F x i)) +
        vecEuclideanNorm (fun i => Complex.imCLM (F x i))‖ := by
    refine Eventually.of_forall fun x => ?_
    set a := vecEuclideanNorm (fun i => Complex.reCLM (F x i)) with ha
    set b := vecEuclideanNorm (fun i => Complex.imCLM (F x i)) with hb
    have ha0 : 0 ≤ a := vecEuclideanNorm_nonneg _
    have hb0 : 0 ≤ b := vecEuclideanNorm_nonneg _
    have hsq : ‖F x‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, ha, hb, vecEuclideanNorm_sq, vecEuclideanNorm_sq,
        vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      change _ = (F x i).re ^ 2 + (F x i).im ^ 2
      ring
    rw [Real.norm_of_nonneg (add_nonneg ha0 hb0)]
    refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg ha0 hb0)).mp ?_
    rw [hsq]
    nlinarith only [mul_nonneg ha0 hb0]
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.one_le_ofReal.mpr (by linarith only [hp])
  calc eLpNorm F (ENNReal.ofReal p) volume
      ≤ eLpNorm ((fun x => vecEuclideanNorm (fun i => Complex.reCLM (F x i))) +
          fun x => vecEuclideanNorm (fun i => Complex.imCLM (F x i)))
          (ENNReal.ofReal p) volume := eLpNorm_mono_ae (Lp.aestronglyMeasurable F) hsum
    _ ≤ _ := eLpNorm_add_le hp1
    _ ≤ ENNReal.ofReal (C * p) * eLpNorm G (ENNReal.ofReal p) volume +
          ENNReal.ofReal (C * p) * eLpNorm G (ENNReal.ofReal p) volume := add_le_add hre him
    _ = ENNReal.ofReal (2 * (C * p)) * eLpNorm G (ENNReal.ofReal p) volume := by
        rw [two_mul (C * p), ENNReal.ofReal_add hCp hCp, add_mul]

/-- `ℛ` is bounded on `L^p`, `p ≥ 2`. -/
theorem graphNodeB_rieszBounds_nonempty (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p) :
    (graphNodeBRieszBounds d p).Nonempty := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    exact ⟨1, graphNodeB_one_mem_rieszBounds_two d⟩
  · exact graphNodeB_rieszBounds_nonempty_of_two_lt hd h

/-- There is a test function with a nonzero gradient. -/
private theorem graphNodeB_exists_testGrad_ne (hd : 0 < d) :
    ∃ φ : WeakTestFunction (univ : Set (Vec d)), graphNodeBTestGrad φ ≠ 0 := by
  let i : Fin d := ⟨0, hd⟩
  let χ : ContDiffBump (0 : Vec d) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : Vec d → ℝ := fun x => χ x * x i
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := χ.contDiff.mul (contDiff_apply ℝ ℝ i)
  have hfc : HasCompactSupport f := χ.hasCompactSupport.mul_right
  let φ : WeakTestFunction (univ : Set (Vec d)) := ⟨f, hf, hfc, subset_univ _⟩
  refine ⟨φ, fun h0 => ?_⟩
  have hcont : Continuous fun x => φ.grad x i :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hae : (fun x => φ.grad x i) =ᵐ[volume] fun _ => (0 : ℝ) := by
    have h1 := graphNodeBTestGrad_coeFn φ
    rw [h0] at h1
    filter_upwards [h1, Lp.coeFn_zero (GraphNodeBCVec d) 2 (volume : Measure (Vec d))]
      with x hx hz
    have h2 := congrArg (fun v : GraphNodeBCVec d => v i) (hx.symm.trans hz)
    simp only [graphNodeBField_apply, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
      add_zero, PiLp.zero_apply] at h2
    exact_mod_cast h2
  have heq := hcont.ae_eq_iff_eq volume continuous_const |>.mp hae
  have h1 : φ.grad 0 i = 1 := by
    have hev : f =ᶠ[𝓝 (0 : Vec d)] fun x => x i := by
      filter_upwards [χ.eventuallyEq_one] with x hx
      change χ x * x i = x i
      rw [hx, Pi.one_apply, one_mul]
    change fderiv ℝ f 0 (basisVec i) = 1
    rw [hev.fderiv_eq, (hasFDerivAt_apply (𝕜 := ℝ) i (0 : Vec d)).fderiv]
    simp [basisVec]
  have h2 := congrFun heq 0
  rw [h1] at h2
  exact one_ne_zero h2

/-- **`ℛ` has norm `1` on `L²`.** -/
theorem graphNodeB_rieszNorm_two (hd : 0 < d) : graphNodeBRieszNorm d 2 = 1 := by
  refine le_antisymm (csInf_le (graphNodeB_rieszBounds_bddBelow d 2)
    (graphNodeB_one_mem_rieszBounds_two d)) ?_
  refine le_csInf ⟨1, graphNodeB_one_mem_rieszBounds_two d⟩ fun A hA => ?_
  obtain ⟨φ, hφ⟩ := graphNodeB_exists_testGrad_ne hd
  have h := hA.2 (graphNodeBTestGrad φ) (by
    rw [ENNReal.ofReal_ofNat]
    exact Lp.memLp _)
  rw [graphNodeB_riesz_of_testGrad, ENNReal.ofReal_ofNat,
    eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg] at h
  have h0 : eLpNorm (graphNodeBTestGrad φ) 2 volume ≠ 0 := fun h0 =>
    hφ ((Lp.eq_zero_iff_ae_eq_zero).mpr
      ((eLpNorm_eq_zero_iff two_ne_zero).mp h0))
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.1] at h2
  have h3 := ENNReal.toReal_pos h0 (Lp.eLpNorm_ne_top (graphNodeBTestGrad φ))
  exact le_of_mul_le_mul_right (by rwa [one_mul]) h3

/-! ### Riesz–Thorin -/

/-- The bilinear pairing on `ℂ^d`. -/
@[expose] noncomputable def graphNodeBBil (a b : GraphNodeBCVec d) : ℂ := ∑ i, a i * b i

theorem graphNodeB_norm_bil_le (a b : GraphNodeBCVec d) :
    ‖graphNodeBBil a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem graphNodeB_integrable_bil {f g : Vec d → GraphNodeBCVec d} {p q : ℝ≥0∞}
    [ENNReal.HolderTriple p q 1] (hf : MemLp f p volume) (hg : MemLp g q volume) :
    Integrable (fun x => graphNodeBBil (f x) (g x)) volume := by
  refine integrable_finsetSum _ fun i _ => ?_
  exact memLp_one_iff_integrable.mp
    ((graphNodeB_memLp_apply hf i).mul (graphNodeB_memLp_apply hg i))

/-- Hölder's inequality for the bilinear pairing. -/
theorem graphNodeB_norm_integral_bil_le {f g : Vec d → GraphNodeBCVec d} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume) :
    ‖∫ x, graphNodeBBil (f x) (g x)‖ ≤
      (∫ x, ‖f x‖ ^ p) ^ (1 / p) * (∫ x, ‖g x‖ ^ q) ^ (1 / q) := by
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x => norm_nonneg (f x))
    (Eventually.of_forall fun x => norm_nonneg (g x)) hf.norm hg.norm
  refine le_trans (norm_integral_le_of_norm_le ?_
    (Eventually.of_forall fun x => graphNodeB_norm_bil_le _ _)) h1
  let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  exact memLp_one_iff_integrable.mp (hf.norm.mul hg.norm)

/-- The analytic family `a ↦ |a|^w a/|a|`. -/
private noncomputable def graphNodeBPow (w : ℂ) (a : GraphNodeBCVec d) : GraphNodeBCVec d :=
  ((‖a‖ : ℂ) ^ w * (‖a‖ : ℂ)⁻¹) • a

private theorem graphNodeB_pow_zero (w : ℂ) : graphNodeBPow (d := d) w 0 = 0 :=
  smul_zero _

private theorem graphNodeB_norm_pow {w : ℂ} (hw : w.re ≠ 0) (a : GraphNodeBCVec d) :
    ‖graphNodeBPow w a‖ = ‖a‖ ^ w.re := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [graphNodeB_pow_zero, norm_zero, Real.zero_rpow hw]
  have h0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  unfold graphNodeBPow
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos h0, Complex.norm_real,
    norm_norm, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]

private theorem graphNodeB_pow_one (a : GraphNodeBCVec d) : graphNodeBPow 1 a = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact graphNodeB_pow_zero _
  have h0 : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr ha).ne'
  unfold graphNodeBPow
  rw [Complex.cpow_one, mul_inv_cancel₀ h0, one_smul]

private theorem graphNodeB_simple_memLp_map {H : SimpleFunc (Vec d) (GraphNodeBCVec d)}
    (hH : MemLp H 2 volume) (g : GraphNodeBCVec d → GraphNodeBCVec d) (hg : g 0 = 0)
    {p : ℝ≥0∞} : MemLp (H.map g) p volume := by
  have h := (SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).mp hH
  have h' : (H.map g).FinMeasSupp volume := h.map hg
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr (H.map g).aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hpt
  · exact (H.map g).memLp_top volume
  exact (SimpleFunc.memLp_iff_finMeasSupp hp0 hpt).mpr h'

theorem graphNodeB_simple_memLp {H : SimpleFunc (Vec d) (GraphNodeBCVec d)}
    (hH : MemLp H 2 volume) {p : ℝ≥0∞} : MemLp H p volume := by
  have h := graphNodeB_simple_memLp_map hH id rfl (p := p)
  rwa [show H.map id = H from SimpleFunc.ext fun _ => rfl] at h

/-- The finite expansion of `|H|^w H/|H|` for a simple field `H`. -/
private theorem graphNodeB_pow_expansion (H : SimpleFunc (Vec d) (GraphNodeBCVec d)) (w : ℂ)
    (x : Vec d) :
    graphNodeBPow w (H x) = ∑ a ∈ H.range, (‖a‖ : ℂ) ^ w •
      (H ⁻¹' {a}).indicator (fun _ => (‖a‖ : ℂ)⁻¹ • a) x := by
  rw [Finset.sum_eq_single (H x)]
  · rw [indicator_of_mem (show x ∈ H ⁻¹' {H x} from rfl), smul_smul]
    rfl
  · intro a _ ha
    rw [indicator_of_notMem (show x ∉ H ⁻¹' {a} from fun h => ha h.symm), smul_zero]
  · exact fun h => absurd (H.mem_range_self x) h

private theorem graphNodeB_piece_memLp {H : SimpleFunc (Vec d) (GraphNodeBCVec d)}
    (hH : MemLp H 2 volume) (a : GraphNodeBCVec d) :
    MemLp ((H ⁻¹' {a}).indicator fun _ => (‖a‖ : ℂ)⁻¹ • a) 2 volume := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [smul_zero, indicator_zero]
    exact MemLp.zero
  have h := (SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).mp hH
  exact memLp_indicator_const 2 (H.measurableSet_fiber a) _
    (Or.inr (SimpleFunc.finMeasSupp_iff.mp h a ha).ne)

/-- The three lines estimate for normalized simple fields (Riesz–Thorin). -/
theorem graphNodeB_thorin_normalized (hd : 0 < d) {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (hq : 2 < q) {H K : SimpleFunc (Vec d) (GraphNodeBCVec d)} (hH : MemLp H 2 volume)
    (hK : MemLp K 2 volume) (hH1 : ∫ x, ‖H x‖ ^ p = 1)
    (hK1 : ∫ x, ‖K x‖ ^ (p / (p - 1)) = 1) :
    ‖∫ x, graphNodeBBil (graphNodeBRiesz d (hH.toLp _) x) (K x)‖ ≤
      max 1 (graphNodeBRieszNorm d q) := by
  set M := max 1 (graphNodeBRieszNorm d q) with hM
  have hp0 : 0 < p := by linarith only [hp]
  have hq0 : 0 < q := by linarith only [hq]
  set p' : ℝ := p / (p - 1) with hp'
  set q' : ℝ := q / (q - 1) with hq'
  have hpc : p.HolderConjugate p' := Real.HolderConjugate.conjExponent (by linarith only [hp])
  have hqc : q.HolderConjugate q' := Real.HolderConjugate.conjExponent (by linarith only [hq])
  have hp'0 : 0 < p' := hpc.symm.pos
  have hq'0 : 0 < q' := hqc.symm.pos
  let α : ℂ → ℂ := fun z => (p : ℂ) * ((1 - z) / 2 + z / q)
  let β : ℂ → ℂ := fun z => (p' : ℂ) * ((1 - z) / 2 + z * (1 - (q : ℂ)⁻¹))
  have hαre (z : ℂ) : (α z).re = p * ((1 - z.re) / 2 + z.re / q) := by
    simp only [α, Complex.re_ofReal_mul, Complex.add_re, Complex.div_ofNat_re, Complex.sub_re,
      Complex.one_re, Complex.div_ofReal_re]
  have hβre (z : ℂ) : (β z).re = p' * ((1 - z.re) / 2 + z.re * (1 - q⁻¹)) := by
    have e : (1 - (q : ℂ)⁻¹) = ((1 - q⁻¹ : ℝ) : ℂ) := by push_cast; ring
    simp only [β, e, Complex.re_ofReal_mul, Complex.add_re, Complex.div_ofNat_re,
      Complex.sub_re, Complex.one_re, Complex.re_mul_ofReal]
  have hqinv : 0 < 1 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hq])
    linarith only [this]
  have hαpos (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) : 0 < (α z).re := by
    rw [hαre]
    refine mul_pos hp0 ?_
    rcases h1.eq_or_lt with h | h
    · rw [h, sub_self, zero_div, zero_add]
      exact div_pos one_pos hq0
    · exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr h) two_pos) (div_nonneg h0 hq0.le)
  have hβpos (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) : 0 < (β z).re := by
    rw [hβre]
    refine mul_pos hp'0 ?_
    rcases h1.eq_or_lt with h | h
    · rw [h, sub_self, zero_div, zero_add, one_mul]
      exact hqinv
    · exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr h) two_pos)
        (mul_nonneg h0 hqinv.le)
  let Hz (z : ℂ) := H.map (graphNodeBPow (α z))
  let Kz (z : ℂ) := K.map (graphNodeBPow (β z))
  have hHz (z : ℂ) (r : ℝ≥0∞) : MemLp (Hz z) r volume :=
    graphNodeB_simple_memLp_map hH _ (graphNodeB_pow_zero _)
  have hKz (z : ℂ) (r : ℝ≥0∞) : MemLp (Kz z) r volume :=
    graphNodeB_simple_memLp_map hK _ (graphNodeB_pow_zero _)
  let Φ : ℂ → ℂ := fun z =>
    ∫ x, graphNodeBBil (graphNodeBRiesz d ((hHz z 2).toLp _) x) (Kz z x)
  -- the finite expansion
  let U (a : GraphNodeBCVec d) : GraphNodeBL2 d := (graphNodeB_piece_memLp hH a).toLp _
  let v (b : GraphNodeBCVec d) : Vec d → GraphNodeBCVec d :=
    (K ⁻¹' {b}).indicator fun _ => (‖b‖ : ℂ)⁻¹ • b
  have hv (b : GraphNodeBCVec d) : MemLp (v b) 2 volume := graphNodeB_piece_memLp hK b
  let Mab (a b : GraphNodeBCVec d) : ℂ :=
    ∫ x, graphNodeBBil (graphNodeBRiesz d (U a) x) (v b x)
  have hexp (z : ℂ) : Φ z = ∑ a ∈ H.range, ∑ b ∈ K.range,
      (‖a‖ : ℂ) ^ α z * (‖b‖ : ℂ) ^ β z * Mab a b := by
    have hsum : (hHz z 2).toLp _ = ∑ a ∈ H.range, (‖a‖ : ℂ) ^ α z • U a := by
      refine Lp.ext ?_
      have h1 : ∀ᵐ x ∂(volume : Measure (Vec d)),
          (∑ a ∈ H.range, (‖a‖ : ℂ) ^ α z • U a : GraphNodeBL2 d) x =
            ∑ a ∈ H.range, (‖a‖ : ℂ) ^ α z •
              (H ⁻¹' {a}).indicator (fun _ => (‖a‖ : ℂ)⁻¹ • a) x := by
        have h2 := Lp.coeFn_finsetSum H.range fun a => (‖a‖ : ℂ) ^ α z • U a
        have h3 : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ a ∈ H.range,
            ((‖a‖ : ℂ) ^ α z • U a : GraphNodeBL2 d) x = (‖a‖ : ℂ) ^ α z •
              (H ⁻¹' {a}).indicator (fun _ => (‖a‖ : ℂ)⁻¹ • a) x := by
          refine (eventually_all_finset H.range).mpr fun a _ => ?_
          filter_upwards [Lp.coeFn_smul ((‖a‖ : ℂ) ^ α z) (U a),
            (graphNodeB_piece_memLp hH a).coeFn_toLp] with x e1 e2
          rw [e1, Pi.smul_apply, e2]
        filter_upwards [h2, h3] with x e1 e2
        rw [e1, Finset.sum_apply]
        exact Finset.sum_congr rfl e2
      filter_upwards [h1, (hHz z 2).coeFn_toLp] with x e1 e2
      rw [e1, e2]
      exact graphNodeB_pow_expansion H (α z) x
    have hR : graphNodeBRiesz d ((hHz z 2).toLp _) =
        ∑ a ∈ H.range, (‖a‖ : ℂ) ^ α z • graphNodeBRiesz d (U a) := by
      rw [hsum, map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    have hpt : ∀ᵐ x ∂(volume : Measure (Vec d)),
        graphNodeBBil (graphNodeBRiesz d ((hHz z 2).toLp _) x) (Kz z x) =
          ∑ a ∈ H.range, ∑ b ∈ K.range, (‖a‖ : ℂ) ^ α z * (‖b‖ : ℂ) ^ β z *
            graphNodeBBil (graphNodeBRiesz d (U a) x) (v b x) := by
      have h2 := Lp.coeFn_finsetSum H.range fun a =>
        (‖a‖ : ℂ) ^ α z • graphNodeBRiesz d (U a)
      have h3 : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ a ∈ H.range,
          ((‖a‖ : ℂ) ^ α z • graphNodeBRiesz d (U a) : GraphNodeBL2 d) x =
            (‖a‖ : ℂ) ^ α z • graphNodeBRiesz d (U a) x := by
        exact (eventually_all_finset H.range).mpr fun a _ => Lp.coeFn_smul _ _
      filter_upwards [h2, h3] with x e1 e2
      have e3 : graphNodeBRiesz d ((hHz z 2).toLp _) x =
          ∑ a ∈ H.range, (‖a‖ : ℂ) ^ α z • graphNodeBRiesz d (U a) x := by
        rw [hR, e1, Finset.sum_apply]
        exact Finset.sum_congr rfl e2
      have e4 : Kz z x = ∑ b ∈ K.range, (‖b‖ : ℂ) ^ β z • v b x :=
        graphNodeB_pow_expansion K (β z) x
      rw [e3, e4]
      unfold graphNodeBBil
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hI (a b : GraphNodeBCVec d) : Integrable (fun x =>
        (‖a‖ : ℂ) ^ α z * (‖b‖ : ℂ) ^ β z *
          graphNodeBBil (graphNodeBRiesz d (U a) x) (v b x)) volume :=
      (graphNodeB_integrable_bil (p := 2) (q := 2) (Lp.memLp _) (hv b)).const_mul _
    change ∫ x, graphNodeBBil (graphNodeBRiesz d ((hHz z 2).toLp _) x) (Kz z x) = _
    rw [integral_congr_ae hpt, integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => hI a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hI a b]
    exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  -- differentiability and boundedness
  have hdiffpow (c : ℂ → ℂ) (hc : Differentiable ℂ c) (r : ℝ)
      (hcr : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 0 < (c z).re) :
      DiffContOnCl ℂ (fun z => (r : ℂ) ^ c z) (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    rcases eq_or_ne r 0 with rfl | hr
    · have hz : EqOn (fun z => ((0 : ℝ) : ℂ) ^ c z) (fun _ => 0)
          (closure (Complex.HadamardThreeLines.verticalStrip 0 1)) := by
        intro z hz
        have hsub : closure (Complex.HadamardThreeLines.verticalStrip 0 1) ⊆
            Complex.re ⁻¹' Icc 0 1 :=
          closure_minimal (preimage_mono Ioo_subset_Icc_self)
            (isClosed_Icc.preimage Complex.continuous_re)
        have h := hsub hz
        have hne : c z ≠ 0 := fun h0 => by
          have := hcr z h.1 h.2
          rw [h0, Complex.zero_re] at this
          exact lt_irrefl _ this
        change ((0 : ℝ) : ℂ) ^ c z = 0
        rw [Complex.ofReal_zero, Complex.zero_cpow hne]
      exact ⟨(differentiableOn_const (0 : ℂ)).congr fun w hw => hz (subset_closure hw),
        continuousOn_const.congr hz⟩
    · have h : Differentiable ℂ fun z => (r : ℂ) ^ c z :=
        hc.const_cpow (Or.inl (by exact_mod_cast hr))
      exact h.diffContOnCl
  have hαd : Differentiable ℂ α := by
    unfold α
    fun_prop
  have hβd : Differentiable ℂ β := by
    unfold β
    fun_prop
  have hΦ : Φ = fun z => ∑ a ∈ H.range, ∑ b ∈ K.range,
      (‖a‖ : ℂ) ^ α z * (‖b‖ : ℂ) ^ β z * Mab a b := funext hexp
  have hdc : DiffContOnCl ℂ Φ (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    have hterm (a b : GraphNodeBCVec d) : DiffContOnCl ℂ
        (fun z => (‖a‖ : ℂ) ^ α z * (‖b‖ : ℂ) ^ β z * Mab a b)
        (Complex.HadamardThreeLines.verticalStrip 0 1) := by
      have h1 := hdiffpow α hαd ‖a‖ hαpos
      have h2 := hdiffpow β hβd ‖b‖ hβpos
      exact ⟨(h1.1.mul h2.1).mul_const _, (h1.2.mul h2.2).mul continuousOn_const⟩
    rw [hΦ]
    have hfin (s : Finset (GraphNodeBCVec d)) (f : GraphNodeBCVec d → ℂ → ℂ)
        (hf : ∀ a ∈ s, DiffContOnCl ℂ (f a) (Complex.HadamardThreeLines.verticalStrip 0 1)) :
        DiffContOnCl ℂ (fun z => ∑ a ∈ s, f a z)
          (Complex.HadamardThreeLines.verticalStrip 0 1) :=
      ⟨DifferentiableOn.fun_sum fun a ha => (hf a ha).1,
        continuousOn_finsetSum _ fun a ha => (hf a ha).2⟩
    exact hfin _ _ fun a _ => hfin _ _ fun b _ => hterm a b
  have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    have hpowbd (r : ℝ) (hr : 0 ≤ r) (c : ℂ → ℂ) (P : ℝ)
        (hc : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 0 < (c z).re ∧ (c z).re ≤ P) (z : ℂ)
        (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) : ‖(r : ℂ) ^ c z‖ ≤ max 1 r ^ P := by
      obtain ⟨hpos, hle⟩ := hc z h0 h1
      rcases hr.eq_or_lt with h | h
      · have hne : c z ≠ 0 := fun h0 => by
          rw [h0, Complex.zero_re] at hpos
          exact lt_irrefl _ hpos
        rw [← h, Complex.ofReal_zero, Complex.zero_cpow hne, norm_zero]
        exact Real.rpow_nonneg (le_max_of_le_left zero_le_one) _
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos h]
        exact (Real.rpow_le_rpow h.le (le_max_right 1 r) hpos.le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 r) hle)
    have hαle (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) :
        0 < (α z).re ∧ (α z).re ≤ p * 1 := by
      refine ⟨hαpos z h0 h1, ?_⟩
      rw [hαre]
      refine mul_le_mul_of_nonneg_left ?_ hp0.le
      have h2 : z.re / q ≤ z.re / 2 := div_le_div_of_nonneg_left h0 two_pos hq.le
      linarith only [h2]
    have hβle (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) :
        0 < (β z).re ∧ (β z).re ≤ p' * 1 := by
      refine ⟨hβpos z h0 h1, ?_⟩
      rw [hβre]
      refine mul_le_mul_of_nonneg_left ?_ hp'0.le
      have h2 : z.re * (1 - q⁻¹) ≤ z.re := mul_le_of_le_one_right h0
        (sub_le_self _ (inv_nonneg.mpr hq0.le))
      linarith only [h2, h1]
    refine ⟨∑ a ∈ H.range, ∑ b ∈ K.range,
      max 1 ‖a‖ ^ (p * 1) * max 1 ‖b‖ ^ (p' * 1) * ‖Mab a b‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖Φ z‖ ≤ _
    rw [hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul
      (hpowbd ‖a‖ (norm_nonneg _) α _ hαle z hz.1 hz.2)
      (hpowbd ‖b‖ (norm_nonneg _) β _ hβle z hz.1 hz.2) (norm_nonneg _)
      (Real.rpow_nonneg (le_max_of_le_left zero_le_one) _)) (norm_nonneg _)
  -- the two boundary lines
  have hnorm (F : SimpleFunc (Vec d) (GraphNodeBCVec d)) (w : ℂ) (hw : w.re ≠ 0) (r s : ℝ)
      (hrs : w.re * r = s) :
      ∫ x, ‖F.map (graphNodeBPow w) x‖ ^ r = ∫ x, ‖F x‖ ^ s := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖graphNodeBPow w (F x)‖ ^ r = _
    rw [graphNodeB_norm_pow hw, ← Real.rpow_mul (norm_nonneg _), hrs]
  have h2c : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hline0 : ∀ z ∈ Complex.re ⁻¹' {0}, ‖Φ z‖ ≤ M := by
    intro z hz
    have hz0 : z.re = 0 := hz
    have ha : (α z).re * 2 = p := by rw [hαre, hz0]; ring
    have hb : (β z).re * 2 = p' := by rw [hβre, hz0]; ring
    have hane : (α z).re ≠ 0 := (hαpos z hz0.ge (by rw [hz0]; exact zero_le_one)).ne'
    have hbne : (β z).re ≠ 0 := (hβpos z hz0.ge (by rw [hz0]; exact zero_le_one)).ne'
    have hHn : ∫ x, ‖Hz z x‖ ^ (2 : ℝ) = 1 := (hnorm H _ hane 2 p ha).trans hH1
    have hKn : ∫ x, ‖Kz z x‖ ^ (2 : ℝ) = 1 := (hnorm K _ hbne 2 p' hb).trans hK1
    have h := graphNodeB_norm_integral_bil_le h2c
      (f := graphNodeBRiesz d ((hHz z 2).toLp _)) (g := Kz z)
      (by rw [ENNReal.ofReal_ofNat]; exact Lp.memLp _)
      (hKz z _)
    refine h.trans ?_
    rw [hKn, Real.one_rpow, mul_one]
    have hsq (F : GraphNodeBL2 d) : ∫ x, ‖F x‖ ^ (2 : ℝ) = ‖F‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Real.rpow_two]
        exact (real_inner_self_eq_norm_sq _).symm
    have h1 : ‖(hHz z 2).toLp _‖ ^ 2 = 1 := by
      rw [← hsq, ← hHn]
      refine integral_congr_ae ?_
      filter_upwards [(hHz z 2).coeFn_toLp] with x hx
      rw [hx]
    have h2 : ∫ x, ‖graphNodeBRiesz d ((hHz z 2).toLp _) x‖ ^ (2 : ℝ) ≤ 1 := by
      rw [hsq, ← h1]
      exact pow_le_pow_left₀ (norm_nonneg _) (graphNodeB_riesz_norm_le _) 2
    exact (Real.rpow_le_one (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) h2
      (by norm_num)).trans (le_max_left _ _)
  have hline1 : ∀ z ∈ Complex.re ⁻¹' {1}, ‖Φ z‖ ≤ M := by
    intro z hz
    have hz1 : z.re = 1 := hz
    have ha : (α z).re * q = p := by
      rw [hαre, hz1, sub_self, zero_div, zero_add]
      field_simp
    have hb : (β z).re * q' = p' := by
      rw [hβre, hz1, sub_self, zero_div, zero_add, one_mul, hq']
      have : q - 1 ≠ 0 := by linarith only [hq]
      field_simp
    have hane : (α z).re ≠ 0 := (hαpos z (by rw [hz1]; exact zero_le_one) hz1.le).ne'
    have hbne : (β z).re ≠ 0 := (hβpos z (by rw [hz1]; exact zero_le_one) hz1.le).ne'
    have hHn : ∫ x, ‖Hz z x‖ ^ q = 1 := (hnorm H _ hane q p ha).trans hH1
    have hKn : ∫ x, ‖Kz z x‖ ^ q' = 1 := (hnorm K _ hbne q' p' hb).trans hK1
    have hA := graphNodeB_rieszNorm_mem (graphNodeB_rieszBounds_nonempty (d := d) hd hq.le)
    have hGq : MemLp ((hHz z 2).toLp _ : GraphNodeBL2 d) (ENNReal.ofReal q) volume :=
      (hHz z _).ae_eq (hHz z 2).coeFn_toLp.symm
    have hb' := hA.2 _ hGq
    have hRq : MemLp (graphNodeBRiesz d ((hHz z 2).toLp _)) (ENNReal.ofReal q) volume :=
      hb'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGq.eLpNorm_lt_top)
    have h := graphNodeB_norm_integral_bil_le hqc
      (f := graphNodeBRiesz d ((hHz z 2).toLp _)) (g := Kz z) hRq (hKz z _)
    refine h.trans ?_
    rw [hKn, Real.one_rpow, mul_one]
    have hq0' : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
    have hrepr {F : Vec d → GraphNodeBCVec d} (hF : MemLp F (ENNReal.ofReal q) volume) :
        eLpNorm F (ENNReal.ofReal q) volume =
          ENNReal.ofReal ((∫ x, ‖F x‖ ^ q) ^ (1 / q)) := by
      rw [hF.eLpNorm_eq_integral_rpow_norm hq0' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hq0.le, one_div]
    have h1 : eLpNorm ((hHz z 2).toLp _ : GraphNodeBL2 d) (ENNReal.ofReal q) volume = 1 := by
      rw [eLpNorm_congr_ae (hHz z 2).coeFn_toLp, hrepr (hHz z _), hHn, Real.one_rpow,
        ENNReal.ofReal_one]
    rw [h1, mul_one, hrepr hRq] at hb'
    exact ((ENNReal.ofReal_le_ofReal_iff hA.1).mp hb').trans (le_max_right _ _)
  -- three lines
  set θ : ℝ := (1 / 2 - 1 / p) / (1 / 2 - 1 / q) with hθ
  have hden : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt two_pos hq)
  have hθ0 : 0 ≤ θ :=
    div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le two_pos hp)) hden.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hden]
    have := one_div_le_one_div_of_le hp0 hpq
    linarith only [this]
  have hkey : (1 - θ) / 2 + θ / q = 1 / p := by
    have h : θ * (1 / 2 - 1 / q) = 1 / 2 - 1 / p := div_mul_cancel₀ _ hden.ne'
    have e : (1 - θ) / 2 + θ / q = 1 / 2 - θ * (1 / 2 - 1 / q) := by ring
    rw [e, h]
    ring
  have hα1 : α (θ : ℂ) = 1 := by
    have h : p * ((1 - θ) / 2 + θ / q) = 1 := by
      rw [hkey]
      field_simp
    have := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at this
    exact this
  have hβ1 : β (θ : ℂ) = 1 := by
    have h : p' * ((1 - θ) / 2 + θ * (1 - q⁻¹)) = 1 := by
      have e : (1 - θ) / 2 + θ * (1 - q⁻¹) = 1 - ((1 - θ) / 2 + θ / q) := by ring
      rw [e, hkey, hp']
      have : p - 1 ≠ 0 := by linarith only [hp]
      field_simp
    have := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at this
    exact this
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ
    (z := (θ : ℂ)) (a := M) (b := M)
    (show (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 from
      ⟨by simpa using hθ0, by simpa using hθ1⟩) hdc hbdd hline0 hline1
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [← Real.rpow_add hM0] at h3
  simp only [Complex.ofReal_re, sub_add_cancel, Real.rpow_one] at h3
  have hfin : Φ θ = ∫ x, graphNodeBBil (graphNodeBRiesz d (hH.toLp _) x) (K x) := by
    have e1 : (hHz (θ : ℂ) 2).toLp _ = hH.toLp _ := by
      refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
      change graphNodeBPow (α θ) (H x) = H x
      rw [hα1, graphNodeB_pow_one]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e2 : Kz (θ : ℂ) x = K x := by
      change graphNodeBPow (β θ) (K x) = K x
      rw [hβ1, graphNodeB_pow_one]
    change graphNodeBBil (graphNodeBRiesz d ((hHz (θ : ℂ) 2).toLp _) x) (Kz (θ : ℂ) x) = _
    rw [e1, e2]
  rwa [hfin] at h3

end IsotropicDrift.GraphNodesB

end
