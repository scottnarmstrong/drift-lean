/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.WeightedCurrentGraph
public import IsotropicDrift.Foundations.Bogovskii.RayEvaluation
import IsotropicDrift.Foundations.Bogovskii.CurrentKernel
import IsotropicDrift.Foundations.Bogovskii.FiniteMeasureLp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Identification of the ray evaluation with the completed graph

Evaluation of the explicit kernel is continuous in the input
on each fibre. A subsequence in the value coordinate identifies it
with the zero-boundary Sobolev completion almost everywhere.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private noncomputable def rayEvaluationLinear {d : ℕ} {q : ℝ} {U : Set (Vec d)}
    {K : Vec d → ℝ}
    (hK : ∀ f : ScalarLp U (ENNReal.ofReal q), IntegrableOn (fun z => K z * f z) U) :
    ScalarLp U (ENNReal.ofReal q) →ₗ[ℝ] ℝ where
  toFun f := ∫ z in U, K z * f z
  map_add' f g := by
    have he : (fun z => K z * (f + g) z) =ᵐ[volumeOn U]
        (fun z => K z * f z + K z * g z) := by
      filter_upwards [Lp.coeFn_add f g] with z hz
      rw [hz, Pi.add_apply, mul_add]
    exact (integral_congr_ae he).trans (integral_add (hK f) (hK g))
  map_smul' k f := by
    have he : (fun z => K z * (k • f) z) =ᵐ[volumeOn U] (fun z => k * (K z * f z)) := by
      filter_upwards [Lp.coeFn_smul k f] with z hz
      rw [hz, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact (integral_congr_ae he).trans (integral_const_mul k _)

/-- A bounded pointwise ray evaluation is continuous on the scalar
Lebesgue space, with its usual norm. -/
theorem continuous_rayEvaluation {d : ℕ} {q : ℝ} {U : Set (Vec d)}
    [Fact (1 ≤ ENNReal.ofReal q)] {K : Vec d → ℝ} {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hK : ∀ f : ScalarLp U (ENNReal.ofReal q),
      IntegrableOn (fun z => K z * f z) U ∧
      ‖∫ z in U, K z * f z‖ₑ ≤ A * eLpNorm f (ENNReal.ofReal q) (volumeOn U)) :
    Continuous (fun f : ScalarLp U (ENNReal.ofReal q) => ∫ z in U, K z * f z) := by
  let L := rayEvaluationLinear (fun f => (hK f).1)
  have hL (f : ScalarLp U (ENNReal.ofReal q)) : ‖L f‖ ≤ A.toReal * ‖f‖ := by
    change ‖∫ z in U, K z * f z‖ ≤ _
    rw [Lp.norm_def, ← ENNReal.toReal_mul, ← toReal_enorm]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hA (Lp.eLpNorm_ne_top f)) (hK f).2
  exact (L.mkContinuous A.toReal hL).continuous

/-- The weighted current of rough data has the explicit round-kernel
value as its Sobolev representative, at every finite exponent (q>d). -/
theorem exists_roundRayValue_graph {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : (d : ℝ) < q)
    {c : Vec d} {R : ℝ} (hR : 0 < R)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall c R) (i : Fin d) :
    let U := euclideanBall c R
    let hU := isOpen_euclideanBall c R
    let p := ENNReal.ofReal q
    letI : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by
      have := (show (2 : ℝ) ≤ d by exact_mod_cast hd)
      linarith)⟩
    ∃ (C : ℝ) (T : ScalarLp U p →L[ℝ] W10pGraph (p := p) hU),
      0 ≤ C ∧ (∀ f, ‖T f‖ ≤ C * ‖f‖) ∧ ∀ f : ScalarLp U p,
        (⇑((T f).1.1.1) : Vec d → ℝ) =ᵐ[volumeOn U]
          fun x => ∫ z in U, roundHomotopyKernel θ x z i * f z := by
  let U := euclideanBall c R
  let p := ENNReal.ofReal q
  have hq₂ : 2 < q := (show (2 : ℝ) ≤ d by exact_mod_cast hd).trans_lt hq
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let D := isOpenBoundedConvexDomain_euclideanBall c hR
  have hUf : volume U ≠ ⊤ := D.isSobolevRegularDomain.volume_lt_top.ne
  let M := R + vecEuclideanNorm c
  have hXM (x : Vec d) (hx : x ∈ U) (j : Fin d) : |x j| ≤ M := by
    have hr := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
    refine (abs_apply_le_vecEuclideanNorm x j).trans ?_
    have h := vecEuclideanNorm_add_le (x - c) c
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add_left hr.le _)
  have ha : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
  have hai : IntegrableOn (fun s : ℝ => 1 - s) (Ioc 0 1) :=
    (ha.continuousOn.intervalIntegrable_of_Icc zero_le_one).1
  have hab (s : ℝ) (hs : s ∈ Ioc 0 1) : |1 - s| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    linarith [hs.1]
  obtain ⟨C, T, hC, hT, hφ⟩ := exists_weightedAffineCurrent_graph (by omega) hq₂ D
    (hasEuclideanDiameterLE_euclideanBall c hR) (by positivity)
    (add_nonneg hR.le (vecEuclideanNorm_nonneg _)) hXM hθ hθc hθs ha.measurable hai hab i
  refine ⟨C, T, hC, hT, ?_⟩
  obtain ⟨A, hA, hEval⟩ := exists_rayEvaluation_bound hd hq hR hθ hθc hθs i
  let Q := (w10pValueCLM D.isOpen p).comp T
  have hAgree (φ : WeakTestFunction U) :
      (⇑(Q (φ.toScalarLp p)) : Vec d → ℝ) =ᵐ[volumeOn U]
        fun x => ∫ z in U, roundHomotopyKernel θ x z i * φ.toScalarLp p z := by
    have hInt (v : Vec d → ℝ) (hv : Continuous v) (hvc : HasCompactSupport v) (j : Fin d) :
        Integrable (fun z => v z * z j) :=
      (hv.mul (continuous_apply j)).integrable_of_hasCompactSupport hvc.mul_right
    have H := weightedAffineCurrent_ae_eq_integral_roundHomotopyKernel hd
      φ.contDiff.continuous.measurable (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      hθ.continuous.measurable (hθ.continuous.integrable_of_hasCompactSupport hθc)
      (hInt _ φ.contDiff.continuous φ.hasCompactSupport) (hInt _ hθ.continuous hθc)
    change (⇑((w10pValueCLM D.isOpen p) (T (φ.toScalarLp p))) : Vec d → ℝ) =ᵐ[volumeOn U] _
    rw [w10pValueCLM_apply]
    filter_upwards [hφ φ, ae_restrict_of_ae (s := U) H] with x hx hkernel
    rw [hx, congrFun hkernel i,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun z hz =>
        show φ z * roundHomotopyKernel θ x z i = 0 by
          rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport
            (fun h => hz (φ.tsupport_subset h)), zero_mul])]
    apply integral_congr_ae
    filter_upwards [φ.coeFn_toScalarLp p] with z hz
    rw [hz, mul_comm]
  intro f
  have hf := denseRange_weakTest_toScalarLp (p := p) D.isOpen hUf ENNReal.ofReal_ne_top f
  obtain ⟨v, hv, htv⟩ := mem_closure_iff_seq_limit.mp hf
  choose φ hφeq using hv
  have htφ : Tendsto (fun n => (φ n).toScalarLp p) atTop (𝓝 f) := by
    simp only [hφeq]
    exact htv
  have htQ := Q.continuous.continuousAt.tendsto.comp htφ
  obtain ⟨ns, hns, hn⟩ := (tendstoInMeasure_of_tendsto_Lp htQ).exists_seq_tendsto_ae
  have hQf : Q f = (T f).1.1.1 := w10pValueCLM_apply D.isOpen p _
  rw [← hQf]
  filter_upwards [hn, ae_all_iff.mpr (fun n => hAgree (φ (ns n))), ae_restrict_mem D.isOpen.measurableSet]
    with x hx haEq hxU
  have hcont := continuous_rayEvaluation hA (fun g => hEval x hxU (Lp.memLp g))
  have hx' := hcont.continuousAt.tendsto.comp (htφ.comp hns.tendsto_atTop)
  exact tendsto_nhds_unique (hx.congr (fun n => haEq n)) hx'

end IsotropicDrift.Foundations.Bogovskii
