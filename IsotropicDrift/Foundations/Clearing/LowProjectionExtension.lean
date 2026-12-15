/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Energy
import PDEFoundation.Sobolev.W1p.RepresentativeGraph
import PDEFoundation.Sobolev.W1p.Mean
import PDEFoundation.Sobolev.H1.GraphPairing
import PDEFoundation.PDE.DirichletGradientConvergence
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.Holder

/-! # Extending the energy Neumann solve to the lower Lebesgue exponent -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Clearing

open PDE Neumann

variable {d : ℕ} {U : Set (Vec d)}

private def lowerH1 [IsFiniteMeasure (volumeOn U)] {p : ℝ≥0∞} (hp : p ≤ 2)
    (u : H1Function U) : W1pFunction U p :=
  ⟨u.toFun, u.grad, u.memL2.mono_exponent hp, fun i => (u.gradMemL2 i).mono_exponent hp,
    u.toW1pFunction.hasWeakGradient⟩

private theorem energy_sub {u v : H1Function U} {F G : Vec d → Vec d}
    (hu : IsWeakSolution u 0 F) (hv : IsWeakSolution v 0 G) :
    IsWeakSolution (u - v) 0 (F - G) := by
  refine ⟨MemLp.zero, fun i => (hu.2.1 i).sub (hv.2.1 i), ?_⟩
  intro w
  have hu' := hu.2.2 w
  have hv' := hv.2.2 w
  simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add] at hu' hv' ⊢
  have he (a b z : Vec d) : vecDot (a - b) z = vecDot a z - vecDot b z := by
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp only [H1Function.sub_grad, Pi.sub_apply, he]
  rw [integral_sub (integrableOn_vecDot_of_memVectorL2On u.gradMemL2 w.gradMemL2)
      (integrableOn_vecDot_of_memVectorL2On v.gradMemL2 w.gradMemL2),
    integral_sub (integrableOn_vecDot_of_memVectorL2On hu.2.1 w.gradMemL2)
      (integrableOn_vecDot_of_memVectorL2On hv.2.1 w.gradMemL2), hu', hv']

private theorem h1_sub_meanZero [IsFiniteMeasure (volumeOn U)] {u v : H1Function U}
    (hu : MeanZeroOn U u) (hv : MeanZeroOn U v) : MeanZeroOn U (u - v) := by
  change (∫ x in U, u x - v x) = 0
  rw [integral_sub (u.memL2.integrable (by norm_num)) (v.memL2.integrable (by norm_num)),
    show (∫ x in U, u x) = 0 from hu, show (∫ x in U, v x) = 0 from hv, sub_zero]

private theorem graph_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (v w : W1pFunction U p) :
    (v - w).toW1pGraph = v.toW1pGraph - w.toW1pGraph := by
  apply Subtype.ext
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [(v - w).coeFn_toW1pGraph_fst, Lp.coeFn_sub v.toW1pGraph.1.1 w.toW1pGraph.1.1,
      v.coeFn_toW1pGraph_fst, w.coeFn_toW1pGraph_fst] with x h₁ h₂ hv hw
    change (v - w).toW1pGraph.1.1 x =
      (v.toW1pGraph.1.1 - w.toW1pGraph.1.1) x
    rw [h₁, h₂]
    simp only [Pi.sub_apply, hv, hw]
    rfl
  · apply Lp.ext
    filter_upwards [(v - w).coeFn_toW1pGraph_snd, Lp.coeFn_sub v.toW1pGraph.1.2 w.toW1pGraph.1.2,
      v.coeFn_toW1pGraph_snd, w.coeFn_toW1pGraph_snd] with x h₁ h₂ hv hw
    change (v - w).toW1pGraph.1.2 x =
      (v.toW1pGraph.1.2 - w.toW1pGraph.1.2) x
    rw [h₁, h₂]
    simp only [Pi.sub_apply, hv, hw]
    rfl

private noncomputable def fromGraph {p : ℝ≥0∞} [Fact (1 ≤ p)] (z : W1pGraph U p) : W1pFunction U p where
  toFun := z.1.1
  grad := fun x => (z.1.2 x).toVec
  memLp := Lp.memLp _
  gradMemLp := gradMemLpOn_iff_memLp_toHilbertVecField.mpr (by
    change MemLp (fun x => ((z.1.2 x).toVec).toHilbertVec) p (volumeOn U)
    simpa only [Vec.toHilbertVec_toVec] using Lp.memLp z.1.2)
  hasWeakGradient := fun i => hasWeakPartialDerivOn_iff_forall_testFunction.mpr fun φ =>
    by
      have h := (mem_weakGradientGraph_iff_integral z.1).mp z.2 i φ
      change _ = -∫ x, (z.1.2 x).ofLp i * φ.toFun x ∂volumeOn U
      linarith only [h]

private theorem pairing_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (a : HilbertVectorLp U p) (b : HilbertVectorLp U q)
    {F G : Vec d → Vec d}
    (ha : ⇑a =ᵐ[volumeOn U] toHilbertVecField F)
    (hb : ⇑b =ᵐ[volumeOn U] toHilbertVecField G) :
    (innerSL ℝ).lpPairing (volumeOn U) p q a b =
      ∫ x in U, vecDot (F x) (G x) := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ha, hb] with x hx hy
  rw [hx, hy, innerSL_apply_apply]
  exact inner_toHilbertVec_eq_vecDot _ _

/-- The dense energy solutions extend to all lower-exponent data
(Section 8). The potential is recovered in the closed graph
of the weak gradient using the centered Poincaré inequality. -/
theorem exists_low_neumann_projection (hU₀ : 0 < volume U) (hUt : volume U < ∞)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) (L C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hP : ∀ v : W1pFunction U (ENNReal.ofReal p), MeanZeroOn U v →
      (eLpNormOn U (ENNReal.ofReal p) v).toReal ≤
        L * (euclideanFieldELpNormOn U (ENNReal.ofReal p) v.grad).toReal)
    (hSolve : ∀ F : Vec d → Vec d, GradMemLpOn U 2 F →
      ∃ u : H1Function U, MeanZeroOn U u ∧ IsWeakSolution u 0 F)
    (hBd : ∀ (F : Vec d → Vec d) (u : H1Function U), IsWeakSolution u 0 F →
      euclideanFieldELpNormOn U (ENNReal.ofReal p) u.grad ≤
        ENNReal.ofReal C * euclideanFieldELpNormOn U (ENNReal.ofReal p) F)
    {Y : Vec d → Vec d} (hY : GradMemLpOn U (ENNReal.ofReal p) Y) :
    ∃ w : W1pFunction U (ENNReal.ofReal p), MeanZeroOn U w ∧
      (∀ v : W1pFunction U (ENNReal.ofReal (Real.conjExponent p)),
        (∫ x in U, vecDot (w.grad x) (v.grad x)) = ∫ x in U, vecDot (Y x) (v.grad x)) ∧
      euclideanFieldELpNormOn U (ENNReal.ofReal p) w.grad ≤
        ENNReal.ofReal C * euclideanFieldELpNormOn U (ENNReal.ofReal p) Y := by
  classical
  let μ := volumeOn U
  let P := ENNReal.ofReal p
  let q := Real.conjExponent p
  let Q := ENNReal.ofReal q
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hUt.ne
  let _ : Fact (1 ≤ P) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hpq := Real.HolderConjugate.conjExponent hp
  let _ : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  let _ := hpq.ennrealOfReal
  have hpE : P ≤ (2 : ℝ≥0∞) := by
    simpa only [P, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp₂
  have hqE : (2 : ℝ≥0∞) ≤ Q := by
    have he : 2 ≤ q := (le_div_iff₀ hpq.sub_one_pos).mpr (by linarith only [hp₂])
    simpa only [Q, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal he
  let y := hY.toHilbertVectorLp
  have hy := Lp.memLp y
  have hym := (Lp.stronglyMeasurable y).measurable
  let s (n : ℕ) : SimpleFunc (Vec d) (HilbertVec d) :=
    SimpleFunc.approxOn y hym (Set.range y ∪ {0}) 0 (by simp) n
  have hs (n : ℕ) : MemLp (s n) P μ := SimpleFunc.memLp_approxOn_range hym hy n
  let b (n : ℕ) := (hs n).toLp (s n)
  have hT : Tendsto b atTop (𝓝 y) := by
    have ht := SimpleFunc.tendsto_approxOn_range_Lp ENNReal.ofReal_ne_top hym hy
    rwa [Lp.toLp_coeFn y hy] at ht
  let Yₙ (n : ℕ) (x : Vec d) := (s n x).toVec
  have hY₂ (n : ℕ) : GradMemLpOn U 2 (Yₙ n) := by
    apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
    change MemLp (fun x => ((s n x).toVec).toHilbertVec) 2 μ
    simp only [Vec.toHilbertVec_toVec]
    exact (s n).memLp_of_isFiniteMeasure 2 μ
  have hb (n : ℕ) : ⇑(b n) =ᵐ[μ] toHilbertVecField (Yₙ n) := by
    have he := (hs n).coeFn_toLp
    change ⇑(b n) =ᵐ[μ] (fun x => ((s n x).toVec).toHilbertVec)
    simpa only [Vec.toHilbertVec_toVec] using he
  choose u hMean hSol using fun n => hSolve (Yₙ n) (hY₂ n)
  let w n := lowerH1 hpE (u n)
  let W n := (w n).toW1pGraph
  have hNormGrad (n : ℕ) : ‖(W n).1.2‖ ≤ C * ‖b n‖ := by
    have h := hBd (Yₙ n) (u n) (hSol n)
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((GradMemLpOn.memLp_vecEuclideanNorm (fun i => (hY₂ n i).mono_exponent hpE))).eLpNorm_ne_top) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at he
    have hbn : ‖b n‖ = (euclideanFieldELpNormOn U P (Yₙ n)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hb n)]
      exact congrArg ENNReal.toReal (eLpNorm_toHilbertVecField_eq μ P (Yₙ n)
        ((aemeasurable_pi_iff.mpr fun i => ((hY₂ n i).mono_exponent hpE).aemeasurable).aestronglyMeasurable))
    rw [hbn]
    exact (GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm (w n).gradMemLp).trans_le he
  let L' := max L 1 * C
  have hL' : 0 ≤ L' := mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)) hC
  have hDiff (n m : ℕ) : ‖W n - W m‖ ≤ L' * ‖b n - b m‖ := by
    let z := w n - w m
    have hz : z.toW1pGraph = W n - W m := graph_sub (w n) (w m)
    have h0 : MeanZeroOn U z := h1_sub_meanZero (hMean n) (hMean m)
    have hD := energy_sub (hSol n) (hSol m)
    have h := hBd _ _ hD
    have hYnm : GradMemLpOn U P (Yₙ n - Yₙ m) :=
      fun i => ((hY₂ n i).sub (hY₂ m i)).mono_exponent hpE
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hYnm.memLp_vecEuclideanNorm.eLpNorm_ne_top) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at he
    have hbn : ‖b n - b m‖ = (euclideanFieldELpNormOn U P (Yₙ n - Yₙ m)).toReal := by
      have heq : ⇑(b n - b m) =ᵐ[μ] toHilbertVecField (Yₙ n - Yₙ m) := by
        filter_upwards [Lp.coeFn_sub (b n) (b m), hb n, hb m] with x hx hn hm
        rw [hx, Pi.sub_apply, hn, hm]
        ext i
        rfl
      rw [Lp.norm_def, eLpNorm_congr_ae heq]
      exact congrArg ENNReal.toReal (eLpNorm_toHilbertVecField_eq μ P _
        ((aemeasurable_pi_iff.mpr fun i => (hYnm i).aemeasurable).aestronglyMeasurable))
    have hgrad : ‖z.toW1pGraph.1.2‖ ≤ C * ‖b n - b m‖ := by
      rw [hbn]
      exact (GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm z.gradMemLp).trans_le he
    have hval : ‖z.toW1pGraph.1.1‖ ≤ L * ‖z.toW1pGraph.1.2‖ := by
      change ‖z.memLp.toLp _‖ ≤ L * ‖z.gradMemLp.toHilbertVectorLp‖
      rw [Lp.norm_toLp, GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm z.gradMemLp]
      exact hP z h0
    rw [← hz, W1pGraph.norm_eq_max]
    apply max_le
    · exact hval.trans <| (mul_le_mul_of_nonneg_left hgrad hL).trans
        (by
          simpa only [L', mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left L 1)
            (mul_nonneg hC (norm_nonneg (b n - b m))))
    · exact hgrad.trans (by
        simpa only [L', one_mul, mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right L 1)
          (mul_nonneg hC (norm_nonneg (b n - b m))))
  have hc : CauchySeq W := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hT.cauchySeq (ε / (L' + 1)) (by positivity)
    refine ⟨n, fun a ha k hk => ?_⟩
    rw [dist_eq_norm]
    refine (hDiff a k).trans_lt ?_
    have h := hn a ha k hk
    rw [dist_eq_norm] at h
    have hpos : 0 < L' + 1 := by positivity
    calc
      _ ≤ (L' + 1) * ‖b a - b k‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < ε := by rw [mul_comm]; exact (lt_div_iff₀ hpos).mp h
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  have hGradT : Tendsto (fun n => (W n).1.2) atTop (𝓝 z.1.2) :=
    (continuous_subtype_val.snd.tendsto z).comp hz
  let v := fromGraph z
  let v₀ := v.subAverage
  refine ⟨v₀, v.meanZeroOn_subAverage hU₀ hUt, ?_, ?_⟩
  · intro φ
    let φ₂ : H1Function U :=
      (⟨φ.toFun, φ.grad, φ.memLp.mono_exponent hqE, fun i => (φ.gradMemLp i).mono_exponent hqE,
        φ.hasWeakGradient⟩ : W1pFunction U 2).toH1Function
    let B := (innerSL ℝ : HilbertVec d →L[ℝ] HilbertVec d →L[ℝ] ℝ).lpPairing μ P Q
    let e := φ.gradMemLp.toHilbertVectorLp
    have he := φ.gradMemLp.coeFn_toHilbertVectorLp
    have hEq (n : ℕ) : B (W n).1.2 e = B (b n) e := by
      rw [pairing_eq _ _ (w n).coeFn_toW1pGraph_snd he, pairing_eq _ _ (hb n) he]
      change (∫ x in U, vecDot ((u n).grad x) (φ₂.grad x)) =
        ∫ x in U, vecDot (Yₙ n x) (φ₂.grad x)
      have hh := (hSol n).2.2 φ₂
      simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_add] using hh
    have hB : Continuous (fun x => B x e) := B.continuous.clm_apply continuous_const
    have ht : B z.1.2 e = B y e :=
      tendsto_nhds_unique_of_eventuallyEq ((hB.tendsto _).comp hGradT)
        ((hB.tendsto _).comp hT) (Eventually.of_forall hEq)
    have hv₀ : ⇑z.1.2 =ᵐ[μ] toHilbertVecField v₀.grad := by
      refine ae_of_all _ fun x => ?_
      change z.1.2 x = (v₀.grad x).toHilbertVec
      rw [show v₀ = v.subAverage from rfl, W1pFunction.subAverage_grad]
      exact (Vec.toHilbertVec_toVec _).symm
    rw [pairing_eq _ _ hv₀ he, pairing_eq _ _ hY.coeFn_toHilbertVectorLp he] at ht
    exact ht
  · have hLim : ‖z.1.2‖ ≤ C * ‖y‖ :=
      le_of_tendsto_of_tendsto' hGradT.norm (tendsto_const_nhds.mul hT.norm) hNormGrad
    have hV : euclideanFieldELpNormOn U P v₀.grad < ∞ := v₀.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_lt_top
    have hYt : euclideanFieldELpNormOn U P Y < ∞ := hY.memLp_vecEuclideanNorm.eLpNorm_lt_top
    have hZ : z.1.2 = v₀.gradMemLp.toHilbertVectorLp := by
      apply Lp.ext
      filter_upwards [v₀.gradMemLp.coeFn_toHilbertVectorLp] with x hx
      rw [hx]
      rw [show toHilbertVecField v₀.grad x = (v₀.grad x).toHilbertVec from rfl,
        W1pFunction.subAverage_grad]
      exact (Vec.toHilbertVec_toVec _).symm
    rw [hZ, GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm,
      GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm hY] at hLim
    have hE : ENNReal.ofReal (euclideanFieldELpNormOn U P v₀.grad).toReal ≤
        ENNReal.ofReal (C * (euclideanFieldELpNormOn U P Y).toReal) :=
      ENNReal.ofReal_le_ofReal hLim
    rwa [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hV.ne, ENNReal.ofReal_toReal hYt.ne] at hE

end IsotropicDrift.Foundations.Clearing
