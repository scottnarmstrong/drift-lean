/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.LocalApproximation
public import IsotropicDrift.Foundations.Poincare.PullbackMeasure
public import PDEFoundation.Sobolev.H1.Basic
import PDEFoundation.Sobolev.Ch4.Local
import PDEFoundation.Sobolev.ClassicalOnOpenWeakGradient

/-!
# Weak gradients under changes of coordinates

The radial charts use the ordinary derivative matrix acting on the native
coordinate weak gradient. Local smooth approximation proves the weak identity.
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ} {A B : Set (Vec d)} {f g : Vec d → Vec d}

/-- The coordinate formula for the transpose derivative acting on a pulled-back field. -/
@[expose] noncomputable def pullbackGradient (f : Vec d → Vec d)
    (G : Vec d → Vec d) (x : Vec d) (i : Fin d) : ℝ :=
  vecDot (G (f x)) ((fderiv ℝ f x) (basisVec i))

private theorem measurable_deriv_coord (hA : IsOpen A) (hf : ContDiffOn ℝ 1 f A)
    (i j : Fin d) :
    AEStronglyMeasurable (fun x => ((fderiv ℝ f x) (basisVec i)) j) (volumeOn A) := by
  have hc := hf.continuousOn_fderiv_of_isOpen hA le_rfl
  exact ((continuous_apply j).comp_continuousOn (hc.clm_apply continuousOn_const))
    |>.aestronglyMeasurable hA.measurableSet

/-- Scalar integrability is preserved by a chart with bounded inverse distortion. -/
theorem comp_memLpOn {L : ℝ≥0} {p : ℝ≥0∞} (hf : Measurable f)
    (hAB : MapsTo f A B) (hgf : LeftInvOn g f A) (hg : LipschitzOnWith L g B)
    {v : Vec d → ℝ} (hv : MemLpOn B p v) :
    MemLpOn A p (v ∘ f) :=
  (hv.of_measure_le_smul (by finiteness) (map_volume_restrict_le_of_inverse hf hAB hgf hg)) |>.comp_of_map hf.aemeasurable

private theorem bounded_mul_memLpOn {p : ℝ≥0∞} (hA : MeasurableSet A)
    {a b : Vec d → ℝ} {M : ℝ}
    (ha : AEStronglyMeasurable a (volumeOn A)) (hb : MemLpOn A p b)
    (hab : ∀ x ∈ A, |a x| ≤ M) :
    MemLpOn A p (fun x => a x * b x) := by
  apply (hb.norm.const_smul M).mono' (ha.mul hb.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hA] with x hx
  simpa only [Real.norm_eq_abs, abs_mul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] using
    mul_le_mul_of_nonneg_right (hab x hx) (abs_nonneg (b x))

private theorem bounded_mul_eLpNorm_on {p : ℝ≥0∞} (hA : MeasurableSet A)
    {a b : Vec d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : AEStronglyMeasurable a (volumeOn A)) (hb : AEStronglyMeasurable b (volumeOn A))
    (hab : ∀ x ∈ A, |a x| ≤ M) :
    eLpNorm (fun x => a x * b x) p (volumeOn A) ≤
      ENNReal.ofReal M * eLpNorm b p (volumeOn A) := by
  calc
    _ ≤ eLpNorm (M • fun x => ‖b x‖) p (volumeOn A) := by
      apply eLpNorm_mono_ae_real (ha.mul hb)
      filter_upwards [ae_restrict_mem hA] with x hx
      simpa only [Real.norm_eq_abs, abs_mul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] using
        mul_le_mul_of_nonneg_right (hab x hx) (abs_nonneg (b x))
    _ = _ := by
      rw [eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal hM]
      exact hb

/-- The chain-rule field is integrable with bounded coordinate derivatives. -/
theorem pullbackGradient_memLpOn {L : ℝ≥0} {p : ℝ≥0∞}
    (hA : IsOpen A) (hf : ContDiffOn ℝ 1 f A) (hfm : Measurable f)
    (hAB : MapsTo f A B) (hgf : LeftInvOn g f A) (hg : LipschitzOnWith L g B)
    {M : ℝ}
    (hbound : ∀ x ∈ A, ∀ i j, |((fderiv ℝ f x) (basisVec i)) j| ≤ M)
    {G : Vec d → Vec d} (hG : GradMemLpOn B p G) :
    GradMemLpOn A p (pullbackGradient f G) := by
  intro i
  unfold pullbackGradient vecDot
  simp only [mul_comm ((G (f _)) _)]
  exact memLp_finsetSum Finset.univ fun j _ =>
    bounded_mul_memLpOn hA.measurableSet (measurable_deriv_coord hA hf i j)
      (comp_memLpOn hfm hAB hgf hg (hG j)) (fun x hx => hbound x hx i j)

private theorem tendsto_comp_zero {L : ℝ≥0} {p : ℝ≥0∞} (hfm : Measurable f)
    (hAB : MapsTo f A B) (hgf : LeftInvOn g f A) (hg : LipschitzOnWith L g B)
    {w : ℕ → Vec d → ℝ} (hw : ∀ n, AEStronglyMeasurable (w n) (volumeOn B))
    (ht : Tendsto (fun n => eLpNorm (w n) p (volumeOn B)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (w n ∘ f) p (volumeOn A)) atTop (𝓝 0) := by
  let K := ((L : ℝ≥0∞) ^ d) ^ (1 / p.toReal)
  have hK : K ≠ ∞ := by
    dsimp [K]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness)
  have ht' : Tendsto (fun n => K * eLpNorm (w n) p (volumeOn B)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr hK)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => bot_le) (fun n => eLpNorm_comp_le_of_inverse hfm hAB hgf hg (hw n))

private theorem tendsto_pullbackGradient {L : ℝ≥0} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hA : IsOpen A) (hf : ContDiffOn ℝ 1 f A) (hfm : Measurable f)
    (hAB : MapsTo f A B) (hgf : LeftInvOn g f A) (hg : LipschitzOnWith L g B)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ A, ∀ i j, |((fderiv ℝ f x) (basisVec i)) j| ≤ M)
    {G : Vec d → Vec d} {Gₙ : ℕ → Vec d → Vec d}
    (hG : GradMemLpOn B p G) (hGₙ : ∀ n, GradMemLpOn B p (Gₙ n))
    (ht : ∀ j, Tendsto (fun n => eLpNorm (fun y => Gₙ n y j - G y j) p
      (volumeOn B)) atTop (𝓝 0)) (i : Fin d) :
    Tendsto (fun n => eLpNorm (fun x => pullbackGradient f (Gₙ n) x i -
      pullbackGradient f G x i) p (volumeOn A)) atTop (𝓝 0) := by
  let w : ℕ → Fin d → Vec d → ℝ := fun n j y => Gₙ n y j - G y j
  let a : Fin d → Vec d → ℝ := fun j x => ((fderiv ℝ f x) (basisVec i)) j
  have hw (n : ℕ) (j : Fin d) : MemLpOn B p (w n j) := (hGₙ n j).sub (hG j)
  have ht' (j : Fin d) : Tendsto
      (fun n => ENNReal.ofReal M * eLpNorm (w n j ∘ f) p (volumeOn A)) atTop (𝓝 0) := by
    have h := tendsto_comp_zero hfm hAB hgf hg (fun n => (hw n j).aestronglyMeasurable) (ht j)
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  have htSum : Tendsto
      (fun n => ∑ j : Fin d, ENNReal.ofReal M * eLpNorm (w n j ∘ f) p (volumeOn A))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => ht' j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htSum
    (fun _ => bot_le) (fun n => ?_)
  have hdiff : (fun x => pullbackGradient f (Gₙ n) x i - pullbackGradient f G x i) =
      ∑ j : Fin d, (fun x => a j x * (w n j ∘ f) x) := by
    funext x
    simp only [pullbackGradient, vecDot, Finset.sum_apply, ← Finset.sum_sub_distrib,
      a, w, Function.comp_apply, sub_mul, mul_comm]
  rw [hdiff]
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun j _ => ?_)
  exact bounded_mul_eLpNorm_on hA.measurableSet hM (measurable_deriv_coord hA hf i j)
    (comp_memLpOn hfm hAB hgf hg (hw n j)).aestronglyMeasurable
    (fun x hx => hbound x hx i j)

private theorem continuous_memLpOn_ball {p : ℝ≥0∞} {x : Vec d} {r : ℝ}
    (hK : IsCompact (Metric.closedBall x r)) {v : Vec d → ℝ} (hv : Continuous v) :
    MemLpOn (Metric.ball x r) p v := by
  let : IsFiniteMeasure (volumeOn (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono Metric.ball_subset_closedBall))
  obtain ⟨C, hC⟩ := hK.bddAbove_image hv.norm.continuousOn
  refine MemLp.of_bound hv.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
  exact hC ⟨y, Metric.ball_subset_closedBall hy, rfl⟩

/-- A smooth coordinate map with bounded derivative and a Lipschitz left inverse
pulls back a weak Sobolev gradient by the transpose of its derivative. -/
theorem hasWeakGradientOn_pullback {L : ℝ≥0} {p : ℝ} (hp : 1 ≤ p)
    (hA : IsOpen A) (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f A) (hfm : Measurable f)
    (hAB : MapsTo f A B) (hgf : LeftInvOn g f A) (hg : LipschitzOnWith L g B)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ A, ∀ i j, |((fderiv ℝ f x) (basisVec i)) j| ≤ M)
    (u : W1pFunction B (ENNReal.ofReal p)) :
    HasWeakGradientOn A (u.toFun ∘ f) (pullbackGradient f u.grad) := by
  have hp' : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp'⟩
  have hv := comp_memLpOn hfm hAB hgf hg u.memLp
  have hG := pullbackGradient_memLpOn hA hf hfm hAB hgf hg hbound u.gradMemLp
  refine Ch4Infra.hasWeakGradientOn_of_local hA
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hv.locallyIntegrable hp'))
    (fun i => locallyIntegrableOn_of_locallyIntegrable_restrict ((hG i).locallyIntegrable hp'))
    (fun x hx => ?_)
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp hB (f x) (hAB hx)
  let V := Metric.ball (f x) (δ / 2)
  let D := A ∩ f ⁻¹' V
  have hV : closure V ⊆ B := by
    apply Subset.trans Metric.closure_ball_subset_closedBall
    exact (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ)).trans hδB
  have hVD : V ⊆ B := subset_closure.trans hV
  have hD : IsOpen D := hf.continuousOn.isOpen_inter_preimage hA Metric.isOpen_ball
  have hDV : MapsTo f D V := fun _ h => h.2
  have hDA : D ⊆ A := inter_subset_left
  have hdgf : LeftInvOn g f D := fun _ h => hgf h.1
  have hdg := hg.mono hVD
  have hdf := hf.mono hDA
  have hdBound : ∀ y ∈ D, ∀ i j, |((fderiv ℝ f y) (basisVec i)) j| ≤ M :=
    fun y hy => hbound y hy.1
  obtain ⟨φ, hφ, hval, hgrad⟩ :=
    exists_smooth_approximation_on_subset hB Metric.isOpen_ball.measurableSet
      Metric.isBounded_ball hV hp u
  have hCompact := isCompact_closedBall (f x) (δ / 2)
  have hφL (n : ℕ) : MemLpOn V (ENNReal.ofReal p) (φ n) :=
    continuous_memLpOn_ball hCompact (hφ n).continuous
  have hφG (n : ℕ) : GradMemLpOn V (ENNReal.ofReal p) (classicalGradient (φ n)) := by
    intro i
    exact continuous_memLpOn_ball hCompact
      (((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const)
  refine ⟨D, hD, ⟨hx, Metric.mem_ball_self (by positivity)⟩, hDA, ?_⟩
  refine HasWeakGradientOn.of_tendsto_eLpNorm
    (memLpOn_mono hDA hv) (gradMemLpOn_mono hDA hG)
    (fun n => comp_memLpOn hfm hDV hdgf hdg (hφL n))
    (fun n => pullbackGradient_memLpOn hD hdf hfm hDV hdgf hdg hdBound (hφG n))
    (fun n => ?_) ?_ ?_
  · refine hasWeakGradientOn_congr_eqOn hD.measurableSet (fun _ _ => rfl) ?_
      (HasWeakGradientOn.of_contDiffOn hD ((hφ n).of_le (by simp) |>.comp_contDiffOn hdf))
    intro y hy
    funext i
    change (fderiv ℝ (φ n ∘ f) y) (basisVec i) = _
    rw [fderiv_comp y ((hφ n).differentiable (by simp) _)
      ((hdf.differentiableOn (by simp) y hy).differentiableAt (hD.mem_nhds hy))]
    exact fderiv_apply_eq_vecDot_classicalGradient _ _ _
  · have hconv := tendsto_comp_zero hfm hDV hdgf hdg
      (w := fun n => φ n - u.toFun)
      (fun n => ((hφL n).sub (memLpOn_mono hVD u.memLp)).aestronglyMeasurable) hval
    exact hconv
  · exact tendsto_pullbackGradient hp' hD hdf hfm hDV hdgf hdg hM hdBound
      (gradMemLpOn_mono hVD u.gradMemLp) hφG hgrad


/-- The chain-rule field is bounded by the native field magnitude times the
squared Frobenius norm of the derivative. -/
theorem vecNormSq_pullbackGradient_le (f G : Vec d → Vec d) (x : Vec d) :
    vecNormSq (pullbackGradient f G x) ≤ vecNormSq (G (f x)) *
      ∑ i : Fin d, vecNormSq (fderiv ℝ f x (basisVec i)) := by
  rw [vecNormSq_eq_sum_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => sq_vecDot_le_vecNormSq_mul_vecNormSq _ _

/-- Sobolev pullback in the native coordinate representations. -/
@[expose] noncomputable def pullbackW1p {L : ℝ≥0} {p : ℝ} (hp : 1 ≤ p)
    (hA : IsOpen A) (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f A) (hfm : Measurable f)
    (hAB : MapsTo f A B) (hgf : LeftInvOn g f A) (hg : LipschitzOnWith L g B)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ A, ∀ i j, |((fderiv ℝ f x) (basisVec i)) j| ≤ M)
    (u : W1pFunction B (ENNReal.ofReal p)) : W1pFunction A (ENNReal.ofReal p) where
  toFun := u.toFun ∘ f
  grad := pullbackGradient f u.grad
  memLp := comp_memLpOn hfm hAB hgf hg u.memLp
  gradMemLp := pullbackGradient_memLpOn hA hf hfm hAB hgf hg hbound u.gradMemLp
  hasWeakGradient := hasWeakGradientOn_pullback hp hA hB hf hfm hAB hgf hg hM hbound u

/-- Pullback of an H¹ representative through a bounded smooth chart, with
the literal composed value and chain-rule field. -/
@[expose] noncomputable def pullbackH1 {L : ℝ≥0}
    (hA : IsOpen A) (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f A) (hfm : Measurable f)
    (hAB : MapsTo f A B) (hgf : LeftInvOn g f A) (hg : LipschitzOnWith L g B)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ A, ∀ i j, |((fderiv ℝ f x) (basisVec i)) j| ≤ M)
    (u : H1Function B) : H1Function A where
  toFun := u.toFun ∘ f
  grad := pullbackGradient f u.grad
  memL2 := comp_memLpOn hfm hAB hgf hg u.memL2
  gradMemL2 := pullbackGradient_memLpOn hA hf hfm hAB hgf hg hbound u.gradMemL2
  hasWeakGradient := by
    let v : W1pFunction B (ENNReal.ofReal 2) := {
      toFun := u.toFun
      grad := u.grad
      memLp := by simpa only [ENNReal.ofReal_ofNat] using u.memL2
      gradMemLp := by simpa only [ENNReal.ofReal_ofNat] using u.gradMemL2
      hasWeakGradient := u.hasWeakGradient }
    have hw := hasWeakGradientOn_pullback (by norm_num : (1 : ℝ) ≤ 2)
      hA hB hf hfm hAB hgf hg hM hbound v
    exact hw

end IsotropicDrift.Foundations.Poincare
