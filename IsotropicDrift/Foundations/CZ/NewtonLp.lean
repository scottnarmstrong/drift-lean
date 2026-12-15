/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.NewtonEstimate
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import PDEFoundation.Sobolev.W1p.Closure

/-! # The truncated Newton operator on Lᵖ data

Section 8 of an earlier version. The strong-type estimate on smooth
data extends by density and the closed weak-gradient graph. The gradient
bound is uniform in the truncation radius.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal Convolution

namespace IsotropicDrift.Foundations.CZ

open PDE NewtonGreen

noncomputable section

variable {d : ℕ}

local notation "L" => ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
local notation:67 f " ⋆₀ " g:66 => MeasureTheory.convolution f g L volume

private theorem ae_convolution_exists_of_integrable_memLp {K F : Vec d → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hK : Integrable K volume) (hF : MemLp F (ENNReal.ofReal p) volume) :
    ∀ᵐ x ∂volume, ConvolutionExistsAt K F x L volume := by
  have hp₀ : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let M := fun x : Vec d => ∫⁻ y, ‖K y‖ₑ * ‖F (x - y)‖ₑ
  have hM : AEMeasurable M volume :=
    (hK.aestronglyMeasurable.enorm.comp_snd.mul
      (hF.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume))).lintegral_prod_right'
  have hbound := Potentials.eLpNorm_lintegral_convolution_enorm_le
    (k := K) (f := F) (p := 1) le_rfl hp hp (by simp) hK.aestronglyMeasurable hF.aestronglyMeasurable
  have hbound' : eLpNorm M (ENNReal.ofReal p) volume ≤
      eLpNorm K 1 volume * eLpNorm F (ENNReal.ofReal p) volume := by
    simpa only [ENNReal.ofReal_one] using hbound
  have hfinite := hbound'.trans_lt
    (ENNReal.mul_lt_top ((memLp_one_iff_integrable.mpr hK).eLpNorm_lt_top) hF.eLpNorm_lt_top)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hM.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp₀.le, ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at hfinite
  simp only [enorm_eq_self] at hfinite
  have hMAE := ae_lt_top' (hM.pow_const p) hfinite.ne
  filter_upwards [hMAE] with x hx
  change Integrable (fun y => K y • F (x - y)) volume
  refine ⟨hK.aestronglyMeasurable.smul
    (hF.aestronglyMeasurable.comp_quasiMeasurePreserving
      (volume.measurePreserving_sub_left x).quasiMeasurePreserving), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [enorm_smul]
  exact (ENNReal.rpow_lt_top_iff_of_pos hp₀).mp hx

private theorem convolution_sub_ae {K f g : Vec d → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hK : Integrable K volume) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) :
    K ⋆₀ (f - g) =ᵐ[volume] (K ⋆₀ f) - (K ⋆₀ g) := by
  filter_upwards [ae_convolution_exists_of_integrable_memLp hp hK hf,
    ae_convolution_exists_of_integrable_memLp hp hK hg] with x hfx hgx
  simp only [convolution_lsmul, Pi.sub_apply, smul_sub]
  exact integral_sub hfx hgx

private theorem convolution_sub_smooth {K f g : Vec d → ℝ} (hK : Integrable K volume)
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    K ⋆₀ (f - g) = (K ⋆₀ f) - (K ⋆₀ g) := by
  funext x
  simp only [convolution_lsmul, Pi.sub_apply, smul_sub]
  exact integral_sub (hfc.convolutionExists_right L hK.locallyIntegrable hf x)
    (hgc.convolutionExists_right L hK.locallyIntegrable hg x)

private theorem classicalGradient_sub_smooth {f g : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    classicalGradient (f - g) = classicalGradient f - classicalGradient g := by
  funext x i
  change fderiv ℝ (f - g) x (basisVec i) = _
  rw [fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem smooth_approximation {q : ENNReal} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {F : Vec d → ℝ} (hF : MemLp F q volume) :
    ∃ f : ℕ → Vec d → ℝ, ∃ hf : ∀ n, MemLp (f n) q volume,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧ (∀ n, HasCompactSupport (f n)) ∧
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hF.toLp F)) := by
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp
    (Lp.dense_hasCompactSupport_contDiff hq (hF.toLp F))
  choose f hfa hfc hfs using ha
  let hf : ∀ n, MemLp (f n) q volume := fun n => (Lp.memLp (a n)).ae_eq (hfa n)
  refine ⟨f, hf, hfs, hfc, hlim.congr fun n => ?_⟩
  exact Lp.ext ((hfa n).trans (hf n).coeFn_toLp.symm)

private theorem lp_dist_le_of_eLpNorm_sub_le {E : Type*} [NormedAddCommGroup E]
    {q : ENNReal} [Fact (1 ≤ q)] {a b : Vec d → E} {f g : Vec d → ℝ}
    (ha : MemLp a q volume) (hb : MemLp b q volume)
    (hf : MemLp f q volume) (hg : MemLp g q volume)
    {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm (a - b) q volume ≤ ENNReal.ofReal C * eLpNorm (f - g) q volume) :
    dist (ha.toLp a) (hb.toLp b) ≤ C * dist (hf.toLp f) (hg.toLp g) := by
  simp only [Lp.dist_edist, Lp.edist_toLp_toLp]
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf.sub hg).eLpNorm_ne_top) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using hm

private theorem smooth_gradient_memLp {H : Vec d → ℝ}
    (hH : ContDiff ℝ 1 H) (hHc : HasCompactSupport H) (q : ENNReal) :
    MemLp (toHilbertVecField (classicalGradient H)) q volume := by
  have h := gradMemLpOn_iff_memLp_toHilbertVecField.mp
    (W1pFunction.ofContDiff isOpen_univ hH hHc q).gradMemLp
  change MemLp (toHilbertVecField (classicalGradient H)) q (volume.restrict univ) at h
  rwa [Measure.restrict_univ] at h

private theorem smooth_gradient_dist_le {q : ENNReal} [Fact (1 ≤ q)]
    {H I f g : Vec d → ℝ}
    (hH : ContDiff ℝ 1 H) (hI : ContDiff ℝ 1 I)
    (hHm : MemLp (toHilbertVecField (classicalGradient H)) q volume)
    (hIm : MemLp (toHilbertVecField (classicalGradient I)) q volume)
    (hf : MemLp f q volume) (hg : MemLp g q volume)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : eLpNorm (fun x => vecEuclideanNorm (classicalGradient H x - classicalGradient I x)) q volume ≤
      ENNReal.ofReal C * eLpNorm (f - g) q volume) :
    dist (hHm.toLp _) (hIm.toLp _) ≤ C * dist (hf.toLp f) (hg.toLp g) := by
  apply lp_dist_le_of_eLpNorm_sub_le hHm hIm hf hg hC
  have hm : AEStronglyMeasurable (fun x => classicalGradient H x - classicalGradient I x) volume :=
    hH.continuous_classicalGradient.aestronglyMeasurable.sub hI.continuous_classicalGradient.aestronglyMeasurable
  rw [toHilbertVecField_sub, eLpNorm_toHilbertVecField_eq _ _ _ hm]
  exact hb

private theorem exists_limit_of_dist_le {E B : Type*} [MetricSpace E] [MetricSpace B] [CompleteSpace B]
    {f : ℕ → E} {g : ℕ → B} {x : E} (hf : Tendsto f atTop (𝓝 x)) {C : ℝ}
    (hg : ∀ n m, dist (g n) (g m) ≤ C * dist (f n) (f m)) :
    ∃ v, Tendsto g atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hc := cauchySeq_iff_tendsto_dist_atTop_0.mp hf.cauchySeq
  have ht : Tendsto (fun nm : ℕ × ℕ => C * dist (f nm.1) (f nm.2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hc.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) (fun nm => hg nm.1 nm.2)

private theorem exists_smooth_truncated_gradient_limit (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S p : ℝ}, 0 < S → 2 ≤ p →
      let q := ENNReal.ofReal p
      ∀ [Fact (1 ≤ q)] (i : Fin d) {F : Vec d → ℝ} (hF : MemLp F q volume)
        (f : ℕ → Vec d → ℝ) (hf : ∀ n, MemLp (f n) q volume),
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) → (∀ n, HasCompactSupport (f n)) →
        Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hF.toLp F)) →
        let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
        let G := fun n => classicalGradient (K ⋆₀ f n)
        ∃ hG : ∀ n, MemLp (toHilbertVecField (G n)) q volume,
          ∃ v : Lp (HilbertVec d) q volume,
            Tendsto (fun n => (hG n).toLp (toHilbertVecField (G n))) atTop (𝓝 v) ∧
            ‖v‖ ≤ (C * p) * ‖hF.toLp F‖ := by
  obtain ⟨C, hC, hb⟩ := exists_eLpNorm_smooth_truncated_newton_second_derivative_le d hd
  refine ⟨C, hC, fun {S p} hS hp inst i {F} hF f hf hfs hfc hlim => ?_⟩
  let q := ENNReal.ofReal p
  let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
  let H := fun n => K ⋆₀ f n
  let G := fun n => classicalGradient (H n)
  have hk := integrable_truncated_newton_gradient hd hS i
  have hH n : ContDiff ℝ (⊤ : ℕ∞) (H n) :=
    (smooth_compact_truncated_newton_convolution hd hS i (hfs n) (hfc n)).1
  have hH₁ n : ContDiff ℝ 1 (H n) := (hH n).of_le (by simp)
  have hG n : MemLp (toHilbertVecField (G n)) q volume :=
    smooth_gradient_memLp (hH₁ n)
      (smooth_compact_truncated_newton_convolution hd hS i (hfs n) (hfc n)).2 q
  let g := fun n => (hG n).toLp (toHilbertVecField (G n))
  have hGdist (n m : ℕ) : dist (g n) (g m) ≤
      (C * p) * dist ((hf n).toLp (f n)) ((hf m).toLp (f m)) := by
    apply smooth_gradient_dist_le (hH₁ n) (hH₁ m) (hG n) (hG m) (hf n) (hf m) (by positivity)
    have he : (fun x => G n x - G m x) = classicalGradient (K ⋆₀ (f n - f m)) := by
      rw [convolution_sub_smooth hk (hfs n).continuous (hfc n) (hfs m).continuous (hfc m),
        classicalGradient_sub_smooth (hH n) (hH m)]
      rfl
    have he' : (fun x => vecEuclideanNorm (classicalGradient (H n) x - classicalGradient (H m) x)) =
        fun x => vecEuclideanNorm (classicalGradient (K ⋆₀ (f n - f m)) x) :=
      funext fun x => congrArg vecEuclideanNorm (congrFun he x)
    rw [he']
    exact hb hS hp i ((hfs n).sub (hfs m)) ((hfc n).sub (hfc m))
  obtain ⟨v, hv⟩ := exists_limit_of_dist_le hlim hGdist
  refine ⟨hG, v, hv, ?_⟩
  have hgnorm n : ‖g n‖ ≤ (C * p) * ‖(hf n).toLp (f n)‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_toHilbertVecField_eq _ _ _
      (hH₁ n).continuous_classicalGradient.aestronglyMeasurable]
    have hn := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf n).eLpNorm_ne_top)
      (hb hS hp i (hfs n) (hfc n))
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ C * p)] using hn
  exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto _).comp hv)
    (((continuous_norm.tendsto _).comp hlim).const_mul (C * p)) (Eventually.of_forall hgnorm)

private theorem convolution_value_limit {K F : Vec d → ℝ} {p : ℝ}
    (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (hK : Integrable K volume)
    (hF : MemLp F (ENNReal.ofReal p) volume)
    {f : ℕ → Vec d → ℝ} (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume)
    (hlim : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hF.toLp F))) :
    ∃ (_hH : MemLp (K ⋆₀ F) (ENNReal.ofReal p) volume)
      (_hHn : ∀ n, MemLp (K ⋆₀ f n) (ENNReal.ofReal p) volume),
      Tendsto (fun n => eLpNorm ((K ⋆₀ f n) - (K ⋆₀ F)) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  let q := ENNReal.ofReal p
  have hKn : eLpNorm K 1 volume ≠ ⊤ := (memLp_one_iff_integrable.mpr hK).eLpNorm_ne_top
  have hyoung {g : Vec d → ℝ} (hg : MemLp g q volume) :
      eLpNorm (K ⋆₀ g) q volume ≤ eLpNorm K 1 volume * eLpNorm g q volume :=
    Potentials.eLpNorm_convolution_le_one hp hK hg.aestronglyMeasurable
  have hm {g : Vec d → ℝ} (hg : MemLp g q volume) : MemLp (K ⋆₀ g) q volume :=
    (hyoung hg).trans_lt (ENNReal.mul_lt_top hKn.lt_top hg.eLpNorm_lt_top)
  refine ⟨hm hF, fun n => hm (hf n), ?_⟩
  have hFn := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf F hF).mp hlim
  have ht := ENNReal.Tendsto.const_mul hFn (Or.inr hKn)
  have ht' : Tendsto (fun n => eLpNorm K 1 volume * eLpNorm (f n - F) q volume) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => bot_le) (fun n => ?_)
  rw [eLpNorm_congr_ae (convolution_sub_ae hp hK (hf n) hF).symm]
  exact hyoung ((hf n).sub hF)

private theorem weak_gradient_of_whole_space_limits {q : ENNReal} [Fact (1 ≤ q)]
    {H : Vec d → ℝ} {Hn : ℕ → Vec d → ℝ} {G : ℕ → Vec d → Vec d}
    (hH : MemLp H q volume) (hHn : ∀ n, MemLp (Hn n) q volume)
    (hG : ∀ n, MemLp (toHilbertVecField (G n)) q volume)
    (hw : ∀ n, HasWeakGradientOn univ (Hn n) (G n))
    (ht : Tendsto (fun n => eLpNorm (Hn n - H) q volume) atTop (𝓝 0))
    {v : Lp (HilbertVec d) q volume}
    (hv : Tendsto (fun n => (hG n).toLp (toHilbertVecField (G n))) atTop (𝓝 v)) :
    let Dh := fun x => (v x).toVec
    HasWeakGradientOn Set.univ H Dh ∧ GradMemLpOn Set.univ q Dh := by
  let Dh := fun x => (v x).toVec
  have he : toHilbertVecField Dh = ⇑v := funext fun x => Vec.toHilbertVec_toVec (v x)
  have hDb : GradMemLpOn Set.univ q Dh := by
    apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
    rw [he, volumeOn, Measure.restrict_univ]
    exact Lp.memLp v
  have hGb (n : ℕ) : GradMemLpOn Set.univ q (G n) := by
    apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
    rw [volumeOn, Measure.restrict_univ]
    exact hG n
  have hconv : Tendsto (fun n => eLpNorm (toHilbertVecField (G n) - ⇑v) q volume) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hG _ (Lp.memLp v)).mp (by
      rwa [Lp.toLp_coeFn])
  refine ⟨HasWeakGradientOn.of_tendsto_eLpNorm ?_ hDb (fun n => ?_) hGb hw ?_ (fun j => ?_), hDb⟩
  · change MemLp H q (volume.restrict univ)
    rwa [Measure.restrict_univ]
  · change MemLp (Hn n) q (volume.restrict univ)
    rw [Measure.restrict_univ]
    exact hHn n
  · simpa only [volumeOn, Measure.restrict_univ] using ht
  · simp only [volumeOn, Measure.restrict_univ]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ => bot_le) (fun n => ?_)
    have hm : AEStronglyMeasurable (fun x => G n x j - Dh x j) volume := by
      have h := ((hGb n) j).aestronglyMeasurable.sub (hDb j).aestronglyMeasurable
      change AEStronglyMeasurable _ (volume.restrict univ) at h
      rwa [Measure.restrict_univ] at h
    apply eLpNorm_mono hm
    intro x
    rw [Real.norm_eq_abs]
    change |G n x j - Dh x j| ≤ ‖(toHilbertVecField (G n) - ⇑v) x‖
    rw [← he, toHilbertVecField_sub, norm_toHilbertVecField_apply]
    exact abs_apply_le_vecEuclideanNorm (G n x - Dh x) j

/-- For finite exponents at least two, the derivative of the truncated Newton
gradient convolution is a weak Euclidean gradient with an Lᵖ bound uniform
in the truncation radius. -/
theorem exists_eLpNorm_truncated_newton_second_derivative_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S p : ℝ}, 0 < S → 2 ≤ p →
      ∀ (i : Fin d) {F : Vec d → ℝ}, MemLp F (ENNReal.ofReal p) volume →
        let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
        let H := K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
        MemLp H (ENNReal.ofReal p) volume ∧ ∃ G : Vec d → Vec d,
          HasWeakGradientOn Set.univ H G ∧
          GradMemLpOn Set.univ (ENNReal.ofReal p) G ∧
          eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * p) * eLpNorm F (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := exists_smooth_truncated_gradient_limit d hd
  refine ⟨C, hC, fun {S p} hS hp i {F} hF => ?_⟩
  have hp₁ : 1 ≤ p := by linarith
  let q := ENNReal.ofReal p
  have : Fact (1 ≤ q) := ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₁⟩
  let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
  obtain ⟨f, hf, hfs, hfc, hlim⟩ := smooth_approximation (q := q) ENNReal.ofReal_ne_top hF
  obtain ⟨hG, v, hv, hn⟩ := hb hS hp i hF f hf hfs hfc hlim
  obtain ⟨hH, hHn, ht⟩ :=
    convolution_value_limit hp₁ (integrable_truncated_newton_gradient hd hS i) hF hf hlim
  have hw n : HasWeakGradientOn univ (K ⋆₀ f n) (classicalGradient (K ⋆₀ f n)) :=
    HasWeakGradientOn.of_contDiff
      ((smooth_compact_truncated_newton_convolution hd hS i (hfs n) (hfc n)).1.of_le (by simp))
  obtain ⟨hweak, hgrad⟩ := weak_gradient_of_whole_space_limits hH hHn hG hw ht hv
  refine ⟨hH, (fun x => (v x).toVec), hweak, hgrad, ?_⟩
  have hnorm : (fun x => vecEuclideanNorm ((v x).toVec)) = fun x => ‖v x‖ :=
    funext fun x => (HilbertVec.norm_eq_vecEuclideanNorm (v x)).symm
  rw [hnorm, eLpNorm_norm _ (Lp.aestronglyMeasurable v)]
  apply (ENNReal.toReal_le_toReal (Lp.memLp v).eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.eLpNorm_ne_top)).mp
  rw [← Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ C * p),
    ← Lp.norm_toLp F hF]
  exact hn

/-- The order-zero estimate on an arbitrary ball uses data only on that ball
padded by the truncation radius, as required for the local skew potential. -/
theorem exists_eLpNorm_truncated_newton_second_derivative_on_ball_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S R p : ℝ}, 0 < S → 0 < R → 2 ≤ p →
      ∀ (z : Vec d) (i : Fin d) {F : Vec d → ℝ},
        MemLp F (ENNReal.ofReal p) (volumeOn (euclideanBall z (R + S))) →
        let V := euclideanBall z R
        let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
        let H := K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
        MemLp H (ENNReal.ofReal p) (volumeOn V) ∧ ∃ G : Vec d → Vec d,
          HasWeakGradientOn V H G ∧ GradMemLpOn V (ENNReal.ofReal p) G ∧
          eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal p) (volumeOn V) ≤
            ENNReal.ofReal (C * p) * eLpNorm F (ENNReal.ofReal p) (volumeOn (euclideanBall z (R + S))) := by
  obtain ⟨C, hC, hb⟩ := exists_eLpNorm_truncated_newton_second_derivative_le d hd
  refine ⟨C, hC, fun {S R p} hS hR hp z i {F} hF => ?_⟩
  let V := euclideanBall z R
  let U := euclideanBall z (R + S)
  let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
  let F₀ := U.indicator F
  have hU : MeasurableSet U := measurableSet_euclideanBall _ _
  have hV : IsOpen V := isOpen_euclideanBall _ _
  have hF₀ : MemLp F₀ (ENNReal.ofReal p) volume := (memLp_indicator_iff_restrict hU).mpr hF
  obtain ⟨hH, G, hw, hg, hn⟩ := hb hS hp i hF₀
  have he : EqOn (K ⋆₀ F) (K ⋆₀ F₀) V :=
    truncated_newton_convolution_eq_indicator_on_ball hd hS hR z i F
  refine ⟨(hH.restrict V).ae_eq (ae_restrict_of_forall_mem hV.measurableSet he.symm),
    G, ?_, fun j => ?_, ?_⟩
  · have hwV := hw.restrict hV (subset_univ V)
    intro j ψ hψ hψc hψs
    rw [setIntegral_congr_fun hV.measurableSet (fun x hx => by rw [he hx])]
    exact hwV j ψ hψ hψc hψs
  · exact memLpOn_mono (subset_univ V) (hg j)
  · exact (eLpNorm_restrict_le _ _ _ _).trans
      (hn.trans_eq (by rw [eLpNorm_indicator_eq_eLpNorm_restrict hU]))

end

end IsotropicDrift.Foundations.CZ
