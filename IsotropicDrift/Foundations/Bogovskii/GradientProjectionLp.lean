/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.BallNeumannScale
public import IsotropicDrift.Foundations.Bogovskii.FiniteMeasureLp
import PDEFoundation.Sobolev.H1.CoefficientGradientAction

/-!
# The continuous linear higher-exponent Helmholtz projection

The bounded map is obtained by re-bundling the actual
Hilbert Neumann projection. Its complement is the supported
solenoidal residual.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem lpInclusion_injective {d : ℕ} {U : Set (Vec d)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsFiniteMeasure (volumeOn U)]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (hq : q ≠ ⊤) :
    Function.Injective (lpInclusion (U := U) (E := E) hpq hq) := by
  intro f g h
  apply Lp.ext
  exact Filter.Eventually.of_forall fun x => by
    simpa only [coeFn_lpInclusion] using
      congrArg (fun F : Lp E p (volumeOn U) => F x) h

/-- The round-ball (L^q) gradient projection exists for every finite
(qge2), is idempotent, and agrees with the Hilbert projection after
the natural embedding. The bounds are independent of centre and radius. -/
theorem exists_ball_gradientProjection_Lp {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 2 ≤ q) :
    let p := ENNReal.ofReal q
    letI : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ} (hR : 0 < R),
      let U := euclideanBall c R
      letI : IsFiniteMeasure (volumeOn U) :=
        (isOpenBoundedConvexDomain_euclideanBall c hR).isFiniteMeasure_volumeOn
      let h₂ : (2 : ℝ≥0∞) ≤ p := by
        simpa only [ENNReal.ofReal_ofNat] using (ENNReal.ofReal_le_ofReal hq)
      let J := lpInclusion (U := U) (E := HilbertVec d) h₂ ENNReal.ofReal_ne_top
      ∃ P : HilbertVectorLp U p →L[ℝ] HilbertVectorLp U p,
        (∀ F, ‖P F‖ ≤ C * ‖F‖) ∧
        (∀ F, ‖F - P F‖ ≤ (1 + C) * ‖F‖) ∧
        (∀ F, J (P F) = ballGradientProjectionL2 c hR (J F)) ∧
        ∀ F, P (P F) = P F := by
  let p := ENNReal.ofReal q
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  obtain ⟨C, hC, hsolve⟩ := exists_ball_neumann_gradient_Lp hd hq
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro c R hR U h₂ J
  let : IsFiniteMeasure (volumeOn U) :=
    (isOpenBoundedConvexDomain_euclideanBall c hR).isFiniteMeasure_volumeOn
  let S := ballGradientProjectionL2 c hR
  have hJeq (F : HilbertVectorLp U p) : (⇑(J F) : Vec d → HilbertVec d) = F :=
    coeFn_lpInclusion h₂ ENNReal.ofReal_ne_top F
  have hData (F : HilbertVectorLp U p) :
      MemLp (⇑(S (J F))) p (volumeOn U) ∧
      eLpNorm (S (J F)) p (volumeOn U) ≤ C * eLpNorm F p (volumeOn U) := by
    let f := fun x => (F x).toVec
    have hf₂ : MemVectorL2On U f := by
      have h := nativeRepresentative_memVectorL2On (J F)
      change MemVectorL2On U (fun x => (J F x).toVec) at h
      rw [hJeq] at h
      exact h
    have hF₂ : hf₂.toHilbertVectorLp = J F := by
      apply Lp.ext
      filter_upwards [hf₂.coeFn_toHilbertVectorLp] with x hx
      rw [hJeq]
      simpa only [toHilbertVecField, f, Vec.toHilbertVec_toVec] using hx
    have hFnorm : (fun x => vecEuclideanNorm (f x)) = fun x => ‖F x‖ := by
      funext x
      exact (HilbertVec.norm_eq_vecEuclideanNorm (F x)).symm
    have hf : MemLp (fun x => vecEuclideanNorm (f x)) p (volumeOn U) := by
      rw [hFnorm]
      exact (Lp.memLp F).norm
    obtain ⟨u, _, hu, hgu, hub⟩ := hsolve c hR hf (fun i => (hf₂ i).aestronglyMeasurable)
    have huP := h1_gradient_eq_ballGradientProjectionL2 c hR hf₂ u hu
    rw [hF₂] at huP
    have huGe := u.toW1pFunction.coeFn_toW1pGraph_snd
    rw [← h1GradientCLM_apply, huP] at huGe
    have he : (fun x => ‖S (J F) x‖) =ᵐ[volumeOn U] fun x => vecEuclideanNorm (u.grad x) := by
      filter_upwards [huGe] with x hx
      rw [hx, HilbertVec.norm_eq_vecEuclideanNorm, toHilbertVecField, HilbertVec.toVec_toHilbertVec,
        H1Function.toW1pFunction_grad]
    have hLp : MemLp (fun x => ‖S (J F) x‖) p (volumeOn U) := (memLp_congr_ae he).mpr hgu
    refine ⟨(memLp_norm_iff (Lp.aestronglyMeasurable _)).mp hLp, ?_⟩
    rw [← eLpNorm_norm _ (Lp.aestronglyMeasurable (S (J F))), eLpNorm_congr_ae he]
    rw [hFnorm, eLpNorm_norm _ (Lp.aestronglyMeasurable F)] at hub
    exact hub
  let T (F : HilbertVectorLp U p) := (hData F).1.toLp (⇑(S (J F)))
  have hT (F : HilbertVectorLp U p) : J (T F) = S (J F) := by
    apply Lp.ext
    simpa only [hJeq] using (hData F).1.coeFn_toLp
  have hJinj : Function.Injective J := lpInclusion_injective h₂ ENNReal.ofReal_ne_top
  let L : HilbertVectorLp U p →ₗ[ℝ] HilbertVectorLp U p :=
    { toFun := T
      map_add' := fun F G => hJinj (by simp only [hT, map_add])
      map_smul' := fun a F => hJinj (by simp only [hT, map_smul, RingHom.id_apply]) }
  have hL (F : HilbertVectorLp U p) : ‖L F‖ ≤ C.toReal * ‖F‖ := by
    change ‖T F‖ ≤ _
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hData F).1.coeFn_toLp, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC (Lp.eLpNorm_ne_top F)) (hData F).2
  let P := L.mkContinuous C.toReal hL
  refine ⟨P, hL, ?_, hT, ?_⟩
  · intro F
    refine (norm_sub_le _ _).trans ((add_le_add_right (hL F) _).trans_eq ?_)
    ring
  · intro F
    apply hJinj
    change J (T (T F)) = J (T F)
    rw [hT, hT]
    exact ballGradientProjectionL2_idempotent c hR (J F)

end IsotropicDrift.Foundations.Bogovskii
