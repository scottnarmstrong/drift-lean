/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.MinimizerReflection
public import IsotropicDrift.Foundations.FacesCore.ReflectedForcingBound
public import PDEFoundation.Measure.NormalizedLp
public import IsotropicDrift.Frozen.Defs.Mat2
import IsotropicDrift.Foundations.FacesCore.Energy
import IsotropicDrift.Foundations.FacesCore.ReflectedEnergy
import IsotropicDrift.Foundations.FacesCore.GradientEstimate
import IsotropicDrift.Foundations.FacesCore.ReturnEstimate
import IsotropicDrift.Foundations.ContractionClaim.Weights
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The analytic part of the face estimate

Apply the ball estimate `t.gradient`(i), Section 8 with
`p = 4d`, to the reflected problem of Section 8.
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

private theorem isNearIdentityOff_restrict {c : ℝ} {U V K : Set (Vec d)} (hUV : U ⊆ V)
    {a : Vec d → Mat d} (h : IsNearIdentityOff c V K a) : IsNearIdentityOff c U K a := by
  have hm := Measure.restrict_mono_set (volume : Measure (Vec d)) hUV
  obtain ⟨hMeas, ⟨M, hM⟩, ⟨lam, hlam, he⟩, hClose⟩ := h
  exact ⟨hMeas.mono_measure hm, ⟨M, ae_mono hm hM⟩, ⟨lam, hlam, ae_mono hm he⟩,
    ae_mono (Measure.restrict_mono_set _ (Set.sdiff_subset_sdiff_left hUV)) hClose⟩

private theorem restrict_face_weak {U V : Set (Vec d)} (hV : IsOpen V)
    (hUV : U ⊆ V) {F : Vec d → Vec d}
    (h : ∀ φ : WeakTestFunction V, (∫ x in V, vecDot (F x) (φ.grad x)) = 0) :
    ∀ φ : WeakTestFunction U, (∫ x in U, vecDot (F x) (φ.grad x)) = 0 := by
  intro φ
  let Φ : WeakTestFunction V := ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUV⟩
  have he : Φ.grad = φ.grad := rfl
  rw [← he]
  refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hV.measurableSet.nullMeasurableSet hUV ?_).symm.trans (h Φ)
  exact Eventually.of_forall fun x hx => by
      have hx' : x ∉ tsupport Φ.toFun := fun hx' => hx.2 (φ.tsupport_subset hx')
      have hg : Φ.grad x = 0 := by
        ext i
        rw [WeakTestFunction.grad_apply, WeakTestFunction.partialDeriv, fderiv_of_notMem_tsupport ℝ hx']
        rfl
      rw [hg]
      exact dotProduct_zero _

private theorem face_norm_factor {E T N : ℝ} (hE : 0 ≤ E) (hN : 0 ≤ N) :
    Real.sqrt (2 * (E * N) + (T * Real.sqrt N) ^ 2 / 2) =
      Real.sqrt (2 * E + T ^ 2 / 2) * Real.sqrt N := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * E + T ^ 2 / 2), mul_pow, Real.sq_sqrt hN]
  congr 1
  ring

/-- The trial energy bound and the minimizing gradient estimate on one
cube (Section 8). For the gradient estimate the
ball hypothesis is `t.gradient`(i) on the reflected pair. -/
theorem exists_faces_analytic_bound (d : ℕ) (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (Cg : ℝ≥0∞) (hCg : Cg ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ T ≤ C ∧
      ∀ (y : Vec d) {h c : ℝ}, 0 < h → 0 ≤ c → 2 * c ≤ 1 / 8 →
      ∀ {K₁ K₂ : Set (Vec d)}, MeasurableSet K₁ → MeasurableSet K₂ →
      K₁ ⊆ cube y h → K₂ ⊆ cube y h → ∀ {a : Vec d → Mat d}, IsNearIdentityOff c (cube y h) K₁ a →
      ∀ {A : Mat2 d}, IsCoarseGrained (cube y h) a A →
      ∀ (p q : Vec d) (w : H1Function (cube y h)) (φ : H10Function (cube y h)) {Y : Vec d → Vec d},
      (∀ x, w.grad x = p + φ.grad x) → IsSolenoidalZero (cube y h) (fun x => Y x - q) →
      (∀ᵐ x ∂volumeOn (cube y h), x ∈ K₁ → w.grad x = 0 ∧ Y x = 0) →
      (∀ᵐ x ∂volumeOn (cube y h), vecEuclideanNorm (w.grad x) + vecEuclideanNorm (Y x) ≤
        T * Real.sqrt (vecNormSq p + vecNormSq q)) →
      vec2 p q ⬝ᵥ (A *ᵥ vec2 p q) ≤ C * (vecNormSq p + vecNormSq q) ∧
      ((∀ (z : Vec d) (O : Set (Vec d)), O = euclideanBall z (h / 8) →
        ∀ (a' : Vec d → Mat d) (u' : H1Function O) (F : Vec d → Vec d),
        IsNearIdentityOff c O (faceReflectedSet y h K₁) a' →
        (∀ ζ : WeakTestFunction O, (∫ x in O, vecDot (a' x *ᵥ u'.grad x + F x) (ζ.grad x)) = 0) →
        MemLp (toHilbertVecField F) (4 * (d : ℝ≥0∞)) (volumeOn O) →
        eLpMeanNormOn (euclideanBall z (h / 16)) (4 * (d : ℝ≥0∞))
          ((faceReflectedSet y h K₂)ᶜ.indicator (fun x => vecEuclideanNorm (u'.grad x))) ≤ Cg *
          (eLpMeanNormOn O 2 ((faceReflectedSet y h K₁)ᶜ.indicator (fun x => vecEuclideanNorm (u'.grad x))) +
          eLpMeanNormOn O (4 * (d : ℝ≥0∞)) (fun x => vecEuclideanNorm (matVecMul (ellipticNormalizer (a' x)) (F x))))) →
        ∃ (ψ : H10Function (cube y h)) (g : Vec d → Vec d), IsSolenoidalZero (cube y h) g ∧
          (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) =
            (⨍ x in cube y h, (1 / 2 : ℝ) *
              (vec2 (p + ψ.grad x) (q + g x) ⬝ᵥ (blockMatrix (a x) *ᵥ vec2 (p + ψ.grad x) (q + g x)))) ∧
          ∃ u v : H1Function (cube y h),
            (∀ᵐ x ∂volumeOn (cube y h), p + ψ.grad x = u.grad x + v.grad x) ∧
            (∀ᵐ x ∂volumeOn (cube y h), q + g x = a x *ᵥ u.grad x - (a x)ᵀ *ᵥ v.grad x) ∧
            eLpMeanNormOn (cube y h) (4 * (d : ℝ≥0∞))
              (K₂ᶜ.indicator (fun x => Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x)))) ≤
                ENNReal.ofReal (C * Real.sqrt (vecNormSq p + vecNormSq q))) := by
  let s : ℝ≥0∞ := 4 * (d : ℝ≥0∞)
  have hs : 1 ≤ s := by
    change 1 ≤ 4 * (d : ℝ≥0∞)
    have h := (show (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) by exact_mod_cast (show 1 ≤ d by omega))
    exact (by norm_num : (1 : ℝ≥0∞) ≤ 4 * 1).trans (mul_le_mul_right h _)
  obtain ⟨Cc, Kc, hCc, hKc, hCover⟩ := exists_faces_gradient_cover_bound d s hs
  let Ce : ℝ := (1 + (d : ℝ) ^ 2 * 2 ^ 2) * 5 * T ^ 2
  have hCe : 0 ≤ Ce := by dsimp [Ce]; positivity
  let Cv : ℝ≥0∞ := 3 * (ENNReal.ofReal ((2 : ℝ) ^ d)) ^ (1 / s).toReal
  have hCv : Cv ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
  let D : ℝ≥0∞ := Cc * (Cg * (Kc * ENNReal.ofReal (Real.sqrt (2 * Ce + T ^ 2 / 2)) + ENNReal.ofReal (2 * T)))
  have hD : D ≠ ∞ := ENNReal.mul_ne_top hCc (ENNReal.mul_ne_top hCg
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hKc ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩))
  let C' := Cv * D + ENNReal.ofReal T
  have hC' : C' ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hCv hD, ENNReal.ofReal_ne_top⟩
  let C := max Ce (max T C'.toReal)
  have hTC : T ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCC : C' ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hC']
    exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hT.trans_le hTC, hTC, ?_⟩
  intro y h c hh hc hcSmall K₁ K₂ hK₁ hK₂ hK₁Q hK₂Q a ha A hA p q w φ Y hw hY hzero hbound
  let Q := cube y h
  let Q3 := cube y (3 * h)
  let N := vecNormSq p + vecNormSq q
  let P := Real.sqrt N
  have hN : 0 ≤ N := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hQ := PoincareForms.isOpen_cube y h
  have hb : Bornology.IsBounded Q := by
    change Bornology.IsBounded (cube y h)
    rw [PoincareForms.cube_eq_metric_ball y hh]
    exact Metric.isBounded_ball
  have hb3 : Bornology.IsBounded Q3 := by
    change Bornology.IsBounded (cube y (3 * h))
    rw [PoincareForms.cube_eq_metric_ball y (show 0 < 3 * h by positivity)]
    exact Metric.isBounded_ball
  have hne := nonempty_of_mem (PoincareForms.center_mem_cube y hh)
  have hQ3 := PoincareForms.isOpen_cube y (3 * h)
  have hEnergy : vec2 p q ⬝ᵥ (A *ᵥ vec2 p q) ≤ Ce * N := by
    have hY' (x : Vec d) : q + (Y x - q) = Y x := by abel
    apply coarseGrained_bound_of_trial hQ hb hne hK₁ hcSmall ha hA p q φ hY
    · filter_upwards [hzero] with x hx hk
      rw [← hw, hY']
      exact hx hk
    · filter_upwards [hbound] with x hx
      rw [← hw, hY']
      exact hx
  refine ⟨hEnergy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN), ?_⟩
  intro hgrad
  obtain ⟨μ, M, hell⟩ := (isCGData_iff_exists_ellipticOn.mp (isCGData_of_isNearIdentityOff hQ hb ha)).2.2
  obtain ⟨ψ, g, hg, he, u, v, η, huv, hflux, hu, hv, _, hη⟩ :=
    exists_faceNormalizedMinimizer hh hell hA p q w φ hw
  refine ⟨ψ, g, hg, he, u, v, huv, hflux, ?_⟩
  obtain ⟨U, hU, hweak⟩ := exists_faceReflectedMinimizerSolution (by omega) hh hell u v w η hη hu hv q hg hY hflux
  let B := T * P
  have hB : 0 ≤ B := mul_nonneg hT.le hP
  have hwBound : ∀ᵐ x ∂volumeOn Q, vecEuclideanNorm (w.grad x) ≤ B := hbound.mono fun _ hx =>
    (le_add_of_nonneg_right (vecEuclideanNorm_nonneg _)).trans hx
  let D₁ := faceReflectedSet y h K₁
  let D₂ := faceReflectedSet y h K₂
  let a' := faceReflectedCoeff y h a
  let F := faceReflectedForcing y h a w.grad Y
  let H (x : Vec d) := vecEuclideanNorm (matVecMul (ellipticNormalizer (a' x)) (F x))
  have ha' := isNearIdentityOff_faceReflectedCoeff hh hc hK₁ hK₁Q ha
  have hYraw : MemVectorL2On Q Y := by
    let : IsFiniteMeasure (volumeOn Q) := isFiniteMeasure_restrict.mpr (PoincareForms.volume_cube_lt_top y hh).ne
    intro i
    have hr (x : Vec d) : (Y x - q) i + q i = Y x i := by change Y x i - q i + q i = Y x i; ring
    exact ((hY.1 i).add (memLp_const (q i))).ae_eq (Eventually.of_forall hr)
  obtain ⟨hFmem, _, hHB⟩ := faceReflectedForcing_bounds hh hc hcSmall hK₁ hK₁Q ha w.gradMemL2 hYraw hzero hB hbound
  obtain ⟨μ', M', hell'⟩ := (isCGData_iff_exists_ellipticOn.mp (isCGData_of_isNearIdentityOff hQ3 hb3 ha')).2.2
  have hHm : AEStronglyMeasurable H (volumeOn Q3) :=
    (ContractionClaim.memVectorL2On_ellipticNormalizer_mulVec hell'
      (gradMemLpOn_iff_memLp_toHilbertVecField.mpr (hFmem 2))).memLp_vecEuclideanNorm.aestronglyMeasurable
  let f := D₂ᶜ.indicator (fun x => vecEuclideanNorm (U.grad x))
  let l := D₁ᶜ.indicator (fun x => vecEuclideanNorm (U.grad x))
  have hfm : AEStronglyMeasurable f (volumeOn Q3) :=
    U.gradMemL2.memLp_vecEuclideanNorm.aestronglyMeasurable.indicator (measurableSet_faceReflectedSet y h hK₂).compl
  have hloc (z : Vec d) (hz : euclideanBall z (h / 8) ⊆ Q3) :
      eLpMeanNormOn (euclideanBall z (h / 16)) s f ≤ Cg *
        (eLpMeanNormOn (euclideanBall z (h / 8)) 2 l + eLpMeanNormOn (euclideanBall z (h / 8)) s H) := by
    let O := euclideanBall z (h / 8)
    let hO := isOpen_euclideanBall z (h / 8)
    let U' := U.restrict hO hz
    have hweak' : ∀ ζ : WeakTestFunction O, (∫ x in O, vecDot (a' x *ᵥ U'.grad x + F x) (ζ.grad x)) = 0 :=
      restrict_face_weak hQ3 hz hweak
    exact hgrad z O rfl a' U' F (isNearIdentityOff_restrict hz ha') hweak'
      ((hFmem s).mono_measure (Measure.restrict_mono_set volume hz))
  have hExt := exteriorEnergy_le_of_minimizer hQ hb hK₁ hcSmall ha p q ψ hg he u v huv hflux
  have hExt' := hExt.trans (mul_le_mul_of_nonneg_left hEnergy MeasureTheory.measureReal_nonneg)
  have hE := faceReflected_exteriorMeanNorm_le hh hK₁ hK₁Q u v w U hU hwBound hExt'
  have he' : eLpMeanNormOn Q3 2 l ≤ ENNReal.ofReal (Real.sqrt (2 * Ce + T ^ 2 / 2)) * ENNReal.ofReal P := by
    refine hE.trans_eq ?_
    rw [show Real.sqrt (2 * (Ce * N) + B ^ 2 / 2) = Real.sqrt (2 * Ce + T ^ 2 / 2) * P from face_norm_factor hCe hN,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hCover' := hCover y h hh f l H Cg (B := 2 * B) (mul_nonneg (by norm_num) hB)
    (fun _ => indicator_nonneg (fun _ _ => vecEuclideanNorm_nonneg _) _) hfm hHm
    (hHB.mono fun _ hx => by rw [abs_of_nonneg (vecEuclideanNorm_nonneg _)]; exact hx) hloc
  have hD₂ : eLpMeanNormOn (cube y (2 * h)) s f ≤ D * ENNReal.ofReal P := by
    refine hCover'.trans ((mul_le_mul_right (mul_le_mul_right (add_le_add (mul_le_mul_right he' _) le_rfl) _) _).trans_eq ?_)
    dsimp only [D]
    rw [show 2 * B = (2 * T) * P by dsimp only [B]; ring, ENNReal.ofReal_mul (by positivity)]
    simp only [add_mul, mul_assoc]
  have hRet := facePair_norm_le_of_reflection (by omega) hh hB hK₂ hK₂Q u v w U hU hwBound hs
  have hf : Cv * (D * ENNReal.ofReal P) + ENNReal.ofReal B = C' * ENNReal.ofReal P := by
    rw [show B = T * P from rfl, ENNReal.ofReal_mul hT.le]
    change _ = (Cv * D + ENNReal.ofReal T) * ENNReal.ofReal P
    simp only [add_mul, mul_assoc]
  change _ ≤ ENNReal.ofReal (C * P)
  rw [ENNReal.ofReal_mul (hT.le.trans hTC)]
  exact hRet.trans ((add_le_add (mul_le_mul_right hD₂ _) le_rfl).trans
    (hf.le.trans (mul_le_mul_left hCC _)))

end IsotropicDrift.Foundations.FacesCore
