/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Strips.SourceMollification
public import IsotropicDrift.Frozen.Defs.NegNorm
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.Strips.SourceProduct
import IsotropicDrift.Foundations.PoincareForms.Morrey
import PDEFoundation.Sobolev.H1.Smooth
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Euler.L2Limit
import PDEFoundation.Measure.LpPower

/-!
# Testing the density fluctuation with a Hölder source

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)}

private theorem toReal_eLpNorm_two_eq {h : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict U)) :
    (eLpNorm h 2 (volume.restrict U)).toReal =
      Real.sqrt (∫ x in U, h x ^ 2) := by
  rw [← toReal_eLpNorm_two_sq_eq_integral_sq hh, Real.sqrt_sq ENNReal.toReal_nonneg]

private theorem memLp_top_of_continuousOn_closure (hU : MeasurableSet U)
    (hK : IsCompact (closure U)) {f : Vec d → ℝ} (hf : ContinuousOn f (closure U)) :
    MemLp f ⊤ (volume.restrict U) := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image hf.norm
  apply memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable hU) B
  filter_upwards [ae_restrict_mem hU] with x hx
  exact hB (mem_image_of_mem _ (subset_closure hx))

private theorem continuousOn_of_holderSeminorm_lt_top {S : Set (Vec d)} {s : ℝ}
    (hs : 0 < s) {f : Vec d → ℝ} (hf : holderSeminorm S s f < ⊤) :
    ContinuousOn f S := by
  apply PoincareForms.continuousOn_of_euclideanHolderSeminormLE hs (M := (holderSeminorm S s f).toReal)
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)
  have hN := Real.rpow_pos_of_pos (vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxy)) s
  apply (div_le_iff₀ hN).mp
  have h : ENNReal.ofReal (|f x - f y| / vecEuclideanNorm (x - y) ^ s) ≤ holderSeminorm S s f :=
    le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y
      (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
  exact (ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hN.le)).symm.le.trans
    (ENNReal.toReal_mono hf.ne h)

private theorem ae_norm_le_toReal_top {h : Vec d → ℝ}
    (hh : MemLp h ⊤ (volume.restrict U)) :
    ∀ᵐ x ∂volume.restrict U, ‖h x‖ ≤ (eLpNorm h ⊤ (volume.restrict U)).toReal := by
  have h := ae_le_eLpNormEssSup (f := h) (μ := volume.restrict U)
  rw [← eLpNorm_exponent_top hh.aestronglyMeasurable] at h
  exact h.mono fun x hx => by
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hh.eLpNorm_ne_top hx

private theorem norm_two_le_sqrt_volume_mul_top {h : Vec d → ℝ} (hvol : volume U ≠ ⊤)
    (hh : MemLp h ⊤ (volume.restrict U)) :
    (eLpNorm h 2 (volume.restrict U)).toReal ≤
      Real.sqrt (volume.real U) * (eLpNorm h ⊤ (volume.restrict U)).toReal := by
  have hi := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hh.aestronglyMeasurable
    (ae_norm_le_toReal_top hh)
  rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal hh.eLpNorm_ne_top,
    ENNReal.toReal_ofNat, ← one_div] at hi
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hvol) hh.eLpNorm_ne_top) hi
  simpa only [Measure.real, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] using hm

/-- The Hölder-source density estimate in Section 15. The bound K
is the normalized L² bound on the density fluctuation (K = 5 in the application).
All displayed integrals are in the unnormalized convention of Section 15. -/
theorem exists_holder_density_pairing_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R μ s K : ℝ},
      0 < R → 0 < μ → μ ≤ 1 → 0 < s → s ≤ 1 → 0 ≤ K →
      let U := cube z R
      ∀ {w f : Vec d → ℝ}, MemLp w ⊤ (volume.restrict U) →
      ENNReal.ofReal R⁻¹ * negNorm U w ≤ ENNReal.ofReal μ →
      Real.sqrt (∫ x in U, w x ^ 2) ≤ K * Real.sqrt (volume.real U) →
      holderSeminorm (closure U) s f < ⊤ →
      ∀ v : H10Function U,
        |∫ x in U, w x * (f x * v.toFun x)| ≤
          C * (R * μ * Real.sqrt (∫ x in U, f x ^ 2) *
              Real.sqrt (∫ x in U, vecNormSq (v.grad x)) +
            (1 + K) * μ ^ s * (R ^ s * (holderSeminorm U s f).toReal) *
              Real.sqrt (volume.real U) * Real.sqrt (∫ x in U, v.toFun x ^ 2)) := by
  obtain ⟨C, hC, hMoll⟩ := Strips.exists_cube_source_mollification_bounds d
  refine ⟨C, hC, ?_⟩
  intro z R μ s K hR hμ hμ1 hs hs1 hK U w f hw hn hW hf v
  have hU := PoincareForms.isOpenBoundedConvexDomain_cube z R
  have hvol := (PoincareForms.volume_cube_lt_top z hR).ne
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hvol
  let F := R ^ s * (holderSeminorm U s f).toReal
  let g := Strips.cubeMollifiedSource z R μ f
  obtain ⟨hg, hNg, hDg⟩ := hMoll z hR hμ hμ1 hs hs1 hf
  let G := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU (hg.of_le (by simp))
  have hfc := continuousOn_of_holderSeminorm_lt_top hs hf
  have hfTop := memLp_top_of_continuousOn_closure hU.isOpen.measurableSet
    hU.isBoundedDomain.isBounded.isCompact_closure hfc
  have hgTop := memLp_top_of_continuousOn_closure hU.isOpen.measurableSet
    hU.isBoundedDomain.isBounded.isCompact_closure hg.continuous.continuousOn
  have hgradTop : MemLp (fun x => vecEuclideanNorm (G.grad x)) ⊤ (volume.restrict U) := by
    apply memLp_top_of_continuousOn_closure hU.isOpen.measurableSet
      hU.isBoundedDomain.isBounded.isCompact_closure
    have hgc : Continuous (classicalGradient g) :=
      continuous_pi fun i => (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (continuous_vecEuclideanNorm.comp hgc).continuousOn
  have hf2 := hfTop.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)
  have hw2 := hw.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)
  let B := (eLpNorm (fun x => f x - g x) ⊤ (volume.restrict U)).toReal
  let D := (eLpNorm (fun x => vecEuclideanNorm (G.grad x)) ⊤ (volume.restrict U)).toReal
  have hb : B ≤ C * μ ^ s * F := le_trans (le_add_of_nonneg_right (by positivity)) hDg
  have hd : R * μ * D ≤ C * μ ^ s * F := le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg) hDg
  have hgf : Real.sqrt (∫ x in U, g x ^ 2) ≤ C * Real.sqrt (∫ x in U, f x ^ 2) := by
    have hg2 : MemLp g 2 (volume.restrict U) := G.memL2
    rw [← toReal_eLpNorm_two_eq hg2, ← toReal_eLpNorm_two_eq hf2]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf2.eLpNorm_ne_top) hNg
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using h
  have hgradG : Real.sqrt (∫ x in U, vecNormSq (G.grad x)) ≤ Real.sqrt (volume.real U) * D := by
    rw [← euclideanFieldLpNormOn_two_eq_sqrt_setIntegral_vecNormSq G.gradMemL2]
    exact norm_two_le_sqrt_volume_mul_top hvol hgradTop
  have hMain := Strips.abs_integral_source_mul_le_of_negNorm_le z hR hμ.le w hw hn G v
  change |∫ x in U, w x * (g x * v.toFun x)| ≤ _ at hMain
  let wv : Vec d → ℝ := fun x => w x * v.toFun x
  let err : Vec d → ℝ := fun x => f x - g x
  have hwv : IntegrableOn wv U := hw2.integrable_mul v.toH1Function.memL2
  have herr := hfTop.sub hgTop
  have hint (a : Vec d → ℝ) (ha : MemLp a ⊤ (volume.restrict U)) :
      IntegrableOn (fun x => w x * (a x * v.toFun x)) U := by
    have h := memLp_one_iff_integrable.mpr hwv
    apply (memLp_one_iff_integrable.mp (ha.fun_mul h)).congr
    exact Filter.Eventually.of_forall fun x => by dsimp [wv]; ring
  have hsplit : (∫ x in U, w x * (f x * v.toFun x)) =
      (∫ x in U, w x * (g x * v.toFun x)) + ∫ x in U, w x * (err x * v.toFun x) := by
    rw [← integral_add (hint g hgTop) (hint err herr)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp [err]; ring
  have hErr : |∫ x in U, w x * (err x * v.toFun x)| ≤
      B * (Real.sqrt (∫ x in U, w x ^ 2) * Real.sqrt (∫ x in U, v.toFun x ^ 2)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hI := (hw2.norm.integrable_mul v.toH1Function.memL2.norm).const_mul B
    have ha := integral_mono_ae ((hint err herr).norm) hI (ae_norm_le_toReal_top herr |>.mono
      fun x hx => by
        simp only [norm_mul]
        dsimp only [B, err] at hx ⊢
        calc
          _ ≤ ‖w x‖ * (B * ‖v.toFun x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (norm_nonneg _)
          _ = B * (‖w x‖ * ‖v.toFun x‖) := by ring)
    rw [integral_const_mul] at ha
    apply ha.trans
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    have h := (le_abs_self _).trans (abs_integral_mul_le_eLpNorm_two hw2.norm v.toH1Function.memL2.norm)
    rw [eLpNorm_norm _ hw2.aestronglyMeasurable, eLpNorm_norm _ v.toH1Function.memL2.aestronglyMeasurable,
      toReal_eLpNorm_two_eq hw2, toReal_eLpNorm_two_eq v.toH1Function.memL2] at h
    exact h
  have ha : 0 ≤ R * μ := mul_nonneg hR.le hμ.le
  have hM := hMain.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hgf (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right hgradG (Real.sqrt_nonneg _))) ha)
  have hE := hErr.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg)
  rw [hsplit]
  refine (abs_add_le ..).trans ((add_le_add hM hE).trans ?_)
  change R * μ * (C * Real.sqrt (∫ x in U, f x ^ 2) * Real.sqrt (∫ x in U, vecNormSq (v.grad x)) +
        Real.sqrt (volume.real U) * D * Real.sqrt (∫ x in U, v.toFun x ^ 2)) +
      B * (K * Real.sqrt (volume.real U) * Real.sqrt (∫ x in U, v.toFun x ^ 2)) ≤ _
  calc
    _ = C * (R * μ * Real.sqrt (∫ x in U, f x ^ 2) * Real.sqrt (∫ x in U, vecNormSq (v.grad x))) +
        (R * μ * D + K * B) * (Real.sqrt (volume.real U) * Real.sqrt (∫ x in U, v.toFun x ^ 2)) := by ring
    _ ≤ C * (R * μ * Real.sqrt (∫ x in U, f x ^ 2) * Real.sqrt (∫ x in U, vecNormSq (v.grad x))) +
        ((1 + K) * (C * μ ^ s * F)) * (Real.sqrt (volume.real U) * Real.sqrt (∫ x in U, v.toFun x ^ 2)) := by
      gcongr
      rw [add_mul, one_mul]
      exact add_le_add hd (mul_le_mul_of_nonneg_left hb hK)
    _ = _ := by dsimp only [F]; ring

end IsotropicDrift.Foundations.DirichletCore
