/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.CutoffSupported
public import IsotropicDrift.Proofs.Fill.HierarchyL2
import IsotropicDrift.Proofs.Fill.AnnularStepHighLp
import IsotropicDrift.Proofs.Fill.GenerationLp
import IsotropicDrift.Proofs.Fill.FieldNorm
import IsotropicDrift.Proofs.Fill.SamplingGeometry

/-!
# Higher-exponent forward interior fill

The annular estimate and the disjoint sampling balls give a
stage-independent bound per generation on the forward (L^p) map.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Neumann

variable {d : ℕ}

/-- The estimate for every family of labels with supported cutoffs, at every scale. -/
theorem hierarchyFillL2_through_high_norm_core (hd : 3 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    {p₁ p₂ p₃ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₁₄ : p₁ < p₄)
    (h₁₂ : p₁ < 0.99 * p₂) (h₂₃ : p₂ < p₃) (h₃₄ : p₃ ≤ p₄) (h₄ : p₄ ≤ 9)
    :
    ∃ C : ℝ, 1 ≤ C ∧ 
      ∀ {dim : DimensionalConstants d} {α : ℝ} (S : ScaleParameters dim α)
        (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        FillCutoffSupported (↑I : Set (Label d)) p₁ p₂ p₃ p₄ →
        ∀ (U : Set (Vec d)), fillBalls (↑I) p₄ ⊆ U → volume U ≠ ⊤ →
          let t := ENNReal.ofReal p
          ∀ (j : ℕ) (Y : Vec d → Vec d), VecMemLp t U Y →
            let V := fillThrough I (hierarchyFillL2Step (by omega : 2 ≤ d) I hp₁ hp₁₄ p₂ p₃
              (fun _ => none)) j Y
            VecMemLp t U V ∧ vecLpNorm t U V ≤ ENNReal.ofReal (C ^ j) * vecLpNorm t U Y := by
  let K := (0.99 * p₂ - p₁)⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (sub_nonneg.mpr h₁₂.le)
  have hd' : 2 ≤ d := by omega
  obtain ⟨C, hC, hestimate⟩ := annularFillL2Step_high_norm hd' hp₁ hp₁₄ hp hK
  refine ⟨C, hC, ?_⟩
  intro dim α S n H I hH hI hsupp U hU hfin t j Y hY
  have hsep := fill_nine_cRad_le_rSep dim
  let B := fun β : Label d => eBall β.center (p₄ * (cRad d * β.radius))
  let step := hierarchyFillL2Step hd' I hp₁ hp₁₄ p₂ p₃ (fun _ => none)
  let ξ := hierarchyFillCutoff (↑I : Set (Label d)) p₁ p₂ p₃ p₄
  have h₂₄ := h₂₃.le.trans h₃₄
  have hc : 0 < cRad d := by unfold cRad; positivity
  have ha (β : Label d) (hβ : β ∈ I) : 0 < cRad d * β.radius :=
    mul_pos hc (hH.1.1 _ (hI hβ)).1
  have hBU (β : Label d) (hβ : β ∈ I) : B β ⊆ U :=
    fun _ hx => hU (mem_iUnion₂.mpr ⟨β, hβ, hx⟩)
  have hB (β : Label d) : MeasurableSet (B β) := by
    apply IsOpen.measurableSet
    exact isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hcut' (β : Label d) (hβ : β ∈ I) :=
    hierarchyFillCutoff_local hsupp h₁₂ (Finset.mem_coe.mpr hβ) (ha β hβ)
  have hstep (β : Label d) (hβ : β ∈ I) (w : Vec d → Vec d) :
      step β w = annularFillL2Step hd' β.center (mul_pos (ha β hβ) hp₁)
        (mul_lt_mul_of_pos_left hp₁₄ (ha β hβ)) (ξ β) none w := by
    change hierarchyFillL2Step hd' I hp₁ hp₁₄ p₂ p₃ (fun _ => none) β w = _
    rw [hierarchyFillL2Step, dite_eq_left (ha β hβ)]
  have hoff (β : Label d) (hβ : β ∈ I) (w : Vec d → Vec d) (x : Vec d) (hx : x ∉ B β) :
      step β w x = w x := by
    rw [hstep β hβ w]
    apply fillFieldStep_eq_of_cutoff_eq_zero (fun y => ((hcut' β hβ).2.1 y).1)
    apply (hcut' β hβ).2.2.2.1
    intro hy
    apply hx
    exact (show vecEuclideanNorm (x - β.center) < p₂ * (cRad d * β.radius) from hy).trans_le
      (mul_le_mul_of_nonneg_right h₂₄ (ha β hβ).le)
  have hlocal (β : Label d) (hβ : β ∈ I) (V : Set (Vec d)) (hBV : B β ⊆ V)
      (hV : volume V ≠ ⊤)
      (w : Vec d → Vec d) (hw : VecMemLp t V w) :
      VecMemLp t V (step β w) ∧ vecLpNorm t V (step β w) ≤ ENNReal.ofReal C * vecLpNorm t V w := by
    let r := cRad d * β.radius
    let A := roundAnnulus β.center (r * p₁) (r * p₄)
    have hA : A = eAnnulus β.center (p₁ * r) (p₄ * r) := by
      change roundAnnulus β.center (r * p₁) (r * p₄) = _
      rw [mul_comm r p₁, mul_comm r p₄]
      rfl
    have hAV : A ⊆ V := fun x hx => hBV (show x ∈ B β from (hA ▸ hx).2)
    obtain ⟨hLip, hRange, hOne, hZero, hGrad⟩ := hcut' β hβ
    change EucLip (0.99 * p₂ * r - p₁ * r)⁻¹ (ξ β) at hLip
    have hg : ∀ x, vecEuclideanNorm (classicalGradient (ξ β) x) ≤ K / r := by
      intro x
      have hh := hGrad x
      change vecEuclideanNorm (classicalGradient (ξ β) x) ≤ (0.99 * p₂ * r - p₁ * r)⁻¹ at hh
      rw [← sub_mul, mul_inv, ← div_eq_mul_inv] at hh
      exact hh
    have hξm := (hLip.continuous (inv_nonneg.mpr (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right h₁₂.le (ha β hβ).le)))).measurable
    have hOffA : ∀ x ∉ A, classicalGradient (ξ β) x = 0 := by
      rw [hA]
      exact fillCutoff_gradient_eq_zero_off_annulus (ha β hβ).le h₂₄ hRange hOne hZero
    have hVfin : volume V ≠ ⊤ := hV
    rw [hstep β hβ w]
    exact hestimate β.center (ha β hβ) V hAV hVfin (ξ β) hξm hRange hg hOffA w hw
  have hdisj (β : Label d) (hβ : β ∈ I) (γ : Label d) (hγ : γ ∈ I)
      (hne : β ≠ γ) (hgen : β.generation = γ.generation) : Disjoint (B β) (B γ) :=
    fillSamplingBalls_disjoint hH ((mul_le_mul_of_nonneg_right h₄ hc.le).trans hsep)
      (hI hβ) (hI hγ) hne hgen
  have hbound (β : Label d) (hβ : β ∈ I) (w : Vec d → Vec d) (hw : VecMemLp t U w) :
      vecLpNorm t (B β) (step β w) ≤ ENNReal.ofReal C * vecLpNorm t (B β) w :=
    (hlocal β hβ (B β) subset_rfl (ne_top_of_le_ne_top hfin (measure_mono (hBU β hβ))) w (fun i =>
      (hw i).mono_measure (Measure.restrict_mono_set volume (hBU β hβ)))).2
  have h := fillThrough_vecLpNorm_le ((ENNReal.ofReal_pos.mpr ((by norm_num : (0 : ℝ) < 2).trans_le hp)).ne')
    ENNReal.ofReal_ne_top
    I step B (fun β _ => hB β) hBU hdisj (ENNReal.one_le_ofReal.mpr hC) hoff
    (fun β hβ w hw => (hlocal β hβ U (hBU β hβ) hfin w hw).1) hbound j hY
  rw [← ENNReal.ofReal_pow ((zero_le_one : (0 : ℝ) ≤ 1).trans hC)] at h
  exact h

/-- Every generation of the unanchored hierarchy fill has a uniform
bound in each finite exponent at least two. -/
theorem hierarchyFillL2_through_high_norm (hd : 3 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    {p₁ p₂ p₃ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₁₄ : p₁ < p₄)
    (h₁₂ : p₁ < 0.99 * p₂) (h₂ : 1 ≤ p₂) (h₂₃ : p₂ < p₃) (h₃₄ : p₃ ≤ p₄) (h₄ : p₄ ≤ 9)
    :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (U : Set (Vec d)), fillBalls (↑I) p₄ ⊆ U → volume U ≠ ⊤ →
          let t := ENNReal.ofReal p
          ∀ (j : ℕ) (Y : Vec d → Vec d), VecMemLp t U Y →
            let V := fillThrough I (hierarchyFillL2Step (by omega : 2 ≤ d) I hp₁ hp₁₄ p₂ p₃
              (fun _ => none)) j Y
            VecMemLp t U V ∧ vecLpNorm t U V ≤ ENNReal.ofReal (C ^ j) * vecLpNorm t U Y := by
  obtain ⟨C, hC, h⟩ := hierarchyFillL2_through_high_norm_core hd hp hp₁ hp₁₄ h₁₂ h₂₃ h₃₄ h₄
  refine ⟨C, hC, ?_⟩
  apply forFillScales_fillSeparation (fillCutoffSupported_of_scales hd)
  intro _ _ S _ hs n H I hH hI
  exact h S n H I hH hI
    (hs n H (↑I) hH hI I.finite_toSet p₁ p₂ p₃ p₄ h₁₂ h₂ h₂₃.le (h₃₄.trans h₄))

end IsotropicDrift.Construction

end
