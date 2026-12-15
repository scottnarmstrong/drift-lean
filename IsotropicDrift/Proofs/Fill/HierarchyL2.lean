/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.CutoffSupported
public import IsotropicDrift.Proofs.Fill.AnnularStepEstimate
public import IsotropicDrift.Proofs.Fill.ScalarFill
public import IsotropicDrift.Proofs.Fill.GenerationLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The hierarchy field fill in (L²)

The local annular operators use the physical radii of the labels. The
generation composition has a uniform estimate, including for exterior
anchors with a uniform volume ratio.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A local square-integrable step for a label of a scalar fill. -/
@[expose] noncomputable def hierarchyFillL2Step (hd : 2 ≤ d) (I : Finset (Label d))
    {p₁ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₁₄ : p₁ < p₄) (p₂ p₃ : ℝ)
    (anchor : Label d → Option (Set (Vec d))) (β : Label d)
    (Y : Vec d → Vec d) : Vec d → Vec d :=
  open scoped Classical in
  let r := cRad d * β.radius
  if hr : 0 < r then
    annularFillL2Step hd β.center (mul_pos hr hp₁) (mul_lt_mul_of_pos_left hp₁₄ hr)
      (hierarchyFillCutoff (↑I) p₁ p₂ p₃ p₄ β) (anchor β) Y
  else Y

/-- The square-integrable field fill composed in increasing generation. -/
@[expose] noncomputable def hierarchyFillL2 (hd : 2 ≤ d) (I : Finset (Label d))
    {p₁ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₁₄ : p₁ < p₄) (p₂ p₃ : ℝ) (n : ℕ)
    (anchor : Label d → Option (Set (Vec d))) (Y : Vec d → Vec d) : Vec d → Vec d :=
  fillThrough I (hierarchyFillL2Step hd I hp₁ hp₁₄ p₂ p₃ anchor) (n + 1) Y

/-- The gradient of a fill cutoff vanishes outside the open sampling annulus. -/
theorem fillCutoff_gradient_eq_zero_off_annulus
    {z : Vec d} {a p₁ p₂ p₄ : ℝ} (ha : 0 ≤ a) (hp : p₂ ≤ p₄) {ξ : Vec d → ℝ}
    (hRange : ∀ x, ξ x ∈ Icc (0 : ℝ) 1)
    (hOne : ∀ x ∈ closedEBall z (p₁ * a), ξ x = 1)
    (hZero : ∀ x ∉ eBall z (p₂ * a), ξ x = 0) :
    ∀ x ∉ eAnnulus z (p₁ * a) (p₄ * a), classicalGradient ξ x = 0 := by
  intro x hx
  by_cases he : vecEuclideanNorm (x - z) ≤ p₁ * a
  · exact fillGradient_eq_zero_of_cutoff_eq_one (fun y => (hRange y).2) (hOne x he)
  · apply fillGradient_eq_zero_of_cutoff_eq_zero (fun y => (hRange y).1)
    apply hZero
    intro h
    have hd : vecEuclideanNorm (x - z) < p₂ * a := h
    exact hx ⟨lt_of_not_ge he, hd.trans_le (mul_le_mul_of_nonneg_right hp ha)⟩

/-- The estimate for every family of labels with supported cutoffs, at every scale. -/
theorem hierarchyFillL2_through_norm_core (hd : 3 ≤ d)
    {p₁ p₂ p₃ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₁₄ : p₁ < p₄)
    (h₁₂ : p₁ < 0.99 * p₂) (h₂₃ : p₂ < p₃) (h₃₄ : p₃ ≤ p₄) (h₄ : p₄ ≤ 9)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 1 ≤ C ∧ 
      ∀ {dim : DimensionalConstants d} {α : ℝ} (S : ScaleParameters dim α)
        (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        FillCutoffSupported (↑I : Set (Label d)) p₁ p₂ p₃ p₄ →
        ∀ (U : Set (Vec d)), fillBalls (↑I) p₄ ⊆ U →
        ∀ (anchor : Label d → Option (Set (Vec d))),
          (∀ β ∈ I, ∀ Z, anchor β = some Z →
            let A := eAnnulus β.center (p₁ * (cRad d * β.radius)) (p₄ * (cRad d * β.radius))
            Z ⊆ A ∧ 0 < volume Z ∧ volume Z ≠ ⊤ ∧ volume A ≤ ENNReal.ofReal Q * volume Z) →
          ∀ (j : ℕ) (Y : Vec d → Vec d), VecMemLp 2 U Y →
            let V := fillThrough I (hierarchyFillL2Step (by omega : 2 ≤ d) I hp₁ hp₁₄ p₂ p₃ anchor) j Y
            VecMemLp 2 U V ∧ vecLpNorm 2 U V ≤ ENNReal.ofReal (C ^ j) * vecLpNorm 2 U Y := by
  let K := (0.99 * p₂ - p₁)⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (sub_nonneg.mpr h₁₂.le)
  have hd' : 2 ≤ d := by omega
  obtain ⟨C, hC, hestimate⟩ := annularFillL2Step_norm hd' hp₁ hp₁₄ hK hQ
  refine ⟨C, hC, ?_⟩
  intro dim α S n H I hH hI hsupp U hU anchor hanchor j Y hY
  have hsep := fill_nine_cRad_le_rSep dim
  let B := fun β : Label d => eBall β.center (p₄ * (cRad d * β.radius))
  let step := hierarchyFillL2Step hd' I hp₁ hp₁₄ p₂ p₃ anchor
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
        (mul_lt_mul_of_pos_left hp₁₄ (ha β hβ)) (ξ β) (anchor β) w := by
    change hierarchyFillL2Step hd' I hp₁ hp₁₄ p₂ p₃ anchor β w = _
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
      (w : Vec d → Vec d) (hw : VecMemLp 2 V w) :
      VecMemLp 2 V (step β w) ∧ vecLpNorm 2 V (step β w) ≤ ENNReal.ofReal C * vecLpNorm 2 V w := by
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
    have hanchor' (Z : Set (Vec d)) (hZ : anchor β = some Z) :
        Z ⊆ A ∧ 0 < volume Z ∧ volume Z ≠ ⊤ ∧ volume A ≤ ENNReal.ofReal Q * volume Z := by
      rw [hA]
      exact hanchor β hβ Z hZ
    rw [hstep β hβ w]
    exact hestimate β.center (ha β hβ) V hAV (ξ β) hξm hRange hg hOffA
      (anchor β) hanchor' w hw
  have hdisj (β : Label d) (hβ : β ∈ I) (γ : Label d) (hγ : γ ∈ I)
      (hne : β ≠ γ) (hgen : β.generation = γ.generation) : Disjoint (B β) (B γ) :=
    fillSamplingBalls_disjoint hH ((mul_le_mul_of_nonneg_right h₄ hc.le).trans hsep)
      (hI hβ) (hI hγ) hne hgen
  have hbound (β : Label d) (hβ : β ∈ I) (w : Vec d → Vec d) (hw : VecMemLp 2 U w) :
      vecLpNorm 2 (B β) (step β w) ≤ ENNReal.ofReal C * vecLpNorm 2 (B β) w :=
    (hlocal β hβ (B β) subset_rfl w (fun i =>
      (hw i).mono_measure (Measure.restrict_mono_set volume (hBU β hβ)))).2
  have h := fillThrough_vecLpNorm_le (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    I step B (fun β _ => hB β) hBU hdisj (ENNReal.one_le_ofReal.mpr hC) hoff
    (fun β hβ w hw => (hlocal β hβ U (hBU β hβ) w hw).1) hbound j hY
  rw [← ENNReal.ofReal_pow ((zero_le_one : (0 : ℝ) ≤ 1).trans hC)] at h
  exact h

/-- The forward (L²) bound over explicit admissible hierarchy data.
The constant is fixed before the scale parameters and the stage. -/
theorem hierarchyFillL2_through_norm (hd : 3 ≤ d)
    {p₁ p₂ p₃ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₁₄ : p₁ < p₄)
    (h₁₂ : p₁ < 0.99 * p₂) (h₂ : 1 ≤ p₂) (h₂₃ : p₂ < p₃) (h₃₄ : p₃ ≤ p₄) (h₄ : p₄ ≤ 9)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (U : Set (Vec d)), fillBalls (↑I) p₄ ⊆ U →
        ∀ (anchor : Label d → Option (Set (Vec d))),
          (∀ β ∈ I, ∀ Z, anchor β = some Z →
            let A := eAnnulus β.center (p₁ * (cRad d * β.radius)) (p₄ * (cRad d * β.radius))
            Z ⊆ A ∧ 0 < volume Z ∧ volume Z ≠ ⊤ ∧ volume A ≤ ENNReal.ofReal Q * volume Z) →
          ∀ (j : ℕ) (Y : Vec d → Vec d), VecMemLp 2 U Y →
            let V := fillThrough I (hierarchyFillL2Step (by omega : 2 ≤ d) I hp₁ hp₁₄ p₂ p₃ anchor) j Y
            VecMemLp 2 U V ∧ vecLpNorm 2 U V ≤ ENNReal.ofReal (C ^ j) * vecLpNorm 2 U Y := by
  obtain ⟨C, hC, h⟩ := hierarchyFillL2_through_norm_core hd hp₁ hp₁₄ h₁₂ h₂₃ h₃₄ h₄ hQ
  refine ⟨C, hC, ?_⟩
  apply forFillScales_fillSeparation (fillCutoffSupported_of_scales hd)
  intro _ _ S _ hs n H I hH hI
  exact h S n H I hH hI
    (hs n H (↑I) hH hI I.finite_toSet p₁ p₂ p₃ p₄ h₁₂ h₂ h₂₃.le (h₃₄.trans h₄))

/-- Specialize the forward bound to all generations of the hierarchy. -/
theorem hierarchyFillL2_norm (hd : 3 ≤ d)
    {p₁ p₂ p₃ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₁₄ : p₁ < p₄)
    (h₁₂ : p₁ < 0.99 * p₂) (h₂ : 1 ≤ p₂) (h₂₃ : p₂ < p₃) (h₃₄ : p₃ ≤ p₄) (h₄ : p₄ ≤ 9)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (U : Set (Vec d)), fillBalls (↑I) p₄ ⊆ U →
        ∀ (anchor : Label d → Option (Set (Vec d))),
          (∀ β ∈ I, ∀ Z, anchor β = some Z →
            let A := eAnnulus β.center (p₁ * (cRad d * β.radius)) (p₄ * (cRad d * β.radius))
            Z ⊆ A ∧ 0 < volume Z ∧ volume Z ≠ ⊤ ∧ volume A ≤ ENNReal.ofReal Q * volume Z) →
          ∀ (Y : Vec d → Vec d), VecMemLp 2 U Y →
            let V := hierarchyFillL2 (by omega : 2 ≤ d) I hp₁ hp₁₄ p₂ p₃ n anchor Y
            VecMemLp 2 U V ∧ vecLpNorm 2 U V ≤ ENNReal.ofReal (C ^ (n + 1)) * vecLpNorm 2 U Y := by
  obtain ⟨C, hC, h⟩ := hierarchyFillL2_through_norm hd hp₁ hp₁₄ h₁₂ h₂ h₂₃ h₃₄ h₄ hQ
  refine ⟨C, hC, ?_⟩
  apply forFillScales_fillSeparation h
  intro _ _ _ _ he n H I hH hI U hU anchor ha
  exact he n H I hH hI U hU anchor ha (n + 1)

end IsotropicDrift.Construction

end
