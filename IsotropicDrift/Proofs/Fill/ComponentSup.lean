/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ScalarFill
public import IsotropicDrift.Proofs.Fill.ScalarInterval
import IsotropicDrift.Foundations.Neumann.AnnulusGeometry
import IsotropicDrift.Proofs.Hierarchy.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Essential supremum for the component fill

Each lower-generation input on a cut component is the zero extension.
The scalar replacement is either zero or an average, so every
generation preserves the original essential supremum bound.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem ae_abs_le_top_norm_real {U : Set (Vec d)} {w : Vec d → ℝ}
    (hw : MemLp w ⊤ (volumeOn U)) :
    ∀ᵐ x ∂volumeOn U, |w x| ≤ (eLpNorm w ⊤ (volumeOn U)).toReal := by
  have he := ENNReal.ae_le_essSup (μ := volumeOn U) (fun x => ‖w x‖ₑ)
  change ∀ᵐ x ∂volumeOn U, ‖w x‖ₑ ≤ eLpNormEssSup w (volumeOn U) at he
  rw [← eLpNorm_exponent_top hw.aestronglyMeasurable] at he
  filter_upwards [he] with x hx
  have h := ENNReal.toReal_mono hw.ne hx
  rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h
  exact h

/-- Each scalar generation preserves an interval containing its initial data
and the zero replacement at each cut label. -/
theorem hierarchyComponentFill_interval (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (D : Set (Vec d)) (w : Vec d → ℝ) (m M : ℝ),
      (∀ β ∈ I, ¬ closedEBall β.center (3.50 * (cRad d * β.radius)) ⊆ D → 0 ∈ Icc m M) →
      AEMeasurable (D.indicator w) (volumeOn (fillBalls (↑I) 3.6)) →
      (∀ᵐ x ∂volumeOn (fillBalls (↑I) 3.6), D.indicator w x ∈ Icc m M) →
      AEMeasurable (hierarchyComponentFill I n D w) (volumeOn (fillBalls (↑I) 3.6)) ∧
        ∀ᵐ x ∂volumeOn (fillBalls (↑I) 3.6), hierarchyComponentFill I n D w x ∈ Icc m M := by
  apply forFillScales_fillSeparation (hierarchyFillCutoff_bounds hd)
  intro _ _ S hsep hcut n H I hH hI D w m M hCutZero hw hVal
  let U := fillBalls (↑I : Set (Label d)) 3.6
  let ξ := hierarchyFillCutoff (↑I : Set (Label d)) 3.30 3.46 3.50 3.58
  let B := fun β : Label d => eBall β.center (3.58 * (cRad d * β.radius))
  have hUfin : volume U ≠ ⊤ :=
    measure_biUnion_ne_top I.finite_toSet (fun _ _ => volume_eBall_ne_top _ _)
  have hc : 0 < cRad d := by unfold cRad; positivity
  have ha (β : Label d) (hβ : β ∈ I) : 0 < cRad d * β.radius :=
    mul_pos hc (hH.1.1 _ (hI hβ)).1
  have hcut' (β : Label d) (hβ : β ∈ I) := hcut n H (↑I) hH hI I.finite_toSet
    3.30 3.46 3.50 3.58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) β hβ
  have hMeas (β : Label d) (hβ : β ∈ I) : AEMeasurable (ξ β) (volumeOn U) := by
    have hh := (hcut' β hβ).1
    have hL : 0 ≤ (0.99 * 3.46 * (cRad d * β.radius) - 3.30 * (cRad d * β.radius))⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by norm_num) (ha β hβ).le))
    exact (hh.continuous hL).measurable.aemeasurable
  have hB (β : Label d) (hβ : β ∈ I) : B β ⊆ U := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨β, hβ,
      (show vecEuclideanNorm (x - β.center) < 3.58 * (cRad d * β.radius) from hx).trans_le
        (mul_le_mul_of_nonneg_right (by norm_num) (ha β hβ).le)⟩
  have hDisj (β : Label d) (hβ : β ∈ I) (γ : Label d) (hγ : γ ∈ I)
      (hne : β ≠ γ) (hgen : β.generation = γ.generation) : Disjoint (B β) (B γ) :=
    fillSamplingBalls_disjoint hH
      ((mul_le_mul_of_nonneg_right (by norm_num : (3.58 : ℝ) ≤ 9) hc.le).trans hsep)
      (hI hβ) (hI hγ) hne hgen
  have hZero (β : Label d) (hβ : β ∈ I) (x : Vec d) (hx : x ∉ B β) : ξ β x = 0 := by
    apply (hcut' β hβ).2.2.2.2.1
    intro he
    exact hx ((show vecEuclideanNorm (x - β.center) < 3.46 * (cRad d * β.radius) from he).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (ha β hβ).le))
  have hMean (β : Label d) (hβ : β ∈ I) (u : Vec d → ℝ) (hm : AEMeasurable u (volumeOn U))
      (hIcc : ∀ᵐ x ∂volumeOn U, u x ∈ Icc m M) : componentFillMean D β u ∈ Icc m M := by
    classical
    let r := cRad d * β.radius
    let A := eAnnulus β.center (3.30 * r) (3.58 * r)
    let K := max |m| |M|
    by_cases hcut : closedEBall β.center (3.50 * r) ⊆ D
    · rw [componentFillMean, ite_eq_left hcut]
      have hAU : A ⊆ U := fun x hx => hB β hβ (show x ∈ B β from hx.2)
      have hApos : 0 < volume A :=
        (isOpen_roundAnnulus β.center (3.30 * r) (3.58 * r)).measure_pos volume
          (roundAnnulus_nonempty (by omega) _ (mul_nonneg (by norm_num) (ha β hβ).le)
            (mul_lt_mul_of_pos_right (by norm_num) (ha β hβ)))
      have hAfin := ne_top_of_le_ne_top hUfin (measure_mono hAU)
      let : IsFiniteMeasure (volumeOn A) := isFiniteMeasure_restrict.mpr hAfin
      have hIccA := ae_restrict_of_ae_restrict_of_subset hAU hIcc
      have hInt : IntegrableOn u A := (integrable_const K).mono'
        (hm.mono_measure (Measure.restrict_mono_set volume hAU)).aestronglyMeasurable
        (hIccA.mono fun x hx => by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨((neg_le_neg (show -m ≤ K from (neg_le_abs m).trans (le_max_left _ _)))).trans (by simpa using hx.1),
            hx.2.trans ((le_abs_self M).trans (le_max_right _ _))⟩)
      exact fillAverage_mem_Icc hApos hAfin hInt hIccA
    · rw [componentFillMean, ite_eq_right hcut]
      exact hCutZero β hβ hcut
  exact fillScalarThrough_ae_mem_Icc I ξ (componentFillMean D) B hMeas
    (fun β hβ => (hcut' β hβ).2.1) hDisj hZero hMean _ hw hVal (n + 1)

/-- The cut scalar fill preserves the essential supremum, as in p.fill(ii)(d).
This value estimate also applies without a Sobolev assumption on the input. -/
theorem hierarchyComponentFill_sup (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (D : Set (Vec d)), MeasurableSet D → D ⊆ fillBalls (↑I) 3.6 →
      ∀ w : Vec d → ℝ, eLpNorm (hierarchyComponentFill I n D w) ⊤ (volumeOn D) ≤
        eLpNorm w ⊤ (volumeOn D) := by
  apply forFillScales_fillSeparation (hierarchyComponentFill_interval hd)
  intro _ _ _ _ hInterval n H I hH hI D hD hDU w
  by_cases hfin : eLpNorm w ⊤ (volumeOn D) = ⊤
  · rw [hfin]
    exact le_top
  have hw : MemLp w ⊤ (volumeOn D) := lt_top_iff_ne_top.mpr hfin
  let K := (eLpNorm w ⊤ (volumeOn D)).toReal
  let U := fillBalls (↑I : Set (Label d)) 3.6
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hu0 : MemLp (D.indicator w) ⊤ (volumeOn U) := by
    apply (memLp_indicator_iff_restrict hD).mpr
    rw [volumeOn, Measure.restrict_restrict_of_subset hDU]
    exact hw
  have hwK : ∀ᵐ x ∂volumeOn U, D.indicator w x ∈ Icc (-K) K := by
    have hh : ∀ᵐ x ∂volumeOn U, x ∈ D → |w x| ≤ K := by
      apply (ae_restrict_iff' hD).mp
      rw [volumeOn, Measure.restrict_restrict_of_subset hDU]
      exact ae_abs_le_top_norm_real hw
    filter_upwards [hh] with x hx
    by_cases hmem : x ∈ D
    · rw [indicator_of_mem hmem]
      exact abs_le.mp (hx hmem)
    · rw [indicator_of_notMem hmem]
      exact ⟨neg_nonpos.mpr hK, hK⟩
  obtain ⟨hMeas', hVal⟩ := hInterval n H I hH hI D w (-K) K
    (fun _ _ _ => ⟨neg_nonpos.mpr hK, hK⟩) hu0.aemeasurable hwK
  have hDM := Measure.restrict_mono_set volume hDU
  have hToD : AEMeasurable (hierarchyComponentFill I n D w) (volumeOn D) :=
    hMeas'.mono_measure hDM
  rw [eLpNorm_exponent_top hToD.aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_bound (ae_restrict_of_ae_restrict_of_subset hDU hVal |>.mono
    fun x hx => ?_)).trans_eq (ENNReal.ofReal_toReal hfin)
  change ‖hierarchyComponentFill I n D w x‖ ≤ K
  rw [Real.norm_eq_abs]
  exact abs_le.mpr hx

end IsotropicDrift.Construction

end
