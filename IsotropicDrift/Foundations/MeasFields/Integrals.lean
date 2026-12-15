/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurable functionals of random fields

For a field with a jointly measurable version the following are measurable in the parameter:
almost-everywhere predicates, Lebesgue and Bochner integrals, every `eLpNorm` (including the
exponents `0` and `∞`), essential suprema, and integrability.  Each statement also has a form on a
random set whose graph is measurable.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} [SFinite μ]

/-- "`P ω x` for a.e. `x`" is a measurable event when `P` has a measurable graph. -/
theorem measurableSet_ae_mem {S : Set (Ω × α)} (hS : MeasurableSet S) :
    MeasurableSet {ω | ∀ᵐ x ∂μ, (ω, x) ∈ S} := by
  have h : Measurable fun ω => μ (Prod.mk ω ⁻¹' Sᶜ) := measurable_measure_prodMk_left hS.compl
  have heq : {ω | ∀ᵐ x ∂μ, (ω, x) ∈ S} = (fun ω => μ (Prod.mk ω ⁻¹' Sᶜ)) ⁻¹' {0} := by
    ext ω
    exact ae_iff
  rw [heq]
  exact h (measurableSet_singleton 0)

/-- The real essential supremum is the real part of the extended one, junk values included. -/
theorem essSup_real_eq_toReal_essSup (μ : Measure α) (f : α → ℝ) :
    essSup f μ = (essSup (fun x => (f x : EReal)) μ).toReal := by
  set e := essSup (fun x => (f x : EReal)) μ with he
  have hmem : ∀ a : ℝ, (∀ᵐ x ∂μ, f x ≤ a) ↔ e ≤ (a : EReal) := by
    intro a
    constructor
    · intro h
      exact essSup_le_of_ae_le _ (h.mono fun x hx => EReal.coe_le_coe_iff.2 hx)
    · intro h
      exact (ae_le_essSup (f := fun x => (f x : EReal)) (μ := μ)).mono
        fun x hx => EReal.coe_le_coe_iff.1 (hx.trans h)
  have hset : {a : ℝ | ∀ᵐ x ∂μ, f x ≤ a} = {a : ℝ | e ≤ (a : EReal)} := Set.ext hmem
  rw [essSup_eq_sInf]
  have hset' : {a : ℝ | μ {x | a < f x} = 0} = {a : ℝ | e ≤ (a : EReal)} := by
    rw [← hset]
    ext a
    simp only [mem_ofPred_eq, ae_iff, not_le]
  rw [hset']
  induction e with
  | bot => simp
  | top =>
    have : {a : ℝ | (⊤ : EReal) ≤ (a : EReal)} = ∅ := by
      ext a
      simp
    rw [this, Real.sInf_empty, EReal.toReal_top]
  | coe r =>
    have : {a : ℝ | (r : EReal) ≤ (a : EReal)} = Ici r := by
      ext a
      simp
    rw [this, csInf_Ici, EReal.toReal_coe]

namespace HasMeasVersion

variable {F : Ω → α → β}

/-- "Almost every value of the field lies in a measurable set" is a measurable event. -/
theorem measurableSet_ae (hF : HasMeasVersion μ F) {S : Set (α × β)} (hS : MeasurableSet S) :
    MeasurableSet {ω | ∀ᵐ x ∂μ, (x, F ω x) ∈ S} := by
  obtain ⟨G, hG, hGF⟩ := hF
  have h := measurableSet_ae_mem (μ := μ)
    (hS.preimage (measurable_snd.prodMk hG) : MeasurableSet {p : Ω × α | (p.2, G p) ∈ S})
  convert h using 1
  ext ω
  change (∀ᵐ x ∂μ, (x, F ω x) ∈ S) ↔ ∀ᵐ x ∂μ, (x, G (ω, x)) ∈ S
  refine eventually_congr ?_
  filter_upwards [hGF ω] with x hx
  rw [hx]

/-- Almost-everywhere inequalities between two fields are measurable events. -/
theorem measurableSet_ae_le {f g : Ω → α → ℝ} (hf : HasMeasVersion μ f)
    (hg : HasMeasVersion μ g) : MeasurableSet {ω | ∀ᵐ x ∂μ, f ω x ≤ g ω x} :=
  (hf.prodMk hg).measurableSet_ae (S := {q | q.2.1 ≤ q.2.2})
    (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))

/-- Almost-everywhere equality of two fields is a measurable event. -/
theorem measurableSet_ae_eq {f g : Ω → α → ℝ} (hf : HasMeasVersion μ f)
    (hg : HasMeasVersion μ g) : MeasurableSet {ω | f ω =ᵐ[μ] g ω} :=
  (hf.prodMk hg).measurableSet_ae (S := {q | q.2.1 = q.2.2})
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd))

/-- The Lebesgue integral of a nonnegative field. -/
theorem measurable_lintegral {F : Ω → α → ℝ≥0∞} (hF : HasMeasVersion μ F) :
    Measurable fun ω => ∫⁻ x, F ω x ∂μ := by
  obtain ⟨G, hG, hGF⟩ := hF
  have h : Measurable fun ω => ∫⁻ x, G (ω, x) ∂μ := hG.lintegral_prod_right'
  convert h using 1
  funext ω
  exact lintegral_congr_ae (hGF ω).symm

/-- The Bochner integral of a field (zero where not integrable). -/
theorem measurable_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F : Ω → α → E}
    (hF : HasMeasVersion μ F) : Measurable fun ω => ∫ x, F ω x ∂μ := by
  obtain ⟨G, hG, hGF⟩ := hF
  have h : StronglyMeasurable fun ω => ∫ x, G (ω, x) ∂μ :=
    hG.stronglyMeasurable.integral_prod_right'
  convert h.measurable using 1
  funext ω
  exact integral_congr_ae (hGF ω).symm

/-- Integrability of a field is a measurable event. -/
theorem measurableSet_integrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {F : Ω → α → E} (hF : HasMeasVersion μ F) :
    MeasurableSet {ω | Integrable (F ω) μ} := by
  have h : Measurable fun ω => ∫⁻ x, ‖F ω x‖ₑ ∂μ := hF.enorm.measurable_lintegral
  have heq : {ω | Integrable (F ω) μ} = {ω | ∫⁻ x, ‖F ω x‖ₑ ∂μ < ∞} := by
    ext ω
    exact ⟨fun hi => hi.2, fun hi => ⟨hF.aestronglyMeasurable ω, hi⟩⟩
  rw [heq]
  exact measurableSet_lt h measurable_const

/-- Essential suprema of fields with values in a complete linear order (`ℝ≥0∞`, `EReal`). -/
theorem measurable_essSup [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [BorelSpace β] [SecondCountableTopology β] {F : Ω → α → β} (hF : HasMeasVersion μ F) :
    Measurable fun ω => essSup (F ω) μ := by
  refine measurable_of_Iic fun c => ?_
  have heq : (fun ω => essSup (F ω) μ) ⁻¹' Iic c =
      {ω | ∀ᵐ x ∂μ, (x, F ω x) ∈ Prod.snd ⁻¹' Iic c} := by
    ext ω
    constructor
    · intro h
      exact (ae_le_essSup (f := F ω) (μ := μ)).mono fun x hx => hx.trans h
    · intro h
      exact essSup_le_of_ae_le c h
  rw [heq]
  exact hF.measurableSet_ae (measurable_snd measurableSet_Iic)

/-- The essential supremum norm. -/
theorem measurable_eLpNormEssSup {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {F : Ω → α → E} (hF : HasMeasVersion μ F) :
    Measurable fun ω => eLpNormEssSup (F ω) μ :=
  hF.enorm.measurable_essSup

/-- Every `L^p` seminorm, `0 ≤ p ≤ ∞`, of a field is measurable. -/
theorem measurable_eLpNorm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {F : Ω → α → E} (hF : HasMeasVersion μ F)
    (p : ℝ≥0∞) : Measurable fun ω => eLpNorm (F ω) p μ := by
  have hm : ∀ ω, AEStronglyMeasurable (F ω) μ := fun ω => hF.aestronglyMeasurable ω
  by_cases h0 : p = 0
  · have : (fun ω => eLpNorm (F ω) p μ) = fun _ => 0 := by
      funext ω
      rw [h0, eLpNorm_exponent_zero (hm ω)]
    rw [this]
    exact measurable_const
  by_cases htop : p = ∞
  · have : (fun ω => eLpNorm (F ω) p μ) = fun ω => eLpNormEssSup (F ω) μ := by
      funext ω
      rw [htop, eLpNorm_exponent_top (hm ω)]
    rw [this]
    exact hF.measurable_eLpNormEssSup
  have : (fun ω => eLpNorm (F ω) p μ) =
      fun ω => (∫⁻ x, ‖F ω x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
    funext ω
    exact eLpNorm_eq_lintegral_rpow_enorm_toReal h0 htop (hm ω)
  rw [this]
  exact (hF.enorm.comp (measurable_id.pow_const p.toReal)).measurable_lintegral.pow_const _

/-- Membership in `L^p` is a measurable event. -/
theorem measurableSet_memLp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {F : Ω → α → E} (hF : HasMeasVersion μ F)
    (p : ℝ≥0∞) : MeasurableSet {ω | MemLp (F ω) p μ} :=
  measurableSet_lt (hF.measurable_eLpNorm p) measurable_const

/-- The real essential supremum (with the library junk values) of a real field. -/
theorem measurable_essSup_real {F : Ω → α → ℝ} (hF : HasMeasVersion μ F) :
    Measurable fun ω => essSup (F ω) μ := by
  have hE : Measurable fun ω => essSup (fun x => (F ω x : EReal)) μ :=
    (hF.comp measurable_coe_real_ereal).measurable_essSup
  have heq : (fun ω => essSup (F ω) μ) =
      fun ω => (essSup (fun x => (F ω x : EReal)) μ).toReal := by
    funext ω
    exact essSup_real_eq_toReal_essSup μ (F ω)
  rw [heq]
  exact measurable_ereal_toReal.comp hE

/-! ### Functionals on random sets -/

section RandomSet

variable {A : Ω → Set α} (hA : MeasurableSet {p : Ω × α | p.2 ∈ A p.1})

include hA

omit [SFinite μ] in
/-- The sections of a set with measurable graph are measurable. -/
theorem measurableSet_section (ω : Ω) : MeasurableSet (A ω) :=
  hA.preimage (measurable_prodMk_left (x := ω))

/-- The measure of a random set. -/
theorem measurable_measure_section : Measurable fun ω => μ (A ω) :=
  measurable_measure_prodMk_left hA

/-- The Lebesgue integral over a random set. -/
theorem measurable_setLIntegral {F : Ω → α → ℝ≥0∞} (hF : HasMeasVersion μ F) :
    Measurable fun ω => ∫⁻ x in A ω, F ω x ∂μ := by
  have h := (hF.indicator hA).measurable_lintegral
  convert h using 1
  funext ω
  exact (lintegral_indicator (measurableSet_section hA ω) _).symm

/-- The Bochner integral over a random set. -/
theorem measurable_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F : Ω → α → E}
    (hF : HasMeasVersion μ F) : Measurable fun ω => ∫ x in A ω, F ω x ∂μ := by
  have h := (hF.indicator hA).measurable_integral
  convert h using 1
  funext ω
  exact (integral_indicator (measurableSet_section hA ω)).symm

/-- Every `L^p` seminorm over a random set. -/
theorem measurable_eLpNorm_restrict {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {F : Ω → α → E} (hF : HasMeasVersion μ F)
    (p : ℝ≥0∞) : Measurable fun ω => eLpNorm (F ω) p (μ.restrict (A ω)) := by
  have h := (hF.indicator hA).measurable_eLpNorm p
  convert h using 1
  funext ω
  exact (eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_section hA ω)).symm

/-- Essential supremum over a random set. -/
theorem measurable_essSup_restrict {F : Ω → α → ℝ≥0∞} (hF : HasMeasVersion μ F) :
    Measurable fun ω => essSup (F ω) (μ.restrict (A ω)) := by
  have h := (hF.indicator hA).measurable_essSup
  convert h using 1
  funext ω
  exact (ENNReal.essSup_indicator_eq_essSup_restrict (measurableSet_section hA ω)).symm

/-- The real essential supremum over a random set. -/
theorem measurable_essSup_real_restrict {F : Ω → α → ℝ} (hF : HasMeasVersion μ F) :
    Measurable fun ω => essSup (F ω) (μ.restrict (A ω)) := by
  have hE : Measurable fun ω => essSup (fun x => (F ω x : EReal)) (μ.restrict (A ω)) := by
    refine measurable_of_Iic fun c => ?_
    obtain ⟨G, hG, hGF⟩ := hF
    have h := measurableSet_ae_mem (μ := μ)
      (S := {p : Ω × α | p.2 ∈ A p.1 → (G p : EReal) ≤ c})
      (by
        have : {p : Ω × α | p.2 ∈ A p.1 → (G p : EReal) ≤ c} =
            {p : Ω × α | p.2 ∈ A p.1}ᶜ ∪ {p | (G p : EReal) ≤ c} := by
          ext p
          simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
        rw [this]
        exact hA.compl.union
          (measurableSet_le (measurable_coe_real_ereal.comp hG) measurable_const))
    convert h using 1
    ext ω
    have hmem : essSup (fun x => (F ω x : EReal)) (μ.restrict (A ω)) ≤ c ↔
        ∀ᵐ x ∂μ.restrict (A ω), (F ω x : EReal) ≤ c :=
      ⟨fun h => (ae_le_essSup (f := fun x => (F ω x : EReal))
        (μ := μ.restrict (A ω))).mono fun x hx => hx.trans h,
        fun h => essSup_le_of_ae_le c h⟩
    rw [mem_preimage, mem_Iic, hmem, ae_restrict_iff' (measurableSet_section hA ω),
      mem_ofPred_eq]
    refine eventually_congr ?_
    filter_upwards [hGF ω] with x hx
    simp only [hx]
  have heq : (fun ω => essSup (F ω) (μ.restrict (A ω))) =
      fun ω => (essSup (fun x => (F ω x : EReal)) (μ.restrict (A ω))).toReal := by
    funext ω
    exact essSup_real_eq_toReal_essSup _ (F ω)
  rw [heq]
  exact measurable_ereal_toReal.comp hE

end RandomSet

end HasMeasVersion

end IsotropicDrift.Foundations.MeasFields
