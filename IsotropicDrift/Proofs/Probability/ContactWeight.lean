/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Probability.CapTail
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.SeparatedProb.Contact
import IsotropicDrift.Foundations.SeparatedProb.Specializations
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! # The expectation of the contact core weight (Section 14) -/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem choose_le_count {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {h : ℕ} {ω : Realization d} {A W : Finset (Fin d → ℤ)}
    (hA : W ⊆ A)
    (hsep : ∀ w ∈ W, ∀ v ∈ W, w ≠ v → 64 * p.S.r h ≤ dist (latticePoint w) (latticePoint v))
    (hf : ∀ w ∈ W, failure p run h (good p kit run h) w ω) (k : ℕ) :
    W.card.choose k ≤ sepFailureCount p kit run h k A ω := by
  classical
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub.trans hA, hcard⟩,
    fun w hw v hv hne => hsep w (hsub hw) v (hsub hv) hne,
    fun w hw => hf w (hsub hw)⟩

private theorem lintegral_count_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Realization d} {p : ConstructionParams d} {kit : Kit d}
    {run : Run d} {h : ℕ} (A : Finset (Fin d → ℤ))
    (hF : ∀ w, NullMeasurableSet {ω | failure p run h (good p kit run h) w (X ω)} P) (k : ℕ) :
    let F (ω : Ω) : ℝ := sepFailureCount p kit run h k A (X ω)
    Integrable F P ∧
      ENNReal.ofReal (∫ ω, F ω ∂P) =
        ∫⁻ ω, (sepFailureCount p kit run h k A (X ω) : ℝ≥0∞) ∂P := by
  classical
  let F (ω : Ω) : ℝ := sepFailureCount p kit run h k A (X ω)
  have hm := aemeasurable_sepFailureCount A k hF
  have ha : AEMeasurable F P :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp_aemeasurable hm
  have hn (ω : Ω) : 0 ≤ F ω := Nat.cast_nonneg _
  have hi : Integrable F P := (integrable_const ((A.powersetCard k).card : ℝ)).mono'
    ha.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hn ω)]
      dsimp [F]
      exact_mod_cast (show sepFailureCount p kit run h k A (X ω) ≤ (A.powersetCard k).card from
        Finset.card_filter_le _ _))
  refine ⟨hi, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  exact lintegral_congr fun ω => ENNReal.ofReal_natCast _

private theorem sep_count_ae_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Realization d} {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {h : ℕ} (A : Finset (Fin d → ℤ)) {k : ℕ} (hk : 1 ≤ k)
    (hzero : ∀ w, P {ω | failure p run h (good p kit run h) w (X ω)} = 0) :
    ∀ᵐ ω ∂P, sepFailureCount p kit run h k A (X ω) = 0 := by
  classical
  have hν (w : Fin d → ℤ) : ∀ᵐ ω ∂P, ¬ failure p run h (good p kit run h) w (X ω) :=
    ae_iff.mpr (by simpa only [not_not] using hzero w)
  filter_upwards [ae_all_iff.mpr hν] with ω hω
  apply Finset.card_eq_zero.mpr
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨hmem, _, hfail⟩ := Finset.mem_filter.mp hs
  have hs' := (Finset.mem_powersetCard.mp hmem).2
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (hs' ▸ hk)
  exact hω w (hfail w hw)

private theorem expected_contact_series {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Realization d} {p : ConstructionParams d} {kit : Kit d}
    {run : Run d} {h : ℕ} (A : Finset (Fin d → ℤ)) (q v : ℝ) (hv : 0 ≤ v)
    (hF : ∀ w : Fin d → ℤ, NullMeasurableSet {ω | failure p run h (good p kit run h) w (X ω)} P ∧
      P {ω | failure p run h (good p kit run h) w (X ω)} ≤ ENNReal.ofReal q)
    (hM : ∀ k : ℕ, 1 ≤ k →
      ∫⁻ ω, (sepFailureCount p kit run h k A (X ω) : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (((A.card : ℝ) * q) ^ k / k.factorial)) :
    let S := SeparatedProb.separatedGenerating A.card v
      (fun k ω => (sepFailureCount p kit run h k A (X ω) : ℝ))
    Integrable S P ∧ (∫ ω, S ω ∂P) ≤ Real.exp (v * max 0 ((A.card : ℝ) * q)) - 1 := by
  let F (k : ℕ) (ω : Ω) : ℝ := sepFailureCount p kit run h k A (X ω)
  have hI := lintegral_count_ofReal A (fun w => (hF w).1)
  have hi : ∀ k, Integrable (F k) P := fun k => (hI k).1
  refine ⟨integrable_finsetSum _ (fun i _ => (hi (i + 1)).const_mul _), ?_⟩
  apply SeparatedProb.expected_separated_generating _ _ _ _ hv (le_max_left _ _) hi
  intro k
  by_cases hk : k = 0
  · subst k
    have hF0 (ω) : F 0 ω = 1 := by
      classical
      simp [F, sepFailureCount, Finset.powersetCard_zero, Finset.filter_singleton]
    simp only [hF0, integral_const, probReal_univ, smul_eq_mul, one_mul, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, le_refl]
  · have hk' : 1 ≤ k := by omega
    by_cases hq : 0 ≤ q
    · have hq' := mul_nonneg (Nat.cast_nonneg A.card) hq
      have hh := (hI k).2.trans_le (hM k hk')
      rw [max_eq_right hq']
      exact (ENNReal.ofReal_le_ofReal_iff
        (div_nonneg (pow_nonneg hq' _) (Nat.cast_nonneg _))).mp hh
    · have hz := sep_count_ae_zero A hk' (fun w => le_antisymm (by
        simpa only [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hq)] using (hF w).2) bot_le)
      rw [integral_congr_ae (g := fun _ => 0) (hz.mono fun ω hω => by simp only [F, hω, Nat.cast_zero]),
        integral_zero]
      exact div_nonneg (pow_nonneg (le_max_left _ _) _) (Nat.cast_nonneg _)

/-- The generator and arithmetic--geometric mean steps of the contact bound. The witnesses
are needed only pointwise on the contact event and may be chosen without a measurability proof. -/
theorem contact_integral_from_witnesses {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Realization d} {p : ConstructionParams d} {kit : Kit d}
    {run : Run d} {j : ℕ} (z : Fin d → ℤ) (A : Finset (Fin d → ℤ)) (q : ℝ) (hq : 0 ≤ q)
    (hX : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (X ω))
    (hB : NullMeasurableSet (X ⁻¹' contactEvent p kit run j z) P)
    (hN : AEMeasurable (fun ω => contactCores p kit run j z (X ω)) P)
    (hD : 0 ≤ (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α)
    (hLarge : (2 : ℝ) ≤ p.S.r (j - 9) ^ (((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α) / 4))
    (hWeight : ∀ i : Fin 5, (2 * p.K.cShell) ^ (5 * q) ≤
      p.S.r (j - 9 + (i : ℕ)) ^ (((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α) / 8))
    (b : Fin 5 → ℝ)
    (hF : ∀ (i : Fin 5) (w : Fin d → ℤ), let h := j - 9 + (i : ℕ)
      NullMeasurableSet {ω | failure p run h (good p kit run h) w (X ω)} P ∧
        P {ω | failure p run h (good p kit run h) w (X ω)} ≤ ENNReal.ofReal (b i))
    (hM : ∀ (i : Fin 5) (k : ℕ), 1 ≤ k → let h := j - 9 + (i : ℕ)
      ∫⁻ ω, (sepFailureCount p kit run h k A (X ω) : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (((A.card : ℝ) * b i) ^ k / k.factorial))
    (hI : ∀ i : Fin 5, (A.card : ℝ) * b i ≤ p.S.r (j - 9 + (i : ℕ)) ^
      (-(7 * ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α)) / 8))
    (hWitness : ∀ ω : Ω, InRealizationSpace p.Lam (X ω) →
      X ω ∈ contactEvent p kit run j z →
      ∃ W : Fin 5 → Finset (Fin d → ℤ), contactCores p kit run j z (X ω) ≤ ∑ i, (W i).card ∧
        1 ≤ (W 0).card ∧ ∀ i : Fin 5, let h := j - 9 + (i : ℕ)
          W i ⊆ A ∧
          (∀ w ∈ W i, ∀ v ∈ W i, w ≠ v → 64 * p.S.r h ≤ dist (latticePoint w) (latticePoint v)) ∧
          ∀ w ∈ W i, failure p run h (good p kit run h) w (X ω)) :
    ∫⁻ ω, (X ⁻¹' contactEvent p kit run j z).indicator
      (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
        (q * (contactCores p kit run j z (X ω) : ℝ)))) ω ∂P ≤
      ENNReal.ofReal (2 * p.S.r (j - 9) ^
        (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) := by
  classical
  let H := 2 * p.K.cShell
  let D := (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α
  let v := H ^ (5 * q)
  let date (i : Fin 5) := j - 9 + (i : ℕ)
  let r (i : Fin 5) := p.S.r (date i)
  let N (ω : Ω) := contactCores p kit run j z (X ω)
  let B := (X ⁻¹' contactEvent p kit run j z) ∩ {ω | InRealizationSpace p.Lam (X ω)}
  let F (i : Fin 5) (k : ℕ) (ω : Ω) : ℝ := sepFailureCount p kit run (date i) k A (X ω)
  let S (i : Fin 5) := SeparatedProb.separatedGenerating A.card v (F i)
  have hH : 1 ≤ H := by dsimp [H]; linarith only [p.K.two_le_cShell]
  have hv : 0 ≤ v := Real.rpow_nonneg (zero_le_one.trans hH) _
  have hSr (i : Fin 5) := expected_contact_series A (b i) v hv (hF i) (hM i)
  have hr (i : Fin 5) : 0 < r i := hierarchy_radius_pos p.S _
  have hrmin (i : Fin 5) : r 0 ≤ r i := hierarchy_radius_mono p.S (by dsimp [date]; omega)
  have hsmall (i : Fin 5) : r i ^ (-(3 * D) / 4) ≤ 1 / 2 := by
    have hl := hLarge.trans (Real.rpow_le_rpow (hr 0).le (hrmin i) (by positivity : 0 ≤ D / 4))
    have hr1 : 1 ≤ r i := hierarchy_radius_one_le p.S _
    have hlarge := hl.trans (Real.rpow_le_rpow_of_exponent_le hr1
      (by linarith only [hD] : D / 4 ≤ (3 * D) / 4))
    rw [neg_div, Real.rpow_neg (hr i).le, one_div]
    exact inv_anti₀ (by norm_num) hlarge
  have hE (i : Fin 5) : (∫ ω, S i ω ∂P) ≤ 2 * r i ^ (-(3 * D) / 4) :=
    SeparatedProb.generating_contact_tail D (r i) v (max 0 ((A.card : ℝ) * b i)) _
      (hr i) hv (le_max_left _ _) (hWeight i)
      (max_le (Real.rpow_nonneg (hr i).le _) (hI i)) (hsmall i) (hSr i).2
  have hW (ω : Ω) (hω : ω ∈ B) := hWitness ω hω.2 hω.1
  let W (ω : Ω) : Fin 5 → Finset (Fin d → ℤ) :=
    fun i => if h : ω ∈ B then (hW ω h).choose i else ∅
  have hW_spec (ω : Ω) (hω : ω ∈ B) :
      N ω ≤ ∑ i, (W ω i).card ∧ 1 ≤ (W ω 0).card ∧ ∀ i : Fin 5,
      W ω i ⊆ A ∧
      (∀ w ∈ W ω i, ∀ v ∈ W ω i, w ≠ v → 64 * r i ≤ dist (latticePoint w) (latticePoint v)) ∧
      ∀ w ∈ W ω i, failure p run (date i) (good p kit run (date i)) w (X ω) := by
    simpa only [W, dite_eq_left hω] using (hW ω hω).choose_spec
  let R (i : Fin 5) (ω : Ω) := (W ω i).card
  have hS (i : Fin 5) (ω : Ω) : 0 ≤ S i ω :=
    Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hv _) (Nat.cast_nonneg _)
  have hpw (i : Fin 5) (ω : Ω) (hω : ω ∈ B) (hRi : 1 ≤ R i ω) :
      H ^ (5 * q * (R i ω : ℝ)) ≤ S i ω := by
    rw [Real.rpow_mul_natCast (zero_le_one.trans hH)]
    have hi := (hW_spec ω hω).2.2 i
    exact SeparatedProb.separated_generating_ge_pow A.card (R i ω) v (F i) ω hv hRi
      (Finset.card_le_card hi.1) (fun k => by
        dsimp only [R, F]
        exact_mod_cast choose_le_count hi.1 hi.2.1 hi.2.2 k)
  have hb : (9 / 5 : ℝ) ≤ r 0 ^ (D / 4) := (by norm_num : (9 / 5 : ℝ) ≤ 2).trans hLarge
  obtain ⟨hPt, hInt, hLast⟩ := SeparatedProb.contact_amgm (P := P) B N R S H q D r hH hq hD hr
    hrmin hb (fun ω hω => (hW_spec ω hω).1) (fun ω hω => (hW_spec ω hω).2.1) hS hpw
    (fun i => (hSr i).1) hE
  let Z := B.indicator (fun ω => H ^ (q * (N ω : ℝ)))
  have hnn : ∀ ω, 0 ≤ Z ω := fun ω =>
    indicator_nonneg (fun _ _ => Real.rpow_nonneg (zero_le_one.trans hH) _) ω
  have hBn : NullMeasurableSet B P := hB.congr (hX.mono fun ω hω => by
    change (X ω ∈ contactEvent p kit run j z) =
      (X ω ∈ contactEvent p kit run j z ∧ InRealizationSpace p.Lam (X ω))
    exact propext ⟨fun h => ⟨h, hω⟩, And.left⟩)
  have hm : AEMeasurable Z P :=
    ((measurable_of_countable (fun k : ℕ => H ^ (q * (k : ℝ)))).comp_aemeasurable hN).indicator₀ hBn
  have hi : Integrable Z P := ((hSr 0).1.add
      ((integrable_finsetSum _ fun i _ => (hSr (i : Fin 4).succ).1).const_mul (1 / 5 : ℝ))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hnn ω)]; exact hPt ω)
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hX] with ω hω
      by_cases hw : X ω ∈ contactEvent p kit run j z
      · rw [indicator_of_mem (show ω ∈ X ⁻¹' contactEvent p kit run j z from hw),
          show Z ω = H ^ (q * (N ω : ℝ)) from indicator_of_mem (show ω ∈ B from ⟨hw, hω⟩) _]
      · rw [indicator_of_notMem (show ω ∉ X ⁻¹' contactEvent p kit run j z from hw),
          show Z ω = 0 from indicator_of_notMem (fun hh : ω ∈ B => hw hh.1) _, ENNReal.ofReal_zero]
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)]
      have h := hInt.trans hLast
      rw [neg_div] at h
      exact ENNReal.ofReal_le_ofReal (by simpa only [r, date, Fin.val_zero, Nat.add_zero] using h)

end IsotropicDrift.Construction
