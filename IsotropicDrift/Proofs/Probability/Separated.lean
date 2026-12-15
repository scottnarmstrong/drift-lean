/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Probability.Density
import IsotropicDrift.Proofs.Probability.Realizations
import IsotropicDrift.Foundations.SeparatedProb.Intensity

/-! # Separated failures at one date (Section 14) -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem count_eq_indicator_sum {Ω : Type*} (X : Ω → Realization d)
    (p : ConstructionParams d) (kit : Kit d) (run : Run d) (h k : ℕ)
    (A : Finset (Fin d → ℤ)) (F : (Fin d → ℤ) → Set Ω) (ω : Ω)
    (hF : ∀ w, failure p run h (good p kit run h) w (X ω) ↔ ω ∈ F w) :
    (sepFailureCount p kit run h k A (X ω) : ℝ) =
      SeparatedProb.separatedSubsetCount A (p.S.r h) F k ω := by
  classical
  rw [sepFailureCount, SeparatedProb.separatedSubsetCount, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro W _
  let Sep := (W : Set (Fin d → ℤ)).Pairwise
    (fun w v => 64 * p.S.r h ≤ dist (latticePoint w) (latticePoint v))
  by_cases hs : Sep
  · rw [ite_eq_left hs]
    have hs' : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → 64 * p.S.r h ≤ dist (latticePoint w) (latticePoint w') := hs
    by_cases hmem : ∀ w ∈ W, ω ∈ F w
    · have hgood : ∀ w ∈ W, failure p run h (good p kit run h) w (X ω) :=
        fun w hw => (hF w).mpr (hmem w hw)
      rw [ite_eq_left (And.intro hs' hgood)]
      exact (Finset.prod_eq_one fun w hw => indicator_of_mem (hmem w hw) _).symm
    · have hbad : ¬ ∀ w ∈ W, failure p run h (good p kit run h) w (X ω) :=
        fun H => hmem (fun w hw => (hF w).mp (H w hw))
      rw [ite_eq_right (fun H => hbad H.2)]
      push Not at hmem
      obtain ⟨w, hw, hω⟩ := hmem
      exact (Finset.prod_eq_zero hw (indicator_of_notMem hω _)).symm
  · rw [ite_eq_right hs]
    rw [ite_eq_right (fun H => hs H.1)]

private theorem mean_count_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {p : ConstructionParams d}
    {kit : Kit d} {run : Run d} {h : ℕ} {q : ℝ} (hnonneg : 0 ≤ q)
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P 1 p.η p.α a bs)
    (hX : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    (hF : ∀ w : Fin d → ℤ,
        MeasurableSet[realSigmaOn p.Lam (p.S.m h) (cube (latticePoint w) (60 * p.S.r h))]
            {ω : RealSpace d p.Lam | failure p run h (good p kit run h) w ω.1} ∧
          P {ω | failure p run h (good p kit run h) w (realize a bs ω)} ≤ ENNReal.ofReal q)
    (A : Finset (Fin d → ℤ)) (k : ℕ) :
    ∫⁻ ω, (sepFailureCount p kit run h k A (realize a bs ω) : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (((A.card : ℝ) * q) ^ k / k.factorial) := by
  classical
  have hex (w : Fin d → ℤ) := exists_fieldSigma_event (p.S.m h)
    (cube (latticePoint w) (60 * p.S.r h)) hX
    (E := {ω | failure p run h (good p kit run h) w ω}) (hF w).1
  choose F hmeas heq using hex
  have hq (w : Fin d → ℤ) : P.real (F w) ≤ q := by
    have h := (hF w).2
    change P (realize a bs ⁻¹' {ω | failure p run _ (good p kit run _) w ω}) ≤ _ at h
    rw [measure_congr (heq w)] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hnonneg)
  have hr : (3 : ℝ) ^ p.S.m h < 4 * p.S.r h := by
    unfold ScaleParameters.r
    exact lt_mul_of_one_lt_left (by positivity) (by norm_num)
  obtain ⟨hm, hmean⟩ := SeparatedProb.expected_separated_subsets henv hscale A (p.S.m h)
    (p.S.r h) q k hr F (fun w _ => hmeas w) (fun w _ => hq w)
  have hEq : (fun ω => (sepFailureCount p kit run h k A (realize a bs ω) : ℝ)) =ᵐ[P]
      SeparatedProb.separatedSubsetCount A (p.S.r h) F k := by
    filter_upwards [ae_all_iff.mpr heq] with ω hω
    exact count_eq_indicator_sum _ p kit run h k A F ω (fun w => Eq.to_iff (hω w))
  have hBound (ω : Ω) : sepFailureCount p kit run h k A (realize a bs ω) ≤ (A.powersetCard k).card :=
    Finset.card_filter_le _ _
  have hi : Integrable (SeparatedProb.separatedSubsetCount A (p.S.r h) F k) P := by
    refine (integrable_const ((A.powersetCard k).card : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hEq] with ω hω
    rw [← hω, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hBound ω
  have hnn : 0 ≤ᵐ[P] SeparatedProb.separatedSubsetCount A (p.S.r h) F k :=
    hEq.mono fun ω hω => hω ▸ Nat.cast_nonneg _
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (SeparatedProb.separatedSubsetCount A (p.S.r h) F k ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hEq] with ω hω
      rw [← hω, ENNReal.ofReal_natCast]
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
      exact ENNReal.ofReal_le_ofReal hmean

private theorem separated_first_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {p : ConstructionParams d} {kit : Kit d} {run : Run d} {h : ℕ}
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P 1 p.η p.α a bs)
    (hX : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    (hRun : IsRunUpTo p kit P (realize a bs) run h) :
      (IsLocalState p.Lam (p.S.m h) (12 * p.S.r h) (run.state h) ∧
        IsShiftCovariantState (run.state h) ∧ IsPermCovariantState (run.state h)) →
      (IsLocalEvents p.Lam (p.S.m h) (30 * p.S.r h) (good p kit run h) ∧
        IsCovariantEvents (good p kit run h)) →
      (∀ z, P {ω | ¬ good p kit run h z (realize a bs ω)} ≤
        ENNReal.ofReal (Real.exp (-((p.S.m h : ℝ) ^ 2)))) →
      (∀ z, densityMomentAt P (fun ω => (run.state h (realize a bs ω)).fields.rho) (p.K.upsilon p.α) z ≤
        ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α)) →
      -- (i)
      (∀ w : Fin d → ℤ,
        MeasurableSet[realSigmaOn p.Lam (p.S.m h) (cube (latticePoint w) (60 * p.S.r h))]
            {ω : RealSpace d p.Lam | failure p run h (good p kit run h) w ω.1} ∧
          P {ω | failure p run h (good p kit run h) w (realize a bs ω)} ≤
            ENNReal.ofReal (failureBound (4 * (3 : ℝ) ^ d) p h)) ∧
      -- (ii)
      (∀ (A : Finset (Fin d → ℤ)) (k : ℕ), 1 ≤ k →
        ∫⁻ ω, (sepFailureCount p kit run h k A (realize a bs ω) : ℝ≥0∞) ∂P ≤
          ENNReal.ofReal (((A.card : ℝ) * failureBound (4 * (3 : ℝ) ^ d) p h) ^ k / k.factorial)) := by
  intro hState hEvents hGood hMoment
  have hcont (ω : Realization d) := (hRun.state_representative h le_rfl ω).1
  have hF (w : Fin d → ℤ) :=
    And.intro (measurableSet_failure_of_local hState.1 hcont hEvents.1 w)
      (measure_failure_le henv hX hState.1 hcont hGood hMoment w)
  have hq : 0 ≤ failureBound (4 * (3 : ℝ) ^ d) p h := by
    unfold failureBound ScaleParameters.r
    positivity
  exact ⟨hF, fun A k _ => mean_count_le hq henv hscale hX hF A k⟩

/-- Lemma `l.separated` (Section 14). For the construction through stage `h` it uses (H1), (H5), (H6) at that stage;
`k ∈ ℕ = {1,2,…}`. The counting constant `C(d)` precedes the construction parameters
(Section 14). -/
theorem separated_failures (hd : 3 ≤ d) :
    ∃ C : ℝ, ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ h : ℕ, IsRunUpTo p kit P X run h →
      (IsLocalState p.Lam (p.S.m h) (12 * p.S.r h) (run.state h) ∧
        IsShiftCovariantState (run.state h) ∧ IsPermCovariantState (run.state h)) →
      (IsLocalEvents p.Lam (p.S.m h) (30 * p.S.r h) (good p kit run h) ∧
        IsCovariantEvents (good p kit run h)) →
      (∀ z, P {ω | ¬ good p kit run h z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-((p.S.m h : ℝ) ^ 2)))) →
      (∀ z, densityMomentAt P (fun ω => (run.state h (X ω)).fields.rho) (p.K.upsilon p.α) z ≤
        ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α)) →
      -- (i)
      (∀ w : Fin d → ℤ,
        MeasurableSet[realSigmaOn p.Lam (p.S.m h) (cube (latticePoint w) (60 * p.S.r h))]
            {ω : RealSpace d p.Lam | failure p run h (good p kit run h) w ω.1} ∧
          P {ω | failure p run h (good p kit run h) w (X ω)} ≤
            ENNReal.ofReal (failureBound C p h)) ∧
      -- (ii)
      (∀ (A : Finset (Fin d → ℤ)) (k : ℕ), 1 ≤ k →
        ∫⁻ ω, (sepFailureCount p kit run h k A (X ω) : ℝ≥0∞) ∂P ≤
          ENNReal.ofReal (((A.card : ℝ) * failureBound C p h) ^ k / k.factorial)) ∧
      -- (iii)
      ∀ u : ℕ, 1 ≤ u → u ≤ h + 9 → h < u →
        ∀ (A : Finset (Fin d → ℤ)) (z : Fin d → ℤ),
          (∀ w ∈ A, latticePoint w ∈ cube (latticePoint z) (61 * p.S.r u)) →
          (A.card : ℝ) * failureBound C p h ≤
            p.S.r h ^ (-(7 * (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8)) := by

  let C := 4 * (3 : ℝ) ^ d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, ?_⟩
  intro κ
  unfold EventuallyDim
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    fun K _ _ _ _ _ E _ _ _ α hα _ => ?_
  obtain ⟨M, hM⟩ := SeparatedProb.separated_intensity_in_cube_of_parameters (K := K) C hC hd hα
  unfold EventuallyScales
  filter_upwards [eventually_ge_atTop M] with m hm
  filter_upwards [self_mem_nhdsWithin] with η hη
  intro S hS Lam _ _ Ω _ P _ a bs henv _ hell hscale _ kit _
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  intro run h hRun hState hEvents hGood hMoment
  have hX := ae_realize_mem hd hα (show 0 < η from hη) henv hell hscale
  have hTwo := separated_first_two (p := p) (h := h) henv hscale hX hRun
    hState hEvents hGood hMoment
  refine ⟨hTwo.1, hTwo.2, ?_⟩
  intro u _ hu hh A z hA
  have h := hM S (hS ▸ hm) u _ hh (by omega) z A hA
  rw [show -(7 * ((K.upsilon α : ℝ) * K.delta1 α)) / 8 =
      -(7 * (K.upsilon α : ℝ) * K.delta1 α / 8) by ring] at h
  exact h

end IsotropicDrift.Construction

end
