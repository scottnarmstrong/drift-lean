/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.DisjointCurrents
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Local estimate for the flattened trial current

The generation sum in Section 11 bounds the current
of one trial on its partition ball.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem vecLpNorm_sum_le {ι : Type*} (s : Finset ι) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (U : Set (Vec d)) (F : ι → Vec d → Vec d)
    (hm : ∀ i ∈ s, AEStronglyMeasurable (F i) (volume.restrict U)) :
    vecLpNorm p U (fun x => ∑ i ∈ s, F i x) ≤ ∑ i ∈ s, vecLpNorm p U (F i) := by
  have hs : AEStronglyMeasurable (fun x => ∑ i ∈ s, F i x) (volume.restrict U) := by
    rw [show (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, F i from
      funext fun x => (Finset.sum_apply x s F).symm]
    exact Finset.aestronglyMeasurable_sum s hm
  have hpoint (x : Vec d) : vecEuclideanNorm (∑ i ∈ s, F i x) ≤
      ∑ i ∈ s, vecEuclideanNorm (F i x) := by
    classical
    clear hs hm
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, vecEuclideanNorm_eq_zero_iff.mpr rfl, le_refl]
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (vecEuclideanNorm_add_le _ _).trans (add_le_add_right ih _)
  unfold vecLpNorm
  refine (eLpNorm_mono_real (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hs)
    (fun x => ?_)).trans (eLpNorm_sum_le hp)
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Finset.sum_apply]
  exact hpoint x

private theorem vecLpNorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) (U : Set (Vec d))
    {F G : Vec d → Vec d} (hF : AEStronglyMeasurable F (volume.restrict U))
    (hG : AEStronglyMeasurable G (volume.restrict U)) :
    vecLpNorm p U (fun x => F x - G x) ≤ vecLpNorm p U F + vecLpNorm p U G := by
  unfold vecLpNorm
  refine (eLpNorm_mono_real (continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hF.sub hG))
    (fun x => ?_)).trans (eLpNorm_add_le hp)
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), sub_eq_add_neg]
  exact (vecEuclideanNorm_add_le _ _).trans_eq (by rw [Pi.neg_apply, vecEuclideanNorm_neg, Pi.add_apply])

/-- The triangle inequality across generations in the proof of
Section 11, after the individual annular estimates. -/
theorem jQ_vecLpNorm_le_of_annular_bounds (hd : 3 ≤ d) (p : ConstructionParams d)
    (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
    (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ) (C : ℝ≥0∞) :
    let S := substepScale p n (ν + 1)
    let B := eBall (latticePoint z) (2 * S)
    let U := eBall (latticePoint z) (4 * S)
    let I := annIndex p st S z
    let A := fun i : Label d => clearA i.center i.radius
    let Ap := fun i : Label d => clearAplus i.center i.radius
    let q := trialQ p dat n σ Pm st ω ν z
    let F := vecIndicator (Vext p st.labels) q
    let w := fun i => liftZI p kit dat n σ Pm st ω ν z i
    I.Finite →
    (∀ i ∈ I, 0 < i.radius ∧ i.generation ≤ n) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → i.generation = j.generation → Disjoint (Ap i) (Ap j)) →
    (∀ i ∈ I, AEStronglyMeasurable (w i) volume) →
    (∀ i ∈ I, ∀ᵐ x ∂volume, x ∉ Ap i → w i x = 0) →
    (∀ i ∈ I, vecLpNorm (2 * d : ℕ) (Ap i) (w i) ≤ C * vecLpNorm (2 * d : ℕ) (A i) F) →
    AEStronglyMeasurable F (volume.restrict U) →
    Measurable (piAnn p st) →
    (∀ x ∈ B, x ∉ Vext p st.labels → piAnn p st x = 0) →
    (∀ x ∈ B, |piAnn p st x| ≤ 1) →
    vecLpNorm (2 * d : ℕ) B (jQ p kit dat n σ Pm st ω ν z) ≤
      (1 + (n + 1 : ℝ≥0∞) * C) * vecLpNorm (2 * d : ℕ) U F := by
  classical
  dsimp only
  intro hIF hrgen hdisj hw hsupp hbound hF hPi hPi0 hPi1
  let S := substepScale p n (ν + 1)
  let B := eBall (latticePoint z) (2 * S)
  let U := eBall (latticePoint z) (4 * S)
  let I := annIndex p st S z
  let A (i : Label d) := clearA i.center i.radius
  let Ap (i : Label d) := clearAplus i.center i.radius
  let q := trialQ p dat n σ Pm st ω ν z
  let F := vecIndicator (Vext p st.labels) q
  let w (i : Label d) := liftZI p kit dat n σ Pm st ω ν z i
  let t := hIF.toFinset
  let s (k : ℕ) := t.filter (fun i => i.generation = k)
  let G (k : ℕ) (x : Vec d) := ∑ i ∈ s k, w i x
  let e : ℝ≥0∞ := (2 * d : ℕ)
  have he : 1 ≤ e := by
    change (1 : ℝ≥0∞) ≤ ↑(2 * d)
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have he' : ENNReal.ofReal (2 * (d : ℝ)) = e := by
    rw [show 2 * (d : ℝ) = ((2 * d : ℕ) : ℝ) by simp only [Nat.cast_mul, Nat.cast_ofNat],
      ENNReal.ofReal_natCast]
  have hep : 0 < (2 * (d : ℝ)) := by
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hS : 0 < S := by
    unfold S substepScale ScaleParameters.r
    positivity
  have hBU : B ⊆ U := fun _ hx => (show vecEuclideanNorm _ < 2 * S from hx).trans
    (by linarith only [hS])
  have hAU (i : Label d) (hi : i ∈ I) : A i ⊆ U := by
    intro x hx
    have hx' : vecEuclideanNorm (x - i.center) < 1.60 * i.radius := hx.2
    exact hi.2 (subset_closure (hx'.trans (by linarith only [(hrgen i hi).1])))
  have hAAp (i : Label d) (hi : i ∈ I) : A i ⊆ Ap i := by
    rintro x ⟨ha, hb⟩
    exact ⟨by linarith only [ha, (hrgen i hi).1], by linarith only [hb, (hrgen i hi).1]⟩
  have hmeas (x : Vec d) (a b : ℝ) : MeasurableSet (eAnnulus x a b) :=
    ((isOpen_lt continuous_const (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const))).inter
      (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const)).measurableSet
  have hsmem (k : ℕ) {i : Label d} (hi : i ∈ s k) : i ∈ I ∧ i.generation = k := by
    change i ∈ t.filter _ at hi
    exact ⟨hIF.mem_toFinset.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  have hG (k : ℕ) : vecLpNorm e B (G k) ≤ C * vecLpNorm e U F := by
    have hPair : (↑(s k) : Set (Label d)).PairwiseDisjoint Ap := by
      intro i hi j hj hne
      have hi' := hsmem k hi
      have hj' := hsmem k hj
      exact hdisj i hi'.1 j hj'.1 hne (hi'.2.trans hj'.2.symm)
    have hPair' : (↑(s k) : Set (Label d)).PairwiseDisjoint A := by
      intro i hi j hj hne
      exact (hPair hi hj hne).mono (hAAp i (hsmem k hi).1) (hAAp j (hsmem k hj).1)
    have h := vecLpNorm_sum_disjoint_le hep
      (fun i _ => hmeas i.center _ _) (fun i _ => hmeas i.center _ _)
      hPair' hPair (fun i hi => hAU i (hsmem k hi).1) hF
      (fun i hi => hw i (hsmem k hi).1) (fun i hi => hsupp i (hsmem k hi).1)
      (fun i hi => by rw [he']; exact hbound i (hsmem k hi).1)
    rw [he'] at h
    refine le_trans ?_ h
    unfold vecLpNorm
    rw [Measure.restrict_univ]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hGm (k : ℕ) : AEStronglyMeasurable (G k) (volume.restrict B) := by
    simp only [G, ← Finset.sum_apply]
    exact (Finset.aestronglyMeasurable_sum _ (fun i hi => hw i (hsmem k hi).1)).restrict
  have hflat : (fun x => ∑ᶠ i ∈ I, w i x) = fun x => ∑ k ∈ Finset.range (n + 1), G k x := by
    funext x
    rw [finsum_mem_eq_finite_toFinset_sum _ hIF]
    change (∑ i ∈ t, w i x) = _
    exact (Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hrgen i (hIF.mem_toFinset.mp hi)).2))
      (fun i => w i x)).symm
  have hBmeas : MeasurableSet B := (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    (continuous_const : Continuous fun _ : Vec d => (2 * S))).measurableSet
  let T (x : Vec d) := piAnn p st x • F x
  have hT : AEStronglyMeasurable T (volume.restrict B) :=
    hPi.aestronglyMeasurable.smul (hF.mono_measure (Measure.restrict_mono hBU le_rfl))
  have hTnorm : vecLpNorm e B T ≤ vecLpNorm e U F := by
    unfold vecLpNorm
    refine (eLpNorm_mono_ae_real (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hT) ?_).trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono hBU le_rfl))
    filter_upwards [ae_restrict_mem hBmeas] with x hx
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), show T x = piAnn p st x • F x from rfl,
      vecEuclideanNorm_smul]
    exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (hPi1 x hx)
  have hEq :
      jQ p kit dat n σ Pm st ω ν z =ᵐ[volume.restrict B]
        fun x => T x - ∑ k ∈ Finset.range (n + 1), G k x := by
    filter_upwards [ae_restrict_mem hBmeas] with x hx
    change piAnn p st x • q x - (∑ᶠ i ∈ I, w i x) = _
    rw [congrFun hflat x]
    congr 1
    by_cases hv : x ∈ Vext p st.labels
    · simp only [T, F, vecIndicator, hv, ite_true]
    · simp only [T, hPi0 x hx hv, zero_smul]
  have hEqNorm := eLpNorm_congr_ae (hEq.mono fun _ hx => congrArg vecEuclideanNorm hx)
    (p := e)
  change vecLpNorm e B (jQ p kit dat n σ Pm st ω ν z) =
    vecLpNorm e B (fun x => T x - ∑ k ∈ Finset.range (n + 1), G k x) at hEqNorm
  have hsum : AEStronglyMeasurable (fun x => ∑ k ∈ Finset.range (n + 1), G k x)
      (volume.restrict B) := by
    simp only [← Finset.sum_apply]
    exact Finset.aestronglyMeasurable_sum _ (fun k _ => hGm k)
  rw [hEqNorm]
  calc
    _ ≤ vecLpNorm e B T + vecLpNorm e B (fun x => ∑ k ∈ Finset.range (n + 1), G k x) :=
      vecLpNorm_sub_le he B hT hsum
    _ ≤ vecLpNorm e U F + ∑ k ∈ Finset.range (n + 1), C * vecLpNorm e U F := by
      apply add_le_add hTnorm
      exact (vecLpNorm_sum_le _ he _ G (fun k _ => hGm k)).trans (Finset.sum_le_sum (fun k _ => hG k))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [← mul_assoc]
      simp only [add_mul, one_mul]
      rfl

end IsotropicDrift.Construction

end
