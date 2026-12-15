/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.UpdatePartition.DisjointCurrents

/-!
# Summing annular lifts over the generations (Section 11)

Within one generation the annuli `A_i⁺` are disjoint, so the `p`-th powers of the lifts add up
(`vecLpNorm_sum_disjoint_le`); the triangle inequality over the `n + 1` generations then gives
`‖Σ_i w_i‖_{L^p} ≤ (n+1) C ‖F‖_{L^p(U)}`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem newres_vecLpNorm_sum_le {ι : Type*} (s : Finset ι) {p : ℝ≥0∞} (hp : 1 ≤ p)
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

/-- **One generation** (Section 11): the lifts of the annuli of one generation have `L^p` norm
at most `C ‖F‖_{L^p(U)}`, by the disjointness of the annuli `A_i⁺`. -/
theorem newres_gen_group_le {p : ℝ} (hp : 0 < p) (n : ℕ) {t : Finset (Label d)}
    {w : Label d → Vec d → Vec d} {U : Set (Vec d)} {F : Vec d → Vec d} {C : ℝ≥0∞}
    (hrgen : ∀ i ∈ t, 0 < i.radius ∧ i.generation ≤ n)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → i.generation = j.generation →
      Disjoint (clearAplus i.center i.radius) (clearAplus j.center j.radius))
    (hAU : ∀ i ∈ t, clearA i.center i.radius ⊆ U)
    (hF : AEStronglyMeasurable F (volume.restrict U))
    (hw : ∀ i ∈ t, AEStronglyMeasurable (w i) volume)
    (hsupp : ∀ i ∈ t, ∀ᵐ x ∂volume, x ∉ clearAplus i.center i.radius → w i x = 0)
    (hbound : ∀ i ∈ t, vecLpNorm (ENNReal.ofReal p) (clearAplus i.center i.radius) (w i) ≤
      C * vecLpNorm (ENNReal.ofReal p) (clearA i.center i.radius) F) (k : ℕ) :
    vecLpNorm (ENNReal.ofReal p) univ
        (fun x => ∑ i ∈ t.filter (fun i => i.generation = k), w i x) ≤
      C * vecLpNorm (ENNReal.ofReal p) U F := by
  classical
  let s := t.filter (fun i => i.generation = k)
  have hAAp (i : Label d) (hi : i ∈ t) : clearA i.center i.radius ⊆ clearAplus i.center i.radius := by
    rintro x ⟨ha, hb⟩
    exact ⟨by linarith only [ha, (hrgen i hi).1], by linarith only [hb, (hrgen i hi).1]⟩
  have hmeas (x : Vec d) (a b : ℝ) : MeasurableSet (eAnnulus x a b) :=
    ((isOpen_lt continuous_const (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const))).inter
      (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const)).measurableSet
  have hsmem {i : Label d} (hi : i ∈ s) : i ∈ t ∧ i.generation = k := by
    change i ∈ t.filter _ at hi
    exact ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  have hPair : (↑s : Set (Label d)).PairwiseDisjoint (fun i => clearAplus i.center i.radius) := by
    intro i hi j hj hne
    have hi' := hsmem hi
    have hj' := hsmem hj
    exact hdisj i hi'.1 j hj'.1 hne (hi'.2.trans hj'.2.symm)
  have hPair' : (↑s : Set (Label d)).PairwiseDisjoint (fun i => clearA i.center i.radius) := by
    intro i hi j hj hne
    exact (hPair hi hj hne).mono (hAAp i (hsmem hi).1) (hAAp j (hsmem hj).1)
  exact vecLpNorm_sum_disjoint_le hp (fun i _ => hmeas i.center _ _) (fun i _ => hmeas i.center _ _)
    hPair' hPair (fun i hi => hAU i (hsmem hi).1) hF
    (fun i hi => hw i (hsmem hi).1) (fun i hi => hsupp i (hsmem hi).1)
    (fun i hi => hbound i (hsmem hi).1)

/-- **Summation over the generations** (Section 11). The `n + 1` generations of the finite family
`t` of annuli are summed by the triangle inequality, each generation by the disjointness of its
annuli. -/
theorem newres_gen_sum_le {p : ℝ} (hp : 1 ≤ p) (n : ℕ) {t : Finset (Label d)}
    {w : Label d → Vec d → Vec d} {U : Set (Vec d)} {F : Vec d → Vec d} {C : ℝ≥0∞}
    (hrgen : ∀ i ∈ t, 0 < i.radius ∧ i.generation ≤ n)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → i.generation = j.generation →
      Disjoint (clearAplus i.center i.radius) (clearAplus j.center j.radius))
    (hAU : ∀ i ∈ t, clearA i.center i.radius ⊆ U)
    (hF : AEStronglyMeasurable F (volume.restrict U))
    (hw : ∀ i ∈ t, AEStronglyMeasurable (w i) volume)
    (hsupp : ∀ i ∈ t, ∀ᵐ x ∂volume, x ∉ clearAplus i.center i.radius → w i x = 0)
    (hbound : ∀ i ∈ t, vecLpNorm (ENNReal.ofReal p) (clearAplus i.center i.radius) (w i) ≤
      C * vecLpNorm (ENNReal.ofReal p) (clearA i.center i.radius) F) :
    vecLpNorm (ENNReal.ofReal p) univ (fun x => ∑ i ∈ t, w i x) ≤
      ((n : ℝ≥0∞) + 1) * C * vecLpNorm (ENNReal.ofReal p) U F := by
  classical
  let s (k : ℕ) := t.filter (fun i => i.generation = k)
  let G (k : ℕ) (x : Vec d) := ∑ i ∈ s k, w i x
  let e : ℝ≥0∞ := ENNReal.ofReal p
  have he : 1 ≤ e := by
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hAAp (i : Label d) (hi : i ∈ t) : clearA i.center i.radius ⊆ clearAplus i.center i.radius := by
    rintro x ⟨ha, hb⟩
    exact ⟨by linarith only [ha, (hrgen i hi).1], by linarith only [hb, (hrgen i hi).1]⟩
  have hmeas (x : Vec d) (a b : ℝ) : MeasurableSet (eAnnulus x a b) :=
    ((isOpen_lt continuous_const (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const))).inter
      (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const)).measurableSet
  have hsmem (k : ℕ) {i : Label d} (hi : i ∈ s k) : i ∈ t ∧ i.generation = k := by
    change i ∈ t.filter _ at hi
    exact ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  have hG (k : ℕ) : vecLpNorm e univ (G k) ≤ C * vecLpNorm e U F := by
    have hPair : (↑(s k) : Set (Label d)).PairwiseDisjoint (fun i => clearAplus i.center i.radius) := by
      intro i hi j hj hne
      have hi' := hsmem k hi
      have hj' := hsmem k hj
      exact hdisj i hi'.1 j hj'.1 hne (hi'.2.trans hj'.2.symm)
    have hPair' : (↑(s k) : Set (Label d)).PairwiseDisjoint (fun i => clearA i.center i.radius) := by
      intro i hi j hj hne
      exact (hPair hi hj hne).mono (hAAp i (hsmem k hi).1) (hAAp j (hsmem k hj).1)
    exact vecLpNorm_sum_disjoint_le hp0 (fun i _ => hmeas i.center _ _) (fun i _ => hmeas i.center _ _)
      hPair' hPair (fun i hi => hAU i (hsmem k hi).1) hF
      (fun i hi => hw i (hsmem k hi).1) (fun i hi => hsupp i (hsmem k hi).1)
      (fun i hi => hbound i (hsmem k hi).1)
  have hGm (k : ℕ) : AEStronglyMeasurable (G k) (volume.restrict univ) := by
    simp only [G, ← Finset.sum_apply, Measure.restrict_univ]
    exact Finset.aestronglyMeasurable_sum _ (fun i hi => hw i (hsmem k hi).1)
  have hflat : (fun x => ∑ i ∈ t, w i x) = fun x => ∑ k ∈ Finset.range (n + 1), G k x := by
    funext x
    exact (Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hrgen i hi).2))
      (fun i => w i x)).symm
  rw [hflat]
  refine (newres_vecLpNorm_sum_le _ he _ G (fun k _ => hGm k)).trans ?_
  refine (Finset.sum_le_sum (fun k _ => hG k)).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_assoc]

end IsotropicDrift.Construction

end
