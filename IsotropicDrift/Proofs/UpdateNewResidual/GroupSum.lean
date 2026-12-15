/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.UpdatePartition.DisjointCurrents
import IsotropicDrift.Proofs.UpdateNewResidual.GenSum
import IsotropicDrift.Proofs.UpdateNewResidual.Norms

/-!
# Summing disjointly supported pieces over `n + 1` generations (Section 11)

The `L^p` norm of a finite sum of pieces `w_i`, each supported in a set `Ap i` and controlled by
`C ‖F‖_{L^p(A i)}`, where within one generation the sets `A i` and the supports `Ap i` are
pairwise disjoint, is at most `(n+1) C ‖F‖_{L^p(U)}`, `A i ⊆ U`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem newres_vecLpNorm_rpow {p : ℝ} (hp : 0 < p) (U : Set (Vec d))
    (F : Vec d → Vec d)
    (hF : AEStronglyMeasurable (fun x => vecEuclideanNorm (F x)) (volume.restrict U)) :
    vecLpNorm (ENNReal.ofReal p) U F ^ p =
      ∫⁻ x in U, ENNReal.ofReal (vecEuclideanNorm (F x)) ^ p := by
  rw [vecLpNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hF, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]

/-- Disjointly supported pieces: the magnitude of the sum is the sum of the magnitudes. -/
theorem newres_norm_sum_ae {ι : Type*} {s : Finset ι} {Ap : ι → Set (Vec d)}
    {w : ι → Vec d → Vec d} (hDisjAp : (↑s : Set ι).PairwiseDisjoint Ap)
    (hSupp' : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i ∈ s, x ∉ Ap i → w i x = 0) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      ∑ i ∈ s, vecEuclideanNorm (w i x) = vecEuclideanNorm (∑ i ∈ s, w i x) := by
  classical
  filter_upwards [hSupp'] with x hx
  by_cases hex : ∃ j ∈ s, x ∈ Ap j
  · obtain ⟨j, hj, hxj⟩ := hex
    have hz : ∀ i ∈ s, i ≠ j → w i x = 0 := fun i hi hij =>
      hx i hi (fun hxi => Set.disjoint_left.mp (hDisjAp hi hj hij) hxi hxj)
    rw [Finset.sum_eq_single j (fun i hi hij => hz i hi hij) (fun hn => (hn hj).elim),
      Finset.sum_eq_single j (fun i hi hij => by rw [hz i hi hij,
        vecEuclideanNorm_eq_zero_iff.mpr rfl]) (fun hn => (hn hj).elim)]
  · push Not at hex
    rw [Finset.sum_eq_zero (fun i hi => hx i hi (hex i hi)),
      Finset.sum_eq_zero (fun i hi => by rw [hx i hi (hex i hi),
        vecEuclideanNorm_eq_zero_iff.mpr rfl]), vecEuclideanNorm_eq_zero_iff.mpr rfl]

/-- Disjoint summation for pieces whose *magnitudes* are measurable. -/
theorem newres_vecLpNorm_sum_disjoint_le {ι : Type*} {s : Finset ι} {p : ℝ} (hp : 0 < p)
    {A Ap : ι → Set (Vec d)} {U : Set (Vec d)} {F : Vec d → Vec d}
    {w : ι → Vec d → Vec d} {C : ℝ≥0∞}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hAp : ∀ i ∈ s, MeasurableSet (Ap i))
    (hDisjA : (↑s : Set ι).PairwiseDisjoint A)
    (hDisjAp : (↑s : Set ι).PairwiseDisjoint Ap)
    (hSub : ∀ i ∈ s, A i ⊆ U)
    (hF : AEStronglyMeasurable F (volume.restrict U))
    (hwn : ∀ i ∈ s, AEStronglyMeasurable (fun x => vecEuclideanNorm (w i x)) volume)
    (hSupp : ∀ i ∈ s, ∀ᵐ x ∂volume, x ∉ Ap i → w i x = 0)
    (hLp : ∀ i ∈ s, vecLpNorm (ENNReal.ofReal p) (Ap i) (w i) ≤
      C * vecLpNorm (ENNReal.ofReal p) (A i) F) :
    vecLpNorm (ENNReal.ofReal p) univ (fun x => ∑ i ∈ s, w i x) ≤
      C * vecLpNorm (ENNReal.ofReal p) U F := by
  classical
  let g (x : Vec d) := ENNReal.ofReal (vecEuclideanNorm (∑ i ∈ s, w i x)) ^ p
  let bigAp := ⋃ i ∈ s, Ap i
  have hSupp' : ∀ᵐ x ∂volume, ∀ i ∈ s, x ∉ Ap i → w i x = 0 := by
    change ∀ᵐ x ∂volume, ∀ i ∈ (↑s : Set ι), x ∉ Ap i → w i x = 0
    exact (ae_ball_iff (Finset.finite_toSet s).countable).mpr hSupp
  have hzero : ENNReal.ofReal (vecEuclideanNorm (0 : Vec d)) ^ p = 0 := by
    rw [vecEuclideanNorm_eq_zero_iff.mpr rfl, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp]
  have hlocal (i : ι) (hi : i ∈ s) :
      (∫⁻ x in Ap i, g x) = vecLpNorm (ENNReal.ofReal p) (Ap i) (w i) ^ p := by
    rw [newres_vecLpNorm_rpow hp _ _ (hwn i hi).restrict]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hAp i hi), hSupp'.filter_mono
      (ae_mono Measure.restrict_le_self)] with x hx hsupp
    dsimp only [g]
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      exact hsupp j hj (fun hxj => Set.disjoint_left.mp (hDisjAp hj hi hji) hxj hx)
    · exact fun hn => (hn hi).elim
  have hmeas : MeasurableSet bigAp := MeasurableSet.biUnion s.countable_toSet hAp
  have hglobal : (∫⁻ x, g x) = ∫⁻ x in bigAp, g x := by
    rw [← lintegral_indicator hmeas]
    refine lintegral_congr_ae (hSupp'.mono fun x hsupp => ?_)
    by_cases hx : x ∈ bigAp
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      dsimp only [g]
      rw [Finset.sum_eq_zero (fun i hi => hsupp i hi (fun hx' =>
        hx (mem_iUnion₂.mpr ⟨i, hi, hx'⟩))), hzero]
  have hsource : (∑ i ∈ s, vecLpNorm (ENNReal.ofReal p) (A i) F ^ p) ≤
      vecLpNorm (ENNReal.ofReal p) U F ^ p := by
    have hmag := continuous_vecEuclideanNorm.comp_aestronglyMeasurable hF
    rw [newres_vecLpNorm_rpow hp _ _ hmag]
    calc
      _ = ∑ i ∈ s, ∫⁻ x in A i, ENNReal.ofReal (vecEuclideanNorm (F x)) ^ p := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact newres_vecLpNorm_rpow hp _ _
          (hmag.mono_measure (Measure.restrict_mono (hSub i hi) le_rfl))
      _ = ∫⁻ x in ⋃ i ∈ s, A i, ENNReal.ofReal (vecEuclideanNorm (F x)) ^ p :=
        (lintegral_biUnion_finset hDisjA hA _).symm
      _ ≤ _ := lintegral_mono_set (iUnion₂_subset hSub)
  apply (ENNReal.rpow_le_rpow_iff hp).mp
  have hsum : AEStronglyMeasurable (fun x => vecEuclideanNorm (∑ i ∈ s, w i x)) volume :=
    (Finset.aestronglyMeasurable_fun_sum s hwn).congr
      (newres_norm_sum_ae hDisjAp hSupp')
  rw [newres_vecLpNorm_rpow hp _ _ (by simpa only [Measure.restrict_univ] using hsum),
    Measure.restrict_univ, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  change (∫⁻ x, g x) ≤ _
  calc
    _ = ∑ i ∈ s, vecLpNorm (ENNReal.ofReal p) (Ap i) (w i) ^ p := by
      rw [hglobal, lintegral_biUnion_finset hDisjAp hAp]
      exact Finset.sum_congr rfl hlocal
    _ ≤ ∑ i ∈ s, C ^ p * vecLpNorm (ENNReal.ofReal p) (A i) F ^ p := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      exact ENNReal.rpow_le_rpow (hLp i hi) hp.le
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_right hsource _

/-- The generation `k` part `Σ_{i : gen i = k} w_i`. -/
theorem newres_gen_fiber_norm_le {ι : Type*} {n : ℕ} (t : Finset ι) {gen : ι → ℕ}
    (hgen : ∀ i ∈ t, gen i ≤ n) (w : ι → Vec d → Vec d) (x : Vec d) :
    vecEuclideanNorm (∑ i ∈ t, w i x) ≤ ∑ k ∈ Finset.range (n + 1),
      vecEuclideanNorm (∑ i ∈ t.filter (fun i => gen i = k), w i x) := by
  classical
  have hflat : ∑ i ∈ t, w i x = ∑ k ∈ Finset.range (n + 1),
      ∑ i ∈ t.filter (fun i => gen i = k), w i x :=
    (Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hgen i hi))) (fun i => w i x)).symm
  rw [hflat]
  exact newres_norm_sum_le _ _

/-- **Summation over the generations** with abstract supports: the `L^p` norm of the sum over
generations of the magnitudes of the generation parts is at most `(n+1) C ‖F‖_{L^p(U)}`. -/
theorem newres_group_sum_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (n : ℕ) {t : Finset ι}
    {gen : ι → ℕ} {A Ap : ι → Set (Vec d)} {w : ι → Vec d → Vec d} {U : Set (Vec d)}
    {F : Vec d → Vec d} {C : ℝ≥0∞}
    (hA : ∀ i ∈ t, MeasurableSet (A i)) (hAp : ∀ i ∈ t, MeasurableSet (Ap i))
    (hDA : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → gen i = gen j → Disjoint (A i) (A j))
    (hDAp : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → gen i = gen j → Disjoint (Ap i) (Ap j))
    (hSub : ∀ i ∈ t, A i ⊆ U)
    (hF : AEStronglyMeasurable F (volume.restrict U))
    (hwn : ∀ i ∈ t, AEStronglyMeasurable (fun x => vecEuclideanNorm (w i x)) volume)
    (hSupp : ∀ i ∈ t, ∀ᵐ x ∂volume, x ∉ Ap i → w i x = 0)
    (hLp : ∀ i ∈ t, vecLpNorm (ENNReal.ofReal p) (Ap i) (w i) ≤
      C * vecLpNorm (ENNReal.ofReal p) (A i) F) :
    eLpNorm (fun x => ∑ k ∈ Finset.range (n + 1),
        vecEuclideanNorm (∑ i ∈ t.filter (fun i => gen i = k), w i x)) (ENNReal.ofReal p) volume ≤
      ((n : ℝ≥0∞) + 1) * C * vecLpNorm (ENNReal.ofReal p) U F := by
  classical
  let s (k : ℕ) := t.filter (fun i => gen i = k)
  let e : ℝ≥0∞ := ENNReal.ofReal p
  have he : 1 ≤ e := by
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsmem (k : ℕ) {i : ι} (hi : i ∈ s k) : i ∈ t ∧ gen i = k := by
    change i ∈ t.filter _ at hi
    exact ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  have hPair (k : ℕ) : (↑(s k) : Set ι).PairwiseDisjoint Ap := by
    intro i hi j hj hne
    have hi' := hsmem k hi
    have hj' := hsmem k hj
    exact hDAp i hi'.1 j hj'.1 hne (hi'.2.trans hj'.2.symm)
  have hPair' (k : ℕ) : (↑(s k) : Set ι).PairwiseDisjoint A := by
    intro i hi j hj hne
    have hi' := hsmem k hi
    have hj' := hsmem k hj
    exact hDA i hi'.1 j hj'.1 hne (hi'.2.trans hj'.2.symm)
  have hSupp'k (k : ℕ) : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i ∈ s k, x ∉ Ap i → w i x = 0 := by
    change ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i ∈ (↑(s k) : Set ι), x ∉ Ap i → w i x = 0
    exact (ae_ball_iff (Finset.finite_toSet (s k)).countable).mpr
      (fun i hi => hSupp i (hsmem k hi).1)
  have hG (k : ℕ) : vecLpNorm e univ (fun x => ∑ i ∈ s k, w i x) ≤ C * vecLpNorm e U F :=
    newres_vecLpNorm_sum_disjoint_le hp0 (fun i hi => hA i (hsmem k hi).1)
      (fun i hi => hAp i (hsmem k hi).1) (hPair' k) (hPair k)
      (fun i hi => hSub i (hsmem k hi).1) hF
      (fun i hi => hwn i (hsmem k hi).1) (fun i hi => hSupp i (hsmem k hi).1)
      (fun i hi => hLp i (hsmem k hi).1)
  have hum (k : ℕ) : AEStronglyMeasurable
      (fun x => vecEuclideanNorm (∑ i ∈ s k, w i x)) volume :=
    (Finset.aestronglyMeasurable_fun_sum (s k) (fun i hi => hwn i (hsmem k hi).1)).congr
      (newres_norm_sum_ae (hPair k) (hSupp'k k))
  have h1 := eLpNorm_sum_le (s := Finset.range (n + 1)) (μ := volume) (p := e)
    (f := fun k x => vecEuclideanNorm (∑ i ∈ s k, w i x)) he
  have h2 : (∑ k ∈ Finset.range (n + 1), fun x => vecEuclideanNorm (∑ i ∈ s k, w i x)) =
      fun x => ∑ k ∈ Finset.range (n + 1), vecEuclideanNorm (∑ i ∈ s k, w i x) :=
    funext fun x => Finset.sum_apply x _ _
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : ∀ k ∈ Finset.range (n + 1),
      eLpNorm (fun x => vecEuclideanNorm (∑ i ∈ s k, w i x)) e volume ≤ C * vecLpNorm e U F := by
    intro k _
    have := hG k
    unfold vecLpNorm at this
    rwa [Measure.restrict_univ] at this
  refine (Finset.sum_le_sum h3).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_assoc]

end IsotropicDrift.Construction

end
