/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Proofs.UpdateNewResidual.GenSum
import IsotropicDrift.Proofs.UpdateNewResidual.Norms
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The `L¹` norms of the lifts of the annuli (Section 11)

`Σ_i ‖𝐰_i‖_{L¹} ≤ (n+1) C |U'|^{1-1/p} ‖F‖_{L^p(U)}`: the annuli of one generation are disjoint, so
`Σ_i |𝐰_i| = |Σ_i 𝐰_i|` on that generation, which has `L^p` norm at most `C ‖F‖_{L^p(U)}`
(`newres_gen_group_le`) and lives in `U'`; Hölder's inequality on `U'`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **The `L¹` norm of the annular lifts** (Section 11). -/
theorem newres_gen_L1_le {p : ℝ} (hp : 1 ≤ p) (n : ℕ) {t : Finset (Label d)}
    {w : Label d → Vec d → Vec d} {U U' : Set (Vec d)} {F : Vec d → Vec d} {C : ℝ≥0∞}
    (hrgen : ∀ i ∈ t, 0 < i.radius ∧ i.generation ≤ n)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → i.generation = j.generation →
      Disjoint (clearAplus i.center i.radius) (clearAplus j.center j.radius))
    (hAU : ∀ i ∈ t, clearA i.center i.radius ⊆ U)
    (hAp : ∀ i ∈ t, clearAplus i.center i.radius ⊆ U') (hU'm : MeasurableSet U')
    (hF : AEStronglyMeasurable F (volume.restrict U))
    (hw : ∀ i ∈ t, AEStronglyMeasurable (w i) volume)
    (hsupp : ∀ i ∈ t, ∀ᵐ x ∂volume, x ∉ clearAplus i.center i.radius → w i x = 0)
    (hbound : ∀ i ∈ t, vecLpNorm (ENNReal.ofReal p) (clearAplus i.center i.radius) (w i) ≤
      C * vecLpNorm (ENNReal.ofReal p) (clearA i.center i.radius) F) :
    ∑ i ∈ t, ∫⁻ x, ENNReal.ofReal (vecEuclideanNorm (w i x)) ≤
      ((n : ℝ≥0∞) + 1) * (C * vecLpNorm (ENNReal.ofReal p) U F) *
        (volume U') ^ (1 - 1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let e : ℝ≥0∞ := ENNReal.ofReal p
  have he1 : (1 : ℝ≥0∞) ≤ e := by
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  let s (k : ℕ) := t.filter (fun i => i.generation = k)
  let G (k : ℕ) (x : Vec d) := ∑ i ∈ s k, w i x
  have hsmem (k : ℕ) {i : Label d} (hi : i ∈ s k) : i ∈ t ∧ i.generation = k := by
    change i ∈ t.filter _ at hi
    exact ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  have hmeasN (i : Label d) (hi : i ∈ t) :
      AEMeasurable (fun x => ENNReal.ofReal (vecEuclideanNorm (w i x))) volume :=
    (continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hw i hi)).aemeasurable.ennreal_ofReal
  have hgroup (k : ℕ) : ∑ i ∈ s k, ∫⁻ x, ENNReal.ofReal (vecEuclideanNorm (w i x)) ≤
      (C * vecLpNorm e U F) * (volume U') ^ (1 - 1 / p) := by
    have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i ∈ t, x ∉ clearAplus i.center i.radius →
        w i x = 0 := (Filter.eventually_all_finset _).mpr hsupp
    -- pointwise identity: `Σ |w_i| = |Σ w_i|` on a generation
    have hid : ∀ᵐ x ∂(volume : Measure (Vec d)),
        ∑ i ∈ s k, ENNReal.ofReal (vecEuclideanNorm (w i x)) =
          ENNReal.ofReal (vecEuclideanNorm (G k x)) := by
      filter_upwards [hall] with x hx
      by_cases h : ∃ i₀ ∈ s k, x ∈ clearAplus i₀.center i₀.radius
      · obtain ⟨i₀, hi₀, hxi₀⟩ := h
        have hother : ∀ i ∈ s k, i ≠ i₀ → w i x = 0 := by
          intro i hi hne
          refine hx i (hsmem k hi).1 fun hxi => ?_
          exact Set.disjoint_left.mp (hdisj i (hsmem k hi).1 i₀ (hsmem k hi₀).1 hne
            ((hsmem k hi).2.trans (hsmem k hi₀).2.symm)) hxi hxi₀
        rw [Finset.sum_eq_single i₀ (fun i hi hne => by rw [hother i hi hne,
          vecEuclideanNorm_eq_zero_iff.mpr rfl, ENNReal.ofReal_zero]) (fun h => absurd hi₀ h)]
        change _ = ENNReal.ofReal (vecEuclideanNorm (∑ i ∈ s k, w i x))
        rw [Finset.sum_eq_single i₀ hother (fun h => absurd hi₀ h)]
      · push Not at h
        have hz : ∀ i ∈ s k, w i x = 0 := fun i hi => hx i (hsmem k hi).1 (h i hi)
        rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi, vecEuclideanNorm_eq_zero_iff.mpr rfl,
          ENNReal.ofReal_zero])]
        change _ = ENNReal.ofReal (vecEuclideanNorm (∑ i ∈ s k, w i x))
        rw [Finset.sum_eq_zero hz, vecEuclideanNorm_eq_zero_iff.mpr rfl, ENNReal.ofReal_zero]
    rw [← lintegral_finsetSum' _ (fun i hi => hmeasN i (hsmem k hi).1),
      lintegral_congr_ae (hid.mono fun x hx => hx)]
    have hG0 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ U' → G k x = 0 := by
      filter_upwards [hall] with x hx hxU'
      exact Finset.sum_eq_zero fun i hi => hx i (hsmem k hi).1 fun hxi =>
        hxU' (hAp i (hsmem k hi).1 hxi)
    have hGm : AEStronglyMeasurable (G k) (volume.restrict U') := by
      simp only [G, ← Finset.sum_apply]
      exact (Finset.aestronglyMeasurable_sum _ (fun i hi => hw i (hsmem k hi).1)).restrict
    have hint : ∫⁻ x, ENNReal.ofReal (vecEuclideanNorm (G k x)) =
        eLpNorm (fun x => vecEuclideanNorm (G k x)) 1 (volume.restrict U') := by
      rw [eLpNorm_one_eq_lintegral_enorm
        (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hGm)]
      have hen : ∀ x, ‖vecEuclideanNorm (G k x)‖ₑ = ENNReal.ofReal (vecEuclideanNorm (G k x)) :=
        fun x => Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg _)
      simp only [hen]
      rw [← lintegral_indicator hU'm]
      refine lintegral_congr_ae ?_
      filter_upwards [hG0] with x hx
      by_cases hxU' : x ∈ U'
      · rw [Set.indicator_of_mem hxU']
      · rw [Set.indicator_of_notMem hxU', hx hxU', vecEuclideanNorm_eq_zero_iff.mpr rfl,
          ENNReal.ofReal_zero]
    rw [hint]
    have hhol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U')
      (p := 1) (q := e) he1
      (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hGm)
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one,
      show e.toReal = p from ENNReal.toReal_ofReal hp0.le] at hhol
    refine hhol.trans (mul_le_mul_left ?_ _)
    exact (newres_vecLpNorm_mono_set (subset_univ U') (G k)).trans
      (newres_gen_group_le hp0 n hrgen hdisj hAU hF hw hsupp hbound k)
  have hsplit : ∑ i ∈ t, ∫⁻ x, ENNReal.ofReal (vecEuclideanNorm (w i x)) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ s k, ∫⁻ x, ENNReal.ofReal (vecEuclideanNorm (w i x)) :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hrgen i hi).2)) _).symm
  rw [hsplit]
  refine (Finset.sum_le_sum fun k _ => hgroup k).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  refine le_of_eq ?_
  ring

end IsotropicDrift.Construction

end
