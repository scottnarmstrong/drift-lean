/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.PairComparison
public import PDEFoundation.Sobolev.Mean
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! # Summing the paired comparisons

The spatial averaging step of Section 10.
Both families of children have disjoint interiors within each family.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.ContractionClaim

private theorem integralAverage_eq_of_volume_real {d : ℕ} {U : Set (Vec d)} {V : ℝ}
    (hV : volume.real U = V) (f : Vec d → ℝ) :
    integralAverage U f = V⁻¹ * ∫ x in U, f x := by
  rw [integralAverage, ← hV, Measure.real]

private theorem sum_average_le {d : ℕ} {ι : Type*} (I : Finset ι)
    {Q : ι → Set (Vec d)} {W : Set (Vec d)} {V : ℝ} (hV : 0 < V)
    (hm : ∀ i ∈ I, MeasurableSet (Q i))
    (hd : (↑I : Set ι).PairwiseDisjoint Q) (hsub : ∀ i ∈ I, Q i ⊆ W)
    (hvol : ∀ i ∈ I, volume.real (Q i) = V)
    {f : Vec d → ℝ} (hf : IntegrableOn f W) (hf₀ : ∀ x, 0 ≤ f x) :
    (∑ i ∈ I, integralAverage (Q i) f) ≤ V⁻¹ * ∫ x in W, f x := by
  calc
    _ = V⁻¹ * ∑ i ∈ I, ∫ x in Q i, f x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => integralAverage_eq_of_volume_real (hvol i hi) f
    _ = V⁻¹ * ∫ x in ⋃ i ∈ I, Q i, f x := by
      rw [integral_biUnion_finset I hm hd (fun i hi => hf.mono_set (hsub i hi))]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV.le)
      refine setIntegral_mono_set hf (Filter.Eventually.of_forall hf₀) ?_
      exact Filter.Eventually.of_forall (iUnion₂_subset hsub)

private theorem memLp_normalized_of_subset {d : ℕ} {E U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (hEU : E ⊆ U) (hE : 0 < volume E) :
    MemLp F 2 (normalizedVolumeOn E) :=
  memLp_normalizedVolumeOn_of_memLpOn (hF.mono_measure (Measure.restrict_mono hEU le_rfl)) hE

private theorem integrableOn_sq_norm_sub {d : ℕ} {U : Set (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U)) :
    IntegrableOn (fun x => vecEuclideanNorm (F x - G x) ^ 2) U := by
  simp only [vecEuclideanNorm_sq, vecNormSq_eq_sum_sq]
  refine integrable_finsetSum _ fun i _ => ?_
  exact ((LipschitzWith.eval (α := fun _ : Fin d => ℝ) i).comp_memLp rfl (hF.sub hG)).integrable_sq

/-- Averaging the five-term inequality of the paper over a pair of disjoint
families of equal-volume child sets. All pairs lie in B, where the
approximation error is averaged. L bounds the middle difference on each pair. -/
theorem average_pair_sq_le {d : ℕ} {ι : Type*} (I : Finset ι)
    {Q Q' : ι → Set (Vec d)} {W B : Set (Vec d)} {V L : ℝ}
    (hV : 0 < V) (hI : I.Nonempty) (hBW : B ⊆ W)
    (hvolW : volume.real W ≠ 0) (hvolB : volume.real B ≠ 0)
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) (hQ' : ∀ i ∈ I, MeasurableSet (Q' i))
    (hD : (↑I : Set ι).PairwiseDisjoint Q) (hD' : (↑I : Set ι).PairwiseDisjoint Q')
    (hB : ∀ i ∈ I, Q i ⊆ B) (hB' : ∀ i ∈ I, Q' i ⊆ B)
    (hvol : ∀ i ∈ I, volume.real (Q i) = V)
    (hvol' : ∀ i ∈ I, volume.real (Q' i) = V)
    {Y A G : Vec d → Vec d}
    (hY : MemLp Y 2 (volume.restrict W)) (hA : MemLp A 2 (volume.restrict W))
    (hG : MemLp G 2 (volume.restrict B))
    (hmid : ∀ i ∈ I, ∀ x ∈ Q i, ∀ y ∈ Q' i, vecEuclideanNorm (G x - G y) ≤ L) :
    ((∑ i ∈ I, ∫ xy, vecEuclideanNorm (Y xy.1 - Y xy.2) ^ 2
      ∂(normalizedVolumeOn (Q i)).prod (normalizedVolumeOn (Q' i))) / I.card) ≤
      5 * (2 * (volume.real W / (V * I.card)) *
        integralAverage W (fun x => vecEuclideanNorm (Y x - A x) ^ 2) +
        2 * (volume.real B / (V * I.card)) *
        integralAverage B (fun x => vecEuclideanNorm (A x - G x) ^ 2) + L ^ 2) := by
  let f := fun x => vecEuclideanNorm (Y x - A x) ^ 2
  let g := fun x => vecEuclideanNorm (A x - G x) ^ 2
  have hf := integrableOn_sq_norm_sub hY hA
  have hg := integrableOn_sq_norm_sub (hA.mono_measure (Measure.restrict_mono hBW le_rfl)) hG
  have hQc (i) (hi : i ∈ I) : 0 < volume (Q i) ∧ volume (Q i) < ⊤ := by
    have h := hV
    rw [← hvol i hi, Measure.real] at h
    exact ENNReal.toReal_pos_iff.mp h
  have hQ'c (i) (hi : i ∈ I) : 0 < volume (Q' i) ∧ volume (Q' i) < ⊤ := by
    have h := hV
    rw [← hvol' i hi, Measure.real] at h
    exact ENNReal.toReal_pos_iff.mp h
  have hp (i) (hi : i ∈ I) :
      (∫ z, vecEuclideanNorm (Y z.1 - Y z.2) ^ 2
        ∂(normalizedVolumeOn (Q i)).prod (normalizedVolumeOn (Q' i))) ≤
        5 * (integralAverage (Q i) f + integralAverage (Q i) g + L ^ 2 +
          integralAverage (Q' i) g + integralAverage (Q' i) f) := by
    let μ := normalizedVolumeOn (Q i)
    let μ' := normalizedVolumeOn (Q' i)
    let : IsProbabilityMeasure μ :=
      isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (hQc i hi).1 (hQc i hi).2
    let : IsProbabilityMeasure μ' :=
      isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (hQ'c i hi).1 (hQ'c i hi).2
    have ha : ∀ᵐ x ∂μ, x ∈ Q i :=
      Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (hQ i hi))
    have ha' : ∀ᵐ y ∂μ', y ∈ Q' i :=
      Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (hQ' i hi))
    have hm : ∀ᵐ z ∂μ.prod μ', vecEuclideanNorm (G z.1 - G z.2) ≤ L := by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ha,
        measurePreserving_snd.quasiMeasurePreserving.ae ha'] with z hz hz'
      exact hmid i hi z.1 hz z.2 hz'
    have h := integral_pair_sq_le
      (memLp_normalized_of_subset hY ((hB i hi).trans hBW) (hQc i hi).1)
      (memLp_normalized_of_subset hA ((hB i hi).trans hBW) (hQc i hi).1)
      (memLp_normalized_of_subset hG (hB i hi) (hQc i hi).1)
      (memLp_normalized_of_subset hY ((hB' i hi).trans hBW) (hQ'c i hi).1)
      (memLp_normalized_of_subset hA ((hB' i hi).trans hBW) (hQ'c i hi).1)
      (memLp_normalized_of_subset hG (hB' i hi) (hQ'c i hi).1) hm
    simp only [integral_normalizedVolumeOn_eq_integralAverage] at h
    exact h
  have hsum := Finset.sum_le_sum hp
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hf₁ := sum_average_le I hV hQ hD (fun i hi => (hB i hi).trans hBW) hvol hf
    (fun _ => sq_nonneg _)
  have hf₂ := sum_average_le I hV hQ' hD' (fun i hi => (hB' i hi).trans hBW) hvol' hf
    (fun _ => sq_nonneg _)
  have hg₁ := sum_average_le I hV hQ hD hB hvol hg (fun _ => sq_nonneg _)
  have hg₂ := sum_average_le I hV hQ' hD' hB' hvol' hg (fun _ => sq_nonneg _)
  have hcard : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI.card_pos
  change (∑ i ∈ I, ∫ xy, vecEuclideanNorm (Y xy.1 - Y xy.2) ^ 2
    ∂(normalizedVolumeOn (Q i)).prod (normalizedVolumeOn (Q' i))) / I.card ≤
    5 * (2 * (volume.real W / (V * I.card)) * integralAverage W f +
      2 * (volume.real B / (V * I.card)) * integralAverage B g + L ^ 2)
  apply (div_le_iff₀ hcard).2
  refine hsum.trans ?_
  calc
    _ ≤ 5 * (2 * (V⁻¹ * ∫ x in W, f x) +
        2 * (V⁻¹ * ∫ x in B, g x) + (I.card : ℝ) * L ^ 2) := by
          change (∑ i ∈ I, integralAverage (Q i) f) ≤ _ at hf₁
          change (∑ i ∈ I, integralAverage (Q' i) f) ≤ _ at hf₂
          change (∑ i ∈ I, integralAverage (Q i) g) ≤ _ at hg₁
          change (∑ i ∈ I, integralAverage (Q' i) g) ≤ _ at hg₂
          linarith only [hf₁, hf₂, hg₁, hg₂]
    _ = _ := by
        rw [integralAverage, integralAverage, ← Measure.real, ← Measure.real]
        field_simp

end IsotropicDrift.Foundations.ContractionClaim

end
