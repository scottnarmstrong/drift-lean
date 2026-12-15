/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.MeanNormalization
public import IsotropicDrift.Foundations.ContractionClaim.PairVariance
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Linarith

/-! # The expected variance across all selected pairs

The paper, Section 10.
All first and second children have the same expected energy and mean.
The spatial positions are averaged independently inside each pair.
-/

public section

open MeasureTheory ProbabilityTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.ContractionClaim

/-- The average of the paired variances is integrable and obeys the identity
of the paper with the common energy and mean. -/
theorem expected_average_pairs {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (Q : ι → Set (Vec d))
    (hQ : ∀ i, IsOpen (Q i)) (hQ₀ : ∀ i, 0 < volume (Q i)) (hQf : ∀ i, volume (Q i) < ⊤)
    (I : Finset ι) (hI : I.Nonempty) (j : ι → ι) (i₀ : ι)
    (Y : Ω → Vec d → Vec d) (hY : ∀ i ω, MemVectorL2On (Q i) (Y ω)) :
    let E := fun i ω => integralAverage (Q i) (fun x => vecEuclideanNorm (Y ω x) ^ 2)
    let M := fun i ω => vectorIntegralAverage (Q i) (Y ω)
    let P := fun i ω => ∫ xy, vecEuclideanNorm (Y ω xy.1 - Y ω xy.2) ^ 2
      ∂(normalizedVolumeOn (Q i)).prod (normalizedVolumeOn (Q (j i)))
    let F := fun ω => (∑ i ∈ I, P i ω) / (I.card : ℝ)
    (∀ i, Integrable (E i) ν) →
    (∀ i, (∫ ω, E i ω ∂ν) = ∫ ω, E i₀ ω ∂ν) →
    (∀ i, IdentDistrib (M i) (M i₀) ν ν) →
    (∀ i ∈ I, IndepFun (M i) (M (j i)) ν) →
    Integrable F ν ∧ (∫ ω, E i₀ ω ∂ν) =
      1 / 2 * (∫ ω, F ω ∂ν) + vecEuclideanNorm (∫ ω, M i₀ ω ∂ν) ^ 2 := by
  intro E M P F hE hEeq hM hMp
  have hMi (i : ι) : Integrable (M i) ν :=
    integrable_vector_mean_of_energy (hQ i) (hQ₀ i) (hQf i) (hY i) (hM i).aemeasurable_fst (hE i)
  have hpair (i : ι) (hi : i ∈ I) :
      Integrable (P i) ν ∧ (∫ ω, E i₀ ω ∂ν) =
        (1 / 2 : ℝ) * (∫ ω, P i ω ∂ν) + vecEuclideanNorm (∫ ω, M i₀ ω ∂ν) ^ 2 := by
    let ρ := normalizedVolumeOn (Q i)
    let ρ' := normalizedVolumeOn (Q (j i))
    let : IsProbabilityMeasure ρ := isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (hQ₀ i) (hQf i)
    let : IsProbabilityMeasure ρ' :=
      isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (hQ₀ (j i)) (hQf (j i))
    have hy (ω : Ω) (l : Fin d) : MemLp (fun x => Y ω x l) 2 ρ :=
      memLp_normalizedVolumeOn_of_memLpOn (hY i ω l) (hQ₀ i)
    have hy' (ω : Ω) (l : Fin d) : MemLp (fun x => Y ω x l) 2 ρ' :=
      memLp_normalizedVolumeOn_of_memLpOn (hY (j i) ω l) (hQ₀ (j i))
    have hm (k) (ω : Ω) : (∫ x, Y ω x ∂normalizedVolumeOn (Q k)) = M k ω :=
      integral_normalized_eq_vector_mean (hQ₀ k) (hQf k) (hY k ω)
    have hMmean (k : ι) : (∫ ω, M k ω ∂ν) = ∫ ω, M i₀ ω ∂ν := (hM k).integral_eq
    have h := expected_pair_variance (ν := ν)
      (μ := normalizedVolumeOn (Q i)) (μ' := normalizedVolumeOn (Q (j i))) Y Y hy hy'
    dsimp only at h
    simp_rw [hm, integral_normalizedVolumeOn_eq_integralAverage] at h
    obtain ⟨hI, hV⟩ := h (hMi i) (hMi (j i)) (hMp i hi)
      ((hMmean (j i)).trans (hMmean i).symm) (hE i) (hE (j i))
      ((hEeq (j i)).trans (hEeq i).symm)
    rw [hEeq i, hMmean i] at hV
    exact ⟨hI, hV⟩
  have hPi (i : ι) (hi : i ∈ I) : Integrable (P i) ν := (hpair i hi).1
  have hInt : Integrable F ν := (integrable_finsetSum _ hPi).div_const _
  refine ⟨hInt, ?_⟩
  have hCard : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI.card_pos
  let e := ∫ ω, E i₀ ω ∂ν
  let mSq := vecEuclideanNorm (∫ ω, M i₀ ω ∂ν) ^ 2
  have he (i : ι) (hi : i ∈ I) : (∫ ω, P i ω ∂ν) = 2 * (e - mSq) := by
    have h := (hpair i hi).2
    change e = 1 / 2 * _ + mSq at h
    linarith only [h]
  have heq : (∫ ω, F ω ∂ν) = 2 * (e - mSq) := by
    dsimp only [F]
    rw [integral_div, integral_finsetSum _ hPi,
      Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
    field_simp
  change e = 1 / 2 * _ + mSq
  rw [heq]
  ring

end IsotropicDrift.Foundations.ContractionClaim

end
