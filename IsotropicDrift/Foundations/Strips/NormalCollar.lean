/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.OneDimensional.ContinuousWeakIncrement

/-!
# One-dimensional estimates for the outer Poisson collar

The endpoint estimate is applied to normal sections of a zero-trace
function in Section 15 of an earlier version.
-/

public section

namespace IsotropicDrift.Foundations.Strips

open PDE MeasureTheory Set Filter
open scoped ENNReal

private theorem normal_increment_sq_le {a b : ℝ} (hab : a < b)
    {v g : ℝ → ℝ} (hv : ContinuousOn v (Icc a b))
    (hv₂ : MemLp v 2 (volume.restrict (Ioo a b)))
    (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hw : HasWeakDerivOnIoo a b v g)
    {s t c e : ℝ} (hc : a ≤ c) (he : e ≤ b) (hs : s ∈ Icc c e) (ht : t ∈ Icc c e) :
    |v t - v s| ^ 2 ≤ (e - c) * ∫ x in Icc c e, g x ^ 2 := by
  have hsq : IntegrableOn (fun x => g x ^ 2) (Icc a b) volume := hg.integrable_sq
  have hsub : Icc c e ⊆ Icc a b := Icc_subset_Icc hc he
  have haux (s t : ℝ) (hs : s ∈ Icc c e) (ht : t ∈ Icc c e) (hst : s ≤ t) :
      |v t - v s| ^ 2 ≤ (e - c) * ∫ x in Icc c e, g x ^ 2 := by
    have hinc := ContinuousOn.sq_abs_increment_le_of_hasWeakDerivOnIoo hab hv hv₂ hg hw
      (hsub hs) (hsub ht) hst
    simp only [Real.rpow_two, sq_abs] at hinc
    have hlen : t - s ≤ e - c := sub_le_sub ht.2 hs.1
    have hmass : (∫ x in Icc s t, g x ^ 2) ≤ ∫ x in Icc c e, g x ^ 2 :=
      setIntegral_mono_set (hsq.mono_set hsub) (.of_forall fun _ => sq_nonneg _)
        (.of_forall (Icc_subset_Icc hs.1 ht.2))
    rw [sq_abs]
    exact hinc.trans (mul_le_mul hlen hmass
      (integral_nonneg fun _ => sq_nonneg _) (sub_nonneg.mpr (hs.1.trans hs.2)))
  rcases le_total s t with h | h
  · exact haux s t hs ht h
  · simpa only [abs_sub_comm] using haux t s ht hs h

private theorem integral_sq_le_length_mul {v : ℝ → ℝ} {c e M : ℝ}
    (hce : c ≤ e) (hv : ContinuousOn v (Icc c e)) (hM : ∀ x ∈ Icc c e, v x ^ 2 ≤ M) :
    (∫ x in Icc c e, v x ^ 2) ≤ (e - c) * M := by
  have hf : IntegrableOn (fun x => v x ^ 2) (Icc c e) volume := (hv.pow 2).integrableOn_Icc
  have hfin : volume (Icc c e) ≠ ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have h := setIntegral_mono_on hf (integrableOn_const (C := M) hfin)
    measurableSet_Icc hM
  simpa only [setIntegral_const, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hce), smul_eq_mul] using h

/-- The zero endpoint gives the collar Poincaré bound with the
gradient integrated over that same interval. -/
theorem normal_endpoint_collar_sq_le {a b c e : ℝ} (hab : a < b)
    (hc : a ≤ c) (hce : c ≤ e) (he : e ≤ b)
    {v g : ℝ → ℝ} (hv : ContinuousOn v (Icc a b))
    (hv₂ : MemLp v 2 (volume.restrict (Ioo a b)))
    (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hw : HasWeakDerivOnIoo a b v g) (hz : v c = 0 ∨ v e = 0) :
    (∫ x in Icc c e, v x ^ 2) ≤
      (e - c) ^ 2 * ∫ x in Icc c e, g x ^ 2 := by
  rw [pow_two, mul_assoc]
  apply integral_sq_le_length_mul hce (hv.mono (Icc_subset_Icc hc he))
  intro t ht
  obtain ⟨s, hs, hs₀⟩ : ∃ s ∈ Icc c e, v s = 0 := by
    rcases hz with h | h
    · exact ⟨c, ⟨le_rfl, hce⟩, h⟩
    · exact ⟨e, ⟨hce, le_rfl⟩, h⟩
  simpa only [hs₀, sub_zero, sq_abs] using normal_increment_sq_le hab hv hv₂ hg hw hc he hs ht

end IsotropicDrift.Foundations.Strips
