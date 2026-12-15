/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.Weight
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import IsotropicDrift.Foundations.HarnackTools.ConstantCompare

/-!
# Weighted logarithmic moment

The comparison of centers and the factor `λ^{κ - 1/2}` in Section 9.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

/-- The two (L¹) estimates for the logarithm at Section 9)
give the weighted moment `e.harnack.log` in the paper. -/
theorem weighted_log_moment_le {d : ℕ} (hd : 3 ≤ d) {U E B : Set (PDE.Vec d)}
    (hBU : B ⊆ U) (hB : MeasurableSet B) (hE : MeasurableSet E) (hfin : volume B ≠ ⊤)
    {c V : ℝ} (hc : 0 < c) (hmass : c ≤ volume.real (B ∩ E)) (hvol : volume.real B ≤ V)
    {lam : ℝ} (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    {l : PDE.Vec d → ℝ} (hl : IntegrableOn l B)
    {m a CE CG Θ : ℝ} (hΘ : 0 ≤ Θ) (hCE : 0 ≤ CE) (hCG : 0 ≤ CG)
    (hexterior : ∫ x in B ∩ E, |l x - m| ≤ CE * Θ)
    (hglobal : ∫ x in B, |l x - a| ≤ CG * lam ^ (-(1 / 2 : ℝ)) * Θ) :
    ∫ x in B, |l x - m| ∂weightedMeasure U E lam ≤
      (CE + CG + (CE + CG) / c * V) * Θ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : 1 < harnackKappa d := harnackKappa_gt_one (by linarith only [hd'])
  have hlm : ∀ t : ℝ, IntegrableOn (fun x => |l x - t|) B :=
    fun t => (hl.sub (integrableOn_const hfin)).abs
  have hs : ∀ S ⊆ B, volume S ≠ ⊤ :=
    fun S hS => ((measure_mono hS).trans_lt hfin.lt_top).ne
  have hSa : ∫ x in B ∩ E, |l x - a| ≤ CG * lam ^ (-(1 / 2 : ℝ)) * Θ :=
    (setIntegral_mono_set (hlm a) (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall inter_subset_left)).trans hglobal
  have hconst := abs_sub_le_of_l1 (hs (B ∩ E) inter_subset_left)
    (hl.mono_set inter_subset_left) hc hmass hexterior hSa
  let q := lam ^ (-(1 / 2 : ℝ))
  have hq : 1 ≤ q := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam₁ (by norm_num)
  have hconst' : |m - a| ≤ (CE + CG) / c * q * Θ := by
    refine hconst.trans ?_
    apply (div_le_iff₀ hc).2
    have he : (CE + CG) / c * q * Θ * c = CE * q * Θ + CG * q * Θ := by
      field_simp
    rw [he]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCE hq) hΘ) le_rfl
  let I := B ∩ Eᶜ
  have hI : I ⊆ B := inter_subset_left
  have hIvol : volume.real I ≤ V :=
    (ENNReal.toReal_mono hfin (measure_mono hI)).trans hvol
  have hIint : IntegrableOn (fun x => |l x - m|) I := (hlm m).mono_set hI
  have hia : IntegrableOn (fun x => |l x - a|) I := (hlm a).mono_set hI
  have hIC : IntegrableOn (fun _ : PDE.Vec d => |m - a|) I := integrableOn_const (hs I hI)
  have hIbound : (∫ x in I, |l x - m|) ≤ (CG + (CE + CG) / c * V) * q * Θ := by
    calc
      _ ≤ ∫ x in I, |l x - a| + |m - a| := by
        apply integral_mono hIint (hia.add hIC)
        intro x
        calc
          |l x - m| = |(l x - a) - (m - a)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      _ = (∫ x in I, |l x - a|) + |m - a| * volume.real I := by
        rw [integral_add hia hIC, setIntegral_const, smul_eq_mul, mul_comm (volume.real I)]
      _ ≤ CG * q * Θ + ((CE + CG) / c * q * Θ) * V := by
        apply add_le_add
          ((setIntegral_mono_set (hlm a) (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (Filter.Eventually.of_forall hI)).trans hglobal)
        have hV : 0 ≤ V := measureReal_nonneg.trans hIvol
        exact mul_le_mul hconst' hIvol measureReal_nonneg (by positivity)
      _ = _ := by ring
  have hsplit : (weightedMeasure U E lam).restrict B =
      volume.restrict (B ∩ E) + ENNReal.ofReal (lam ^ harnackKappa d) • volume.restrict I := by
    rw [weightedMeasure_eq U hE, Measure.restrict_add, Measure.restrict_smul,
      Measure.restrict_restrict hB, Measure.restrict_restrict hB]
    have he (S : Set (PDE.Vec d)) : B ∩ (U ∩ S) = B ∩ S := by
      rw [← inter_assoc, inter_eq_left.mpr hBU]
    rw [he, he]
  have hcancel : lam ^ harnackKappa d * q ≤ 1 := by
    rw [show q = lam ^ (-(1 / 2 : ℝ)) by rfl, ← Real.rpow_add hlam]
    exact Real.rpow_le_one hlam.le hlam₁ (by linarith only [hκ])
  have hcoef : 0 ≤ CG + (CE + CG) / c * V := by
    have : 0 ≤ V := measureReal_nonneg.trans hvol
    positivity
  rw [show (∫ x in B, |l x - m| ∂weightedMeasure U E lam) =
    ∫ x, |l x - m| ∂(weightedMeasure U E lam).restrict B by rfl, hsplit,
    integral_add_measure ((hlm m).mono_set inter_subset_left)
      (hIint.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _)]
  refine (add_le_add hexterior (mul_le_mul_of_nonneg_left hIbound
    (Real.rpow_nonneg hlam.le _))).trans ?_
  calc
    _ = CE * Θ + (lam ^ harnackKappa d * q) * ((CG + (CE + CG) / c * V) * Θ) := by ring
    _ ≤ CE * Θ + 1 * ((CG + (CE + CG) / c * V) * Θ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hcancel (mul_nonneg hcoef hΘ))
    _ = _ := by ring

end IsotropicDrift.Foundations.HarnackCore

end
