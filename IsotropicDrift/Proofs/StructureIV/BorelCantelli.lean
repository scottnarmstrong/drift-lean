/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Proofs.Density.DensityScales
import IsotropicDrift.Proofs.Cover.ScaleFacts
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Borel–Cantelli for the repair balls (Section 15)

The contact bound of `l.contact` at the exponent `q = Υ` gives
`P[𝒲_j(z)] ≤ 2 r_{j-9}^{-Υδ₁/2}`, which is summable in `j`. Hence, almost surely, every unit cell
meets the repair balls of only finitely many dates.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.StructureIV

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
  {p : ConstructionParams d} {kit : Kit d} {run : Run d}

/-- The probability of the contact event, from the weighted bound of `l.contact`. -/
theorem iv_prob_contact_le {j : ℕ} {z : Fin d → ℤ} {q : ℝ} (hq : 0 ≤ q)
    (hW : NullMeasurableSet (X ⁻¹' contactEvent p kit run j z) P)
    (h : ∫⁻ ω, (X ⁻¹' contactEvent p kit run j z).indicator
      (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
        (q * (contactCores p kit run j z (X ω) : ℝ)))) ω ∂P ≤
      ENNReal.ofReal (2 * p.S.r (j - 9) ^ (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2)))) :
    P (X ⁻¹' contactEvent p kit run j z) ≤
      ENNReal.ofReal (2 * p.S.r (j - 9) ^ (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) := by
  refine (lintegral_indicator_one₀ hW).ge.trans ((lintegral_mono ?_).trans h)
  intro ω
  apply indicator_le_indicator
  change 1 ≤ ENNReal.ofReal (_ ^ _)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow
    (by linarith only [p.K.two_le_cShell]) (mul_nonneg hq (Nat.cast_nonneg _)))

/-- The stage scales raised to a negative power are summable. -/
theorem iv_summable_r_rpow_neg (S : ScaleParameters p.K p.α) {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => 2 * S.r n ^ (-c) := by
  have hq0 : (0 : ℝ) ≤ (3 : ℝ) ^ (-c) := Real.rpow_nonneg (by norm_num) _
  have hq1 : (3 : ℝ) ^ (-c) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hc)
  have hr (n : ℕ) : 0 < S.r n := by
    unfold ScaleParameters.r
    positivity
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg zero_le_two (Real.rpow_nonneg (hr n).le _))
    (fun n => ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_left 2)
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have h3 : (3 : ℝ) ^ n ≤ S.r n := by
    unfold ScaleParameters.r
    exact pow_le_pow_right₀ (by norm_num) ((Nat.le_add_left n S.mBase).trans (Cover.base_le_m S n))
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h3 (neg_nonpos.mpr hc.le)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- **Borel–Cantelli** (Section 15): almost surely every unit cell is in contact with the
repair balls of only finitely many dates. -/
theorem iv_ae_eventually_not_contact (hd : 3 ≤ d) (hsc : DensityScales p)
    (h : ∀ j : ℕ, 9 ≤ j → ∀ z : Fin d → ℤ,
      P (X ⁻¹' contactEvent p kit run j z) ≤
        ENNReal.ofReal (2 * p.S.r (j - 9) ^
          (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2)))) :
    ∀ᵐ ω ∂P, ∀ z : Fin d → ℤ, ∀ᶠ j in atTop, X ω ∉ contactEvent p kit run j z := by
  have hc : 0 < (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2 := by
    have hU : (0 : ℝ) < p.K.upsilon p.α := by
      exact_mod_cast (show 0 < p.K.upsilon p.α from lt_of_lt_of_le two_pos hsc.2.1)
    exact half_pos (mul_pos hU (delta1_le_half hd p.S.one_lt_alpha).1)
  refine ae_all_iff.mpr fun z => ?_
  have hsum : (∑' n : ℕ, P (X ⁻¹' contactEvent p kit run (n + 9) z)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (iv_summable_r_rpow_neg p.S hc).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun n => ?_)
    have hn := h (n + 9) (Nat.le_add_left 9 n) z
    rwa [Nat.add_sub_cancel] at hn
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨J + 9, fun j hj => ?_⟩
  have h9 : j - 9 + 9 = j := by omega
  have := hJ (j - 9) (by omega)
  rwa [h9] at this

end IsotropicDrift.Construction.StructureIV

end
