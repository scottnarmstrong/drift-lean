/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.RecordCost
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The variables `G_Π` and `Y_b` (Section 14)

`A = Υ C_S + 1`, `A' = Υ C_S 5^d + c₁/2 + A C₁`,
`G_Π = exp(A(2I+1) - (1 - log 2) ∑ n_i + A' ∑_h B_h + Υ Φ + (11d/2) log(3 r_b))`
and `Y_b = (∑_Π ν(Π) G_Π²)^{1/2}`. Here `B Π` stands for `∑_{h<I} B_h` and `F Π` for `Φ` of the
record `Π`, both random.

The Step 9 estimates: `Y_b` is measurable; wherever a record satisfies e.mom.count, e.mom.nu and
e.mom.cost, `(M/H)^Υ ≤ Y_b`; and the exponential bound for every record, the weight sum and the
last scale comparison give `(E Y_b²)^{1/2} ≤ r_{b-9}^{Υδ₁/8}`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace IsotropicDrift.Moments7

/-- `A = Υ C_S + 1` (Section 14). -/
@[expose] noncomputable def mom7A (p CS : ℝ) : ℝ := p * CS + 1

/-- `A' = Υ C_S 5^d + c₁/2 + A C₁` (Section 14). -/
@[expose] noncomputable def mom7A' (d : ℕ) (p CS : ℝ) : ℝ :=
  p * CS * 5 ^ d + mom7c1 d / 2 + mom7A p CS * mom7C1 d

/-- `A'` is positive. -/
theorem mom7_A'_pos (d : ℕ) {p CS : ℝ} (hp : 0 < p) (hCS : 1 ≤ CS) : 0 < mom7A' d p CS := by
  have hc := mom7_c1_nonneg d
  have hC := mom7_C1_nonneg d
  have h0 : 0 < CS := lt_of_lt_of_le one_pos hCS
  have h1 : 0 < p * CS * 5 ^ d := by positivity
  have h2 : 0 ≤ mom7A p CS * mom7C1 d := by
    unfold mom7A
    exact mul_nonneg (add_nonneg (mul_nonneg hp.le h0.le) zero_le_one) hC
  unfold mom7A'
  linarith only [h1, h2, hc]

variable {d : ℕ} {L : ℕ → ℕ} {k : ℕ} {T : Finset ((Fin d → ℤ) × ℕ)} {Ω : Type*}

/-- `G_Π` (Section 14), with `I = k + 1`, `p = Υ`, `R = r_b`. -/
@[expose] noncomputable def mom7G (p CS R : ℝ) (B F : Mom7Record L k T → Ω → ℝ)
    (rec : Mom7Record L k T) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp
    (mom7A p CS * (2 * ((k + 1 : ℕ) : ℝ) + 1) - (1 - Real.log 2) * mom7Count rec +
      mom7A' d p CS * B rec ω + p * F rec ω + 11 * d / 2 * Real.log (3 * R)))

/-- `Y_b = (∑_Π ν(Π) G_Π²)^{1/2}` (Section 14). -/
@[expose] noncomputable def mom7Y (p CS R : ℝ) (B F : Mom7Record L k T → Ω → ℝ) (ω : Ω) :
    ℝ≥0∞ :=
  (∑' rec : Mom7Record L k T,
    ENNReal.ofReal (mom7Nu rec) * mom7G p CS R B F rec ω ^ (2 : ℕ)) ^ (1 / 2 : ℝ)

/-- `Y_b² = ∑_Π ν(Π) G_Π²`. -/
theorem mom7_Y_sq (p CS R : ℝ) (B F : Mom7Record L k T → Ω → ℝ) (ω : Ω) :
    mom7Y p CS R B F ω ^ (2 : ℕ) =
      ∑' rec : Mom7Record L k T,
        ENNReal.ofReal (mom7Nu rec) * mom7G p CS R B F rec ω ^ (2 : ℕ) := by
  rw [mom7Y, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- `G_Π` is measurable. -/
theorem mom7_aemeasurable_G (p CS R : ℝ) {B F : Mom7Record L k T → Ω → ℝ}
    (rec : Mom7Record L k T) (hB : AEMeasurable (B rec) P) (hF : AEMeasurable (F rec) P) :
    AEMeasurable (mom7G p CS R B F rec) P := by
  refine (Real.measurable_exp.comp_aemeasurable ?_).ennreal_ofReal
  exact ((aemeasurable_const.add (hB.const_mul _)).add (hF.const_mul _)).add aemeasurable_const

/-- `Y_b` is measurable, as a sum of measurable terms over the countably many records. -/
theorem mom7_aemeasurable_Y (p CS R : ℝ) {B F : Mom7Record L k T → Ω → ℝ}
    (hB : ∀ rec, AEMeasurable (B rec) P) (hF : ∀ rec, AEMeasurable (F rec) P) :
    AEMeasurable (mom7Y p CS R B F) P :=
  (AEMeasurable.tsum fun rec =>
    ((mom7_aemeasurable_G p CS R rec (hB rec) (hF rec)).pow_const 2).const_mul _).pow_const _

/-- `Y_b` is measurable when the marks and the cost are. -/
theorem mom7_measurable_Y (p CS R : ℝ) {B F : Mom7Record L k T → Ω → ℝ}
    (hB : ∀ rec, Measurable (B rec)) (hF : ∀ rec, Measurable (F rec)) :
    Measurable (mom7Y p CS R B F) := by
  refine Measurable.pow_const (Measurable.tsum fun rec => ?_) _
  refine ((Measurable.ennreal_ofReal (Real.measurable_exp.comp ?_)).pow_const 2).const_mul _
  exact ((measurable_const.add ((hB rec).const_mul _)).add ((hF rec).const_mul _)).add
    measurable_const

omit [MeasurableSpace Ω] in
/-- **The realized record dominates** (Section 14): at a point where a record `Π_*`
satisfies e.mom.count (`hcount`), e.mom.nu (`hweight`) and e.mom.cost (`hcost`),
`M^Υ ≤ H^Υ Y_b`, with `M = M_b` and `H = 2 H₀^{N^{core}}`. -/
theorem mom7_pow_le_Y {p CS R : ℝ} (hp : 0 ≤ p) (hCS : 1 ≤ CS)
    {B F : Mom7Record L k T → Ω → ℝ} (ω : Ω) {M H : ℝ} (hM : 0 < M) (hH : 0 < H)
    (rec : Mom7Record L k T) (hν : 0 < mom7Nu rec)
    (hcount : (mom7Count rec : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 + mom7C1 d * B rec ω)
    (hweight : -Real.log (mom7Nu rec) ≤ 2 * Real.log 2 * mom7Count rec +
      mom7c1 d * B rec ω + 11 * d * Real.log (3 * R))
    (hcost : Real.log (M / H) ≤ CS * mom7Count rec + 5 ^ d * CS * B rec ω + F rec ω) :
    ENNReal.ofReal M ^ p ≤ ENNReal.ofReal H ^ p * mom7Y p CS R B F ω := by
  set g : ℝ := Real.exp
    (mom7A p CS * (2 * ((k + 1 : ℕ) : ℝ) + 1) - (1 - Real.log 2) * mom7Count rec +
      mom7A' d p CS * B rec ω + p * F rec ω + 11 * d / 2 * Real.log (3 * R)) with hg
  have hreal : (M / H) ^ p ≤ mom7Nu rec ^ (1 / 2 : ℝ) * g := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos hM hH) _)
      (mul_pos (Real.rpow_pos_of_pos hν _) (Real.exp_pos _))).mp
    rw [Real.log_rpow (div_pos hM hH), Real.log_mul (Real.rpow_pos_of_pos hν _).ne'
      (Real.exp_ne_zero _), Real.log_rpow hν, Real.log_exp]
    have hA : 0 ≤ mom7A p CS := add_nonneg (mul_nonneg hp (zero_le_one.trans hCS)) zero_le_one
    have h1 := mul_le_mul_of_nonneg_left hcount hA
    have h2 := mul_le_mul_of_nonneg_left hcost hp
    unfold mom7A' mom7A at *
    linarith only [h1, h2, hweight]
  have hY : ENNReal.ofReal (mom7Nu rec ^ (1 / 2 : ℝ) * g) ≤ mom7Y p CS R B F ω := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hν.le _),
      ← ENNReal.ofReal_rpow_of_nonneg hν.le (by norm_num), mom7Y, one_div]
    apply (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).mpr
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two]
    exact ENNReal.le_tsum
      (f := fun r => ENNReal.ofReal (mom7Nu r) * mom7G p CS R B F r ω ^ (2 : ℕ)) rec
  have h := mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal hreal).trans hY)
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal H ^ p from bot_le)
  refine le_trans (le_of_eq ?_) h
  rw [ENNReal.ofReal_rpow_of_pos hM, ENNReal.ofReal_rpow_of_pos hH,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hH.le _),
    ← Real.mul_rpow hH.le (div_nonneg hM.le hH.le), mul_div_cancel₀ _ hH.ne']

/-- **The second moment** (Section 14):
`E Y_b² ≤ (3r_b)^{12d+1} e^{2A(2I+1)+1} ≤ s^{Υδ₁/4}`, hence `(E Y_b²)^{1/2} ≤ s^{Υδ₁/8}`,
`s = r_{b-9}`. `hexp` is the exponential bound of Step 8, `hweights` the weight sum of Step 7
and `hscale` the base-scale comparison. -/
theorem mom7_second_moment {p δ CS R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    {B F : Mom7Record L k T → Ω → ℝ}
    (hB : ∀ rec, AEMeasurable (B rec) P) (hF : ∀ rec, AEMeasurable (F rec) P)
    (hexp : ∀ rec, ∫⁻ ω, ENNReal.ofReal (Real.exp
        (2 * mom7A' d p CS * B rec ω + 2 * p * F rec ω)) ∂P ≤
      ENNReal.ofReal (Real.exp ((1 + (mom7Count rec : ℝ)) / 100)))
    (hweights : ∑' rec : Mom7Record L k T, ENNReal.ofReal (mom7Nu rec) ≤
      ENNReal.ofReal ((3 * R) ^ (d + 1)))
    (hscale : (3 * R) ^ (12 * d + 1) *
        Real.exp (2 * mom7A p CS * (2 * ((k + 1 : ℕ) : ℝ) + 1) + 1) ≤ s ^ (p * δ / 4)) :
    (∫⁻ ω, mom7Y p CS R B F ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (s ^ (p * δ / 8)) := by
  set A := mom7A p CS with hA
  set E := Real.exp (2 * A * (2 * ((k + 1 : ℕ) : ℝ) + 1) + 1) with hE
  set D := (3 * R) ^ (11 * d) * E with hD
  have hD0 : 0 ≤ D := by positivity
  have hrow (rec : Mom7Record L k T) :
      ∫⁻ ω, mom7G p CS R B F rec ω ^ (2 : ℕ) ∂P ≤ ENNReal.ofReal D := by
    set K := 2 * A * (2 * ((k + 1 : ℕ) : ℝ) + 1) - 2 * (1 - Real.log 2) * mom7Count rec +
      11 * d * Real.log (3 * R) with hK
    have hsplit (ω : Ω) : mom7G p CS R B F rec ω ^ (2 : ℕ) =
        ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (Real.exp
          (2 * mom7A' d p CS * B rec ω + 2 * p * F rec ω)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mom7G,
        ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← hA]
      congr 2
      rw [hK]
      push_cast
      ring
    have hm : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp
        (2 * mom7A' d p CS * B rec ω + 2 * p * F rec ω))) P :=
      (Real.measurable_exp.comp_aemeasurable
        (((hB rec).const_mul _).add ((hF rec).const_mul _))).ennreal_ofReal
    simp_rw [hsplit]
    rw [lintegral_const_mul'' _ hm]
    refine (mul_le_mul_of_nonneg_left (hexp rec) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrad : Real.exp (11 * d * Real.log (3 * R)) = (3 * R) ^ (11 * d) := by
      rw [← Real.exp_log (pow_pos (by positivity : 0 < 3 * R) (11 * d)), Real.log_pow]
      push_cast
      rfl
    rw [hD, hE, ← hrad, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hn : 0 ≤ (mom7Count rec : ℝ) := Nat.cast_nonneg _
    have hlog : Real.log 2 ≤ 99 / 100 := Real.log_two_lt_d9.le.trans (by norm_num)
    have h := mul_le_mul_of_nonneg_right hlog hn
    rw [hK]
    linarith only [h, hn]
  have hmain : ∫⁻ ω, mom7Y p CS R B F ω ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal ((3 * R) ^ (12 * d + 1) * E) := by
    have hm (rec : Mom7Record L k T) :
        AEMeasurable (fun ω => mom7G p CS R B F rec ω ^ (2 : ℕ)) P :=
      (mom7_aemeasurable_G p CS R rec (hB rec) (hF rec)).pow_const 2
    simp_rw [ENNReal.rpow_two, mom7_Y_sq]
    rw [lintegral_tsum fun rec => (hm rec).const_mul _]
    simp_rw [lintegral_const_mul'' _ (hm _)]
    refine (ENNReal.tsum_le_tsum fun rec =>
      mul_le_mul_of_nonneg_left (hrow rec) bot_le).trans ?_
    rw [ENNReal.tsum_mul_right]
    refine (mul_le_mul_of_nonneg_right hweights bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), hD, ← mul_assoc, ← pow_add,
      show d + 1 + 11 * d = 12 * d + 1 by omega]
  rw [one_div]
  apply (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2)).mpr
  refine hmain.trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs.le _) (by norm_num),
    ← Real.rpow_mul hs.le, show p * δ / 8 * 2 = p * δ / 4 by ring]
  exact ENNReal.ofReal_le_ofReal hscale

end IsotropicDrift.Moments7

end
