/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import IsotropicDrift.Foundations.Gamma.Hoeffding
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Hoeffding's inequality for sums that are independent in each color class

The abstract probability statement behind `e.upd.hoeff` (Section 11): a finite sum of random
tile sums, split into finitely many color classes, each class mutually independent, each tile
sum centered and bounded, has a Gaussian tail.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace IsotropicDrift.UpdateConcentration

variable {Ω κ τ γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The tail bound for one color class at a nonnegative level. -/
private theorem class_tail (S : Finset τ) (X : τ → Ω → ℝ) (b : τ → ℝ)
    (hind : iIndepFun (fun Q : S => X Q) P)
    (hm : ∀ Q ∈ S, AEMeasurable (X Q) P)
    (hb : ∀ Q ∈ S, ∀ᵐ ω ∂P, |X Q ω| ≤ b Q)
    (hc : ∀ Q ∈ S, ∫ ω, X Q ω ∂P = 0)
    {v V : ℝ} (hv : 0 ≤ v) (hV : ∑ Q ∈ S, b Q ^ 2 ≤ V) :
    P {ω | v < |∑ Q ∈ S, X Q ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(v ^ 2 / 2) / V)) := by
  by_cases h0 : ∑ Q ∈ S, b Q ^ 2 = 0
  · have hz : ∀ᵐ ω ∂P, ∀ Q ∈ S, X Q ω = 0 := by
      rw [Filter.eventually_all_finset]
      intro Q hQ
      have hbQ : b Q = 0 := eq_zero_of_pow_eq_zero
        ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 Q hQ)
      filter_upwards [hb Q hQ] with ω hω
      exact abs_nonpos_iff.mp (hω.trans_eq hbQ)
    have hnull : P {ω | v < |∑ Q ∈ S, X Q ω|} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hz)
      intro ω hω h
      rw [Set.mem_ofPred_eq, sum_eq_zero h, abs_zero] at hω
      exact not_lt_of_ge hv hω
    rw [hnull]
    exact zero_le
  · have hpos : 0 < ∑ Q ∈ S, b Q ^ 2 :=
      lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    have h := Foundations.measure_abs_finsetSum_ge_le_hoeffding (P := P) (s := S) (X := X)
      (b := b) hind hm (fun Q hQ => (hb Q hQ).mono fun _ h => abs_le.mp h) hc hpos hv
    refine (measure_mono fun ω hω => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    · exact le_of_lt (α := ℝ) hω
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [show -v ^ 2 / (2 * ∑ Q ∈ S, b Q ^ 2) = -((v ^ 2 / 2) / ∑ Q ∈ S, b Q ^ 2) by ring,
        neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) hpos hV)

/-- Hoeffding's inequality for a finite sum split into finitely many color classes: in each
class the summands are mutually independent, and every summand is centered and bounded. -/
theorem finite_color_hoeffding [Fintype γ] [Nonempty γ] [DecidableEq γ]
    (T : Finset τ) (color : τ → γ) (X : τ → Ω → ℝ) (b : τ → ℝ)
    (hind : ∀ c, iIndepFun (fun Q : T.filter (fun Q => color Q = c) => X Q) P)
    (hm : ∀ Q ∈ T, AEMeasurable (X Q) P)
    (hb : ∀ Q ∈ T, ∀ᵐ ω ∂P, |X Q ω| ≤ b Q)
    (hc : ∀ Q ∈ T, ∫ ω, X Q ω ∂P = 0)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u < |∑ Q ∈ T, X Q ω|} ≤
      ENNReal.ofReal (2 * Fintype.card γ * Real.exp
        (-(u ^ 2 / (2 * (Fintype.card γ : ℝ) ^ 2)) / ∑ Q ∈ T, b Q ^ 2)) := by
  classical
  have hn : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : {ω | u < |∑ Q ∈ T, X Q ω|} ⊆
      ⋃ c, {ω | u / Fintype.card γ < |∑ Q ∈ T.filter (fun Q => color Q = c), X Q ω|} := by
    intro ω hω
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at h
    refine not_lt_of_ge ?_ (show u < |∑ Q ∈ T, X Q ω| from hω)
    rw [← sum_fiberwise T color (fun Q => X Q ω)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => h c).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
  have hclass (c : γ) :
      P {ω | u / Fintype.card γ < |∑ Q ∈ T.filter (fun Q => color Q = c), X Q ω|} ≤
        ENNReal.ofReal (2 * Real.exp
          (-(u ^ 2 / (2 * (Fintype.card γ : ℝ) ^ 2)) / ∑ Q ∈ T, b Q ^ 2)) := by
    have h := class_tail (P := P) (T.filter (fun Q => color Q = c)) X b (hind c)
      (fun Q hQ => hm Q (mem_filter.mp hQ).1) (fun Q hQ => hb Q (mem_filter.mp hQ).1)
      (fun Q hQ => hc Q (mem_filter.mp hQ).1) (div_nonneg hu hn.le)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ T) fun _ _ _ => sq_nonneg _)
    rwa [show (u / (Fintype.card γ : ℝ)) ^ 2 / 2 = u ^ 2 / (2 * (Fintype.card γ : ℝ) ^ 2) by
      rw [div_pow, div_div, mul_comm]] at h
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le P _).trans ?_)
  refine (sum_le_sum fun c _ => hclass c).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

variable {d : ℕ}

/-- The tile sum `Σ_{tile k = Q} a_k · Y_k`. -/
@[expose] noncomputable def tileSum [DecidableEq τ] (cells : Finset κ) (tile : κ → τ)
    (a : κ → PDE.Vec d) (Y : κ → Ω → PDE.Vec d) (Q : τ) (ω : Ω) : ℝ :=
  ∑ k ∈ cells.filter (fun k => tile k = Q), PDE.vecDot (a k) (Y k ω)

omit [MeasurableSpace Ω] in
/-- The sum over all cells is the sum of the tile sums. -/
theorem sum_tileSum [DecidableEq τ] (cells : Finset κ) (tile : κ → τ)
    (a : κ → PDE.Vec d) (Y : κ → Ω → PDE.Vec d) (ω : Ω) :
    ∑ Q ∈ cells.image tile, tileSum cells tile a Y Q ω =
      ∑ k ∈ cells, PDE.vecDot (a k) (Y k ω) :=
  sum_fiberwise_of_maps_to (fun _ hk => mem_image_of_mem _ hk) _

/-- `y ↦ a · y` is measurable. -/
theorem measurable_vecDot_left (a : PDE.Vec d) :
    Measurable (fun y : PDE.Vec d => PDE.vecDot a y) := by
  unfold PDE.vecDot
  fun_prop

/-- The constant `c(d) = 1 / (2 · 9^d)` of `e.upd.hoeff`. -/
@[expose] noncomputable def hoeffdingConst (d : ℕ) : ℝ := 1 / (2 * ((3 : ℝ) ^ d) ^ 2)

theorem hoeffdingConst_pos (d : ℕ) : 0 < hoeffdingConst d := by
  unfold hoeffdingConst
  positivity

/-- **Colored Hoeffding inequality** (Section 11, `e.upd.hoeff`, abstract form). Finitely many
cells `k` carry random vectors `Y k`; `tile` sends cells to tiles, `color` sends tiles to `3^d`
classes; the tile sums of one class are independent, and every tile sum is centered and bounded
by `A Q * B`. -/
theorem colored_hoeffding [DecidableEq τ]
    (cells : Finset κ) (tile : κ → τ) (color : τ → Fin d → Fin 3)
    (a : κ → PDE.Vec d) (Y : κ → Ω → PDE.Vec d) (A : τ → ℝ) (B : ℝ)
    (hm : ∀ k ∈ cells, AEMeasurable (Y k) P)
    (hind : ∀ c, iIndepFun
      (fun Q : (cells.image tile).filter (fun Q => color Q = c) =>
        tileSum cells tile a Y Q) P)
    (hb : ∀ Q ∈ cells.image tile, ∀ᵐ ω ∂P, |tileSum cells tile a Y Q ω| ≤ A Q * B)
    (hc : ∀ Q ∈ cells.image tile, ∫ ω, tileSum cells tile a Y Q ω ∂P = 0)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u < |∑ k ∈ cells, PDE.vecDot (a k) (Y k ω)|} ≤
      ENNReal.ofReal (2 * 3 ^ d * Real.exp
        (-(hoeffdingConst d * u ^ 2) / (B ^ 2 * ∑ Q ∈ cells.image tile, A Q ^ 2))) := by
  have hmeas : ∀ Q ∈ cells.image tile, AEMeasurable (tileSum cells tile a Y Q) P := by
    intro Q _
    refine Finset.aemeasurable_fun_sum _ fun k hk => ?_
    exact (measurable_vecDot_left (a k)).comp_aemeasurable (hm k (mem_filter.mp hk).1)
  have h := finite_color_hoeffding (P := P) (cells.image tile) color (tileSum cells tile a Y)
    (fun Q => A Q * B) hind hmeas hb hc hu
  simp only [sum_tileSum] at h
  refine h.trans_eq ?_
  have hcard : (Fintype.card (Fin d → Fin 3) : ℝ) = 3 ^ d := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hsum : ∑ Q ∈ cells.image tile, (A Q * B) ^ 2 =
      B ^ 2 * ∑ Q ∈ cells.image tile, A Q ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun Q _ => by ring
  rw [hcard, hsum, show hoeffdingConst d * u ^ 2 = u ^ 2 / (2 * ((3 : ℝ) ^ d) ^ 2) by
    unfold hoeffdingConst; ring]

omit [IsProbabilityMeasure P] in
/-- A tile sum of integrable cell vectors each of which has the law of its negative is
centered (Section 11, step (i)). -/
theorem integral_tileSum_eq_zero [DecidableEq τ]
    (cells : Finset κ) (tile : κ → τ) (a : κ → PDE.Vec d) (Y : κ → Ω → PDE.Vec d)
    (hint : ∀ k ∈ cells, Integrable (Y k) P)
    (hsymm : ∀ k ∈ cells, IdentDistrib (Y k) (fun ω => -Y k ω) P P) (Q : τ) :
    ∫ ω, tileSum cells tile a Y Q ω ∂P = 0 := by
  have hi : ∀ k ∈ cells, Integrable (fun ω => PDE.vecDot (a k) (Y k ω)) P := fun k hk =>
    integrable_finsetSum _ fun i _ => (integrable_pi_iff.mp (hint k hk) i).const_mul (a k i)
  unfold tileSum
  rw [integral_finsetSum _ fun k hk => hi k (mem_filter.mp hk).1]
  refine sum_eq_zero fun k hk => ?_
  have h := ((hsymm k (mem_filter.mp hk).1).comp (measurable_vecDot_left (a k))).integral_eq
  have hneg : ∀ ω, PDE.vecDot (a k) (-Y k ω) = -PDE.vecDot (a k) (Y k ω) := by
    intro ω
    simp only [PDE.vecDot, Pi.neg_apply, mul_neg, sum_neg_distrib]
  simp only [Function.comp_def, hneg, integral_neg] at h
  linarith only [h]

/-- The colored Hoeffding inequality with per-cell symmetry in place of centered tile sums. -/
theorem colored_hoeffding_of_symm [DecidableEq τ]
    (cells : Finset κ) (tile : κ → τ) (color : τ → Fin d → Fin 3)
    (a : κ → PDE.Vec d) (Y : κ → Ω → PDE.Vec d) (A : τ → ℝ) (B : ℝ)
    (hint : ∀ k ∈ cells, Integrable (Y k) P)
    (hsymm : ∀ k ∈ cells, IdentDistrib (Y k) (fun ω => -Y k ω) P P)
    (hind : ∀ c, iIndepFun
      (fun Q : (cells.image tile).filter (fun Q => color Q = c) =>
        tileSum cells tile a Y Q) P)
    (hb : ∀ Q ∈ cells.image tile, ∀ᵐ ω ∂P, |tileSum cells tile a Y Q ω| ≤ A Q * B)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u < |∑ k ∈ cells, PDE.vecDot (a k) (Y k ω)|} ≤
      ENNReal.ofReal (2 * 3 ^ d * Real.exp
        (-(hoeffdingConst d * u ^ 2) / (B ^ 2 * ∑ Q ∈ cells.image tile, A Q ^ 2))) :=
  colored_hoeffding cells tile color a Y A B (fun k hk => (hint k hk).aemeasurable) hind hb
    (fun Q _ => integral_tileSum_eq_zero cells tile a Y hint hsymm Q) hu

end IsotropicDrift.UpdateConcentration

end
