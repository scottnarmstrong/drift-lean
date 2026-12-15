/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.ExpTools
public import IsotropicDrift.Proofs.Moments7.RecordCost
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.LatticePoint
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exponential bound for a fixed comparison record (Section 14)

For a fixed record, `S_Π = 2A' ∑_{h<I} B_h + 2Υ Φ` satisfies
`log E e^{S_Π} ≤ 10⁻² (1 + ∑ n_i)`.

`Φ` is the sum of the drift summands: `D i U` for `U ∈ 𝒬_i`, `1 ≤ i < I` (the summands of
`μ̄_i X_i`), the root summands `Droot j`, `I - 1 ≤ j ≤ b - 1`, and the base summands `Dbase u`,
`u ∈ 𝒬_0`. The hypotheses are the printed ones: (A3), the mark bound, the localisation of every
mark and summand, and the bounds `O_{Γ₁}(σ)`.
-/

public section

open MeasureTheory ProbabilityTheory Finset PDE
open scoped ENNReal

namespace IsotropicDrift.Moments7

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {L : ℕ → ℕ} {k : ℕ} {T : Finset ((Fin d → ℤ) × ℕ)}

/-- Windows of side `s r` centred at `r q`, `r q'`, with `q ≡ q'` modulo `N` and `q ≠ q'`, are at
sup distance at least `(N - s) r`. -/
theorem mom7_window_separation {N : ℕ} {r s : ℝ} (hr : 0 < r) {q q' : Fin d → ℤ}
    (hcls : (fun j => (q j : ZMod N)) = fun j => (q' j : ZMod N)) (hne : q ≠ q') :
    ∀ x ∈ cube (r • latticePoint q) (s * r), ∀ y ∈ cube (r • latticePoint q') (s * r),
      ((N : ℝ) - s) * r ≤ dist x y := by
  intro x hx y hy
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hdvd : (N : ℤ) ∣ q j - q' j :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (q' j) (q j) N).1 (congrFun hcls j).symm
  have hN : (N : ℤ) ≤ |q j - q' j| :=
    Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hj)) ((dvd_abs _ _).2 hdvd)
  have hN' : (N : ℝ) ≤ |(q j : ℝ) - q' j| := by exact_mod_cast hN
  have hxj := hx j (Set.mem_univ j)
  have hyj := hy j (Set.mem_univ j)
  change r * (q j : ℝ) - s * r / 2 < x j ∧ x j < r * (q j : ℝ) + s * r / 2 at hxj
  change r * (q' j : ℝ) - s * r / 2 < y j ∧ y j < r * (q' j : ℝ) + s * r / 2 at hyj
  refine le_trans ?_ (dist_le_pi_dist x y j)
  rw [Real.dist_eq]
  have h1 := mul_le_mul_of_nonneg_left hN' hr.le
  have h2 : r * |(q j : ℝ) - q' j| = |r * (q j : ℝ) - r * q' j| := by
    rw [← mul_sub, abs_mul, abs_of_pos hr]
  have h3 : |r * (q j : ℝ) - r * q' j| ≤ |x j - y j| + s * r := by
    have h4 : |(r * (q j : ℝ) - x j) + (y j - r * q' j)| ≤ s * r := by
      rw [abs_le]
      constructor <;> linarith only [hxj.1, hxj.2, hyj.1, hyj.2]
    have h5 : r * (q j : ℝ) - r * q' j =
        (x j - y j) + ((r * (q j : ℝ) - x j) + (y j - r * q' j)) := by ring
    rw [h5]
    exact (abs_add_le _ _).trans (add_le_add le_rfl h4)
  linarith only [h1, h2, h3]

private theorem mom7_isOpen_cube (x : Vec d) (R : ℝ) : IsOpen (cube x R) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

/-- **One family of lists**: the functions `X q`, `q ∈ s`, of `ω_m` on the windows of side
`s₀ r` centred at `r q`, `r = 3^m`, are split into the `N^d` classes of `q` modulo `N`,
`N - s₀ > 1`, each class with weight `w`. If each function satisfies `E exp(X_q/w) ≤ e^β`, then
the whole family is a block of weight `N^d w` and cost `w β #s`. -/
theorem mom7_block_lists [IsProbabilityMeasure P]
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} {lam η α : ℝ}
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs) (m : ℕ)
    {N : ℕ} [NeZero N] {s₀ : ℝ} (hN : 1 < (N : ℝ) - s₀) (s : Finset (Fin d → ℤ))
    (X : (Fin d → ℤ) → Ω → ℝ) {w β : ℝ} (hw : 0 < w)
    (hloc : ∀ q ∈ s, ∃ g : Ω → ℝ, Measurable[fieldSigma a bs m
        (cube ((3 : ℝ) ^ m • latticePoint q) (s₀ * (3 : ℝ) ^ m))] g ∧ X q =ᵐ[P] g)
    (hexp : ∀ q ∈ s, ∫⁻ ω, ENNReal.ofReal (Real.exp (X q ω / w)) ∂P ≤
      ENNReal.ofReal (Real.exp β)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ q ∈ s, X q ω) / ((N : ℝ) ^ d * w))) ∂P ≤
      ENNReal.ofReal (Real.exp ((w * β * s.card) / ((N : ℝ) ^ d * w))) := by
  classical
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := pow_pos (by norm_num) m
  have hX (q : Fin d → ℤ) (hq : q ∈ s) : AEMeasurable (X q) P := by
    obtain ⟨g, hg, he⟩ := hloc q hq
    exact ⟨g, hg.mono (Foundations.fieldSigma_le henv _ _) le_rfl, he⟩
  set cls : (Fin d → ℤ) → (Fin d → ZMod N) := fun q j => (q j : ZMod N) with hcls
  set F : (Fin d → ZMod N) → Finset (Fin d → ℤ) := fun ρ => s.filter fun q => cls q = ρ with hF
  have hfib (f : (Fin d → ℤ) → ℝ) : ∑ ρ, ∑ q ∈ F ρ, f q = ∑ q ∈ s, f q :=
    sum_fiberwise s cls f
  have hblock (ρ : Fin d → ZMod N) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ q ∈ F ρ, X q ω) / w)) ∂P ≤
        ENNReal.ofReal (Real.exp ((w * β * (F ρ).card) / w)) := by
    have h := mom7_lintegral_exp_sum_indep (P := P) henv hscale m
      (ρ := ((N : ℝ) - s₀) * (3 : ℝ) ^ m)
      (lt_mul_of_one_lt_left h3 hN) (F ρ)
      (fun q => cube ((3 : ℝ) ^ m • latticePoint q) (s₀ * (3 : ℝ) ^ m))
      (fun _ _ => mom7_isOpen_cube _ _)
      (fun q hq q' hq' hne => mom7_window_separation h3
        ((mem_filter.1 hq).2.trans (mem_filter.1 hq').2.symm) hne)
      (fun q ω => X q ω / w)
      (fun q hq => by
        obtain ⟨g, hg, he⟩ := hloc q (mem_filter.1 hq).1
        exact ⟨fun ω => g ω / w, hg.div_const w, he.mono fun ω h => by
          change X q ω / w = g ω / w
          rw [h]⟩)
    simp_rw [sum_div]
    rw [h]
    refine (prod_le_prod fun q hq => hexp q (mem_filter.1 hq).1).trans_eq ?_
    rw [prod_const, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have := hw.ne'
    congr 2
    field_simp
    exact mul_comm _ _
  have h := mom7_block_sum (P := P) (univ : Finset (Fin d → ZMod N)) univ_nonempty
    (fun ρ ω => ∑ q ∈ F ρ, X q ω) (fun _ => w) (fun ρ => w * β * (F ρ).card)
    (fun ρ _ => Finset.aemeasurable_fun_sum _ fun q hq => hX q (mem_filter.1 hq).1)
    (fun _ _ => hw) (fun ρ _ => hblock ρ)
  have hW : ∑ _ρ : Fin d → ZMod N, w = (N : ℝ) ^ d * w := by
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow]
  have hc : ∑ ρ, w * β * ((F ρ).card : ℝ) = w * β * s.card := by
    rw [← mul_sum]
    congr 1
    have := hfib fun _ => (1 : ℝ)
    simpa only [sum_const, nsmul_eq_mul, mul_one] using this
  have hT (ω : Ω) : ∑ ρ, ∑ q ∈ F ρ, X q ω = ∑ q ∈ s, X q ω := hfib fun q => X q ω
  simp only [hW, hc, hT] at h
  exact h

omit [MeasurableSpace Ω] in
/-- The exponential `2A' ∑_{h<I} B_h`, written as the sum of the marks over the lists. -/
theorem mom7_markSum_eq (rec : Mom7Record L k T) (mk : ℕ → (Fin d → ℤ) → Ω → Prop)
    (κ : ℝ) (ω : Ω) :
    κ * (mom7MarkSum rec (fun h q => mk h q ω) : ℝ) =
      ∑ h ∈ range (k + 1), ∑ q ∈ mom7Region rec h,
        ({ω | mk h q ω} : Set Ω).indicator (fun _ => κ) ω := by
  classical
  rw [mom7MarkSum, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have h1 : ∀ q, ({ω | mk h q ω} : Set Ω).indicator (fun _ => κ) ω =
      if mk h q ω then κ else 0 := fun q => by
    rw [Set.indicator_apply]
    exact if_congr Iff.rfl rfl rfl
  rw [sum_congr rfl fun q _ => h1 q, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm,
    mom7Marks]

/-- **The marks** (Section 14). With the list weights `ϑ_h 67^{-d}`,
`ϑ_h = 16·67^d A'/(Υδ₁ log r_h)`, the marks of all levels form a block of weight `∑ ϑ_h` and cost
`10⁻³ ∑_{h<I} n_{h+1}`. -/
theorem mom7_block_marks [IsProbabilityMeasure P]
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} {lam η α : ℝ}
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs)
    (rec : Mom7Record L k T) (m : ℕ → ℕ) (mk : ℕ → (Fin d → ℤ) → Ω → Prop)
    {p δ A' : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hA : 0 < A')
    (hloc : ∀ h ≤ k, ∀ q ∈ mom7Region rec h, ∃ E : Set Ω,
      MeasurableSet[fieldSigma a bs (m h)
        (cube ((3 : ℝ) ^ m h • latticePoint q) (65 * (3 : ℝ) ^ m h))] E ∧
        {ω | mk h q ω} =ᵐ[P] E)
    (hmark : ∀ h ≤ k, ∀ q ∈ mom7Region rec h,
      P {ω | mk h q ω} ≤ ENNReal.ofReal (((3 : ℝ) ^ m h) ^ (-(p * δ / 2))))
    (hm : ∀ h ≤ k, 1 ≤ m h)
    (ℓ : ℕ → ℕ) (hℓ : ∀ h ≤ k, mom7Ratio rec (h + 1) ≤ ℓ h)
    (hregion : ∀ h ≤ k, (4 * (ℓ h : ℝ) + 2) ^ d * ((3 : ℝ) ^ m h) ^ (-(3 * p * δ / 8)) ≤
      1 / 10 ^ 3)
    (hθ : ∑ h ∈ range (k + 1), 16 * 67 ^ d * A' / (p * δ * Real.log ((3 : ℝ) ^ m h)) ≤
      1 / 4) :
    ∃ W : ℝ, 0 < W ∧ W ≤ 1 / 4 ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (2 * A' * (mom7MarkSum rec (fun h q => mk h q ω) : ℝ) / W)) ∂P ≤
      ENNReal.ofReal (Real.exp
        ((∑ h ∈ range (k + 1), ((mom7Cubes rec (h + 1)).card : ℝ) / 10 ^ 3) / W)) ∧
      AEMeasurable (fun ω => 2 * A' * (mom7MarkSum rec (fun h q => mk h q ω) : ℝ)) P := by
  classical
  set θ : ℕ → ℝ := fun h => 16 * 67 ^ d * A' / (p * δ * Real.log ((3 : ℝ) ^ m h)) with hθdef
  have hr1 (h : ℕ) (hh : h ≤ k) : 1 < (3 : ℝ) ^ m h :=
    one_lt_pow₀ (by norm_num) (by have := hm h hh; omega)
  have hlog (h : ℕ) (hh : h ≤ k) : 0 < Real.log ((3 : ℝ) ^ m h) := Real.log_pos (hr1 h hh)
  have hθ0 (h : ℕ) (hh : h ≤ k) : 0 < θ h := by
    have := hlog h hh
    simp only [hθdef]
    positivity
  have hle (h : ℕ) (hh : h ∈ range (k + 1)) : h ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hh)
  set X : ℕ → (Fin d → ℤ) → Ω → ℝ := fun h q ω =>
    ({ω | mk h q ω} : Set Ω).indicator (fun _ => 2 * A') ω with hX
  have hloc' (h : ℕ) (hh : h ≤ k) (q : Fin d → ℤ) (hq : q ∈ mom7Region rec h) :
      ∃ g : Ω → ℝ, Measurable[fieldSigma a bs (m h)
        (cube ((3 : ℝ) ^ m h • latticePoint q) (65 * (3 : ℝ) ^ m h))] g ∧ X h q =ᵐ[P] g := by
    obtain ⟨E, hE, he⟩ := hloc h hh q hq
    exact ⟨E.indicator fun _ => 2 * A', measurable_const.indicator hE,
      indicator_ae_eq_of_ae_eq_set he⟩
  have hXm (h : ℕ) (hh : h ≤ k) (q : Fin d → ℤ) (hq : q ∈ mom7Region rec h) :
      AEMeasurable (X h q) P := by
    obtain ⟨g, hg, he⟩ := hloc' h hh q hq
    exact ⟨g, hg.mono (Foundations.fieldSigma_le henv _ _) le_rfl, he⟩
  have hlevel (h : ℕ) (hh : h ≤ k) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ q ∈ mom7Region rec h, X h q ω) / θ h)) ∂P ≤
        ENNReal.ofReal (Real.exp
          ((((mom7Cubes rec (h + 1)).card : ℝ) / 10 ^ 3) / θ h)) := by
    set r : ℝ := (3 : ℝ) ^ m h with hr
    have hr0 : 0 < r := lt_trans one_pos (hr1 h hh)
    set w : ℝ := θ h / 67 ^ d with hw
    have hw0 : 0 < w := div_pos (hθ0 h hh) (by positivity)
    set β : ℝ := r ^ (-(3 * p * δ / 8)) with hβ
    have hexp (q : Fin d → ℤ) (hq : q ∈ mom7Region rec h) :
        ∫⁻ ω, ENNReal.ofReal (Real.exp (X h q ω / w)) ∂P ≤ ENNReal.ofReal (Real.exp β) := by
      have hB : NullMeasurableSet {ω | mk h q ω} P := by
        obtain ⟨E, hE, he⟩ := hloc h hh q hq
        exact (Foundations.fieldSigma_le henv _ _ _ hE).nullMeasurableSet.congr he.symm
      have h1 := mom7_lintegral_exp_mark (P := P) hB (2 * A' / w)
        (Real.rpow_nonneg hr0.le _) (hmark h hh q hq)
      have h2 (ω : Ω) : X h q ω / w =
          ({ω | mk h q ω} : Set Ω).indicator (fun _ => 2 * A' / w) ω := by
        simp only [hX, Set.indicator_apply]
        split <;> simp
      simp_rw [h2]
      refine h1.trans (le_of_eq ?_)
      have hκ : 2 * A' / w = Real.log r * (p * δ / 8) := by
        have h1 := (hlog h hh).ne'
        rw [← hr] at h1
        have := hp.ne'
        have := hδ.ne'
        have := hA.ne'
        have h67 : (67 : ℝ) ^ d ≠ 0 := by positivity
        simp only [hw, hθdef, ← hr]
        field_simp
        ring
      rw [hκ, ← Real.rpow_def_of_pos hr0, ← Real.rpow_add hr0, hβ]
      congr 3
      ring
    have key := mom7_block_lists (P := P) henv hscale (m h) (N := 67) (s₀ := 65) (by norm_num)
      (mom7Region rec h) (X h) hw0 (hloc' h hh) hexp
    have hW : ((67 : ℕ) : ℝ) ^ d * w = θ h := by
      rw [hw, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
    rw [hW] at key
    refine key.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (div_le_div_of_nonneg_right ?_ (hθ0 h hh).le)))
    have hw1 : w ≤ 1 := by
      have h1 : θ h ≤ 1 / 4 := le_trans (single_le_sum (f := θ)
        (fun i hi => (hθ0 i (hle i hi)).le) (mem_range.2 (Nat.lt_succ_of_le hh))) hθ
      refine (div_le_self (hθ0 h hh).le (one_le_pow₀ (by norm_num))).trans ?_
      linarith only [h1]
    have hβ0 : 0 ≤ β := Real.rpow_nonneg hr0.le _
    have hcard : ((mom7Region rec h).card : ℝ) ≤
        (4 * (ℓ h : ℝ) + 2) ^ d * (mom7Cubes rec (h + 1)).card := by
      exact_mod_cast mom7_card_region_le rec h (hℓ h hh)
    have h1 := mul_le_mul_of_nonneg_right hcard hβ0
    have h2 := mul_le_mul_of_nonneg_right (hregion h hh)
      (Nat.cast_nonneg (α := ℝ) (mom7Cubes rec (h + 1)).card)
    rw [← hr, ← hβ] at h2
    have h3 : w * β * (mom7Region rec h).card ≤ β * (mom7Region rec h).card := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hβ0 (Nat.cast_nonneg _)) hw1
    linarith only [h1, h2, h3]
  have h := mom7_block_sum (P := P) (range (k + 1)) nonempty_range_add_one
    (fun h ω => ∑ q ∈ mom7Region rec h, X h q ω) θ
    (fun h => ((mom7Cubes rec (h + 1)).card : ℝ) / 10 ^ 3)
    (fun h hh => Finset.aemeasurable_fun_sum _ fun q hq => hXm h (hle h hh) q hq)
    (fun h hh => hθ0 h (hle h hh)) (fun h hh => hlevel h (hle h hh))
  have hS (ω : Ω) : ∑ h ∈ range (k + 1), ∑ q ∈ mom7Region rec h, X h q ω =
      2 * A' * (mom7MarkSum rec (fun h q => mk h q ω) : ℝ) :=
    (mom7_markSum_eq rec mk (2 * A') ω).symm
  simp only [hS] at h
  refine ⟨_, sum_pos (fun h hh => hθ0 h (hle h hh)) nonempty_range_add_one, hθ, h, ?_⟩
  refine (Finset.aemeasurable_fun_sum (range (k + 1)) fun h hh =>
    Finset.aemeasurable_fun_sum _ fun q hq => hXm h (hle h hh) q hq).congr ?_
  exact Filter.Eventually.of_forall hS

/-- `Φ` as the sum of its drift summands. -/
@[expose] noncomputable def mom7PhiOf (rec : Mom7Record L k T)
    (D : ℕ → (Fin d → ℤ) → Ω → ℝ) (Droot : ℕ → Ω → ℝ) (Dbase : (Fin d → ℤ) → Ω → ℝ)
    (ω : Ω) : ℝ :=
  (∑ i ∈ Icc 1 k, ∑ U ∈ mom7Cubes rec i, D i U ω) +
    (∑ j ∈ Icc k (k + 4), Droot j ω) + ∑ u ∈ mom7Cubes rec 0, Dbase u ω

/-- **The drift** (Section 14). The summands of level `0 ≤ i < I` are split into `6^d`
lists, each of weight `4Υσ_i`; each of the five root summands is a list of weight `4Υσ_I`. -/
theorem mom7_block_drift [IsProbabilityMeasure P]
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} {lam η α : ℝ}
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs)
    (rec : Mom7Record L k T) (m : ℕ → ℕ)
    (E : ℕ → (Fin d → ℤ) → Ω → ℝ) (Droot : ℕ → Ω → ℝ) (σ : ℕ → ℝ) {p : ℝ} (hp : 0 < p)
    (hσ : ∀ i ≤ k + 1, 0 < σ i) (hsmall : ∀ i ≤ k + 1, 6 * p * σ i ≤ 1 / 10 ^ 3)
    (hE : ∀ i ≤ k, ∀ U ∈ mom7Cubes rec i,
      (∃ g : Ω → ℝ, Measurable[fieldSigma a bs (m i)
        (cube ((3 : ℝ) ^ m i • latticePoint U) (4 * (3 : ℝ) ^ m i))] g ∧ E i U =ᵐ[P] g) ∧
        IsBigOGammaOne P (fun ω => ENNReal.ofReal (E i U ω)) (σ i))
    (hroot : ∀ j ∈ Icc k (k + 4), AEMeasurable (Droot j) P ∧
      IsBigOGammaOne P (fun ω => ENNReal.ofReal (Droot j ω)) (σ (k + 1)))
    (hW : 4 * p * ((6 : ℝ) ^ d * (∑ i ∈ range (k + 1), σ i) + 5 * σ (k + 1)) ≤ 1 / 4) :
    ∃ W : ℝ, 0 < W ∧ W ≤ 1 / 4 ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * ((∑ i ∈ range (k + 1),
        ∑ U ∈ mom7Cubes rec i, E i U ω) + ∑ j ∈ Icc k (k + 4), Droot j ω) / W)) ∂P ≤
      ENNReal.ofReal (Real.exp
        (((∑ i ∈ range (k + 1), ((mom7Cubes rec i).card : ℝ) / 10 ^ 3) + 5 / 10 ^ 3) / W)) ∧
      AEMeasurable (fun ω => 2 * p * ((∑ i ∈ range (k + 1),
        ∑ U ∈ mom7Cubes rec i, E i U ω) + ∑ j ∈ Icc k (k + 4), Droot j ω)) P := by
  have hle (i : ℕ) (hi : i ∈ range (k + 1)) : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hEm (i : ℕ) (hi : i ≤ k) (U : Fin d → ℤ) (hU : U ∈ mom7Cubes rec i) :
      AEMeasurable (E i U) P := by
    obtain ⟨g, hg, he⟩ := (hE i hi U hU).1
    exact ⟨g, hg.mono (Foundations.fieldSigma_le henv _ _) le_rfl, he⟩
  have hhalf {Y : Ω → ℝ} (hY : AEMeasurable Y P) {s : ℝ} (hs : 0 < s)
      (h : IsBigOGammaOne P (fun ω => ENNReal.ofReal (Y ω)) s) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * Y ω / (4 * p * s))) ∂P ≤
        ENNReal.ofReal (Real.exp (3 / 2)) := by
    have h1 (ω : Ω) : 2 * p * Y ω / (4 * p * s) = Y ω / (2 * s) := by
      have := hp.ne'
      have := hs.ne'
      field_simp
      ring
    simp_rw [h1]
    exact mom7_lintegral_exp_gamma hY hs h
  set w : ℕ → ℝ := fun i => 4 * p * σ i with hw
  have hw0 (i : ℕ) (hi : i ≤ k + 1) : 0 < w i := mul_pos (mul_pos (by norm_num) hp) (hσ i hi)
  -- the levels
  have hlevel (i : ℕ) (hi : i ≤ k) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ U ∈ mom7Cubes rec i, 2 * p * E i U ω) /
          ((6 : ℝ) ^ d * w i))) ∂P ≤
        ENNReal.ofReal (Real.exp
          ((((mom7Cubes rec i).card : ℝ) / 10 ^ 3) / ((6 : ℝ) ^ d * w i))) := by
    have hi1 : i ≤ k + 1 := hi.trans k.le_succ
    have h := mom7_block_lists (P := P) henv hscale (m i) (N := 6) (s₀ := 4) (by norm_num)
      (mom7Cubes rec i) (fun U ω => 2 * p * E i U ω) (hw0 i hi1) (β := 3 / 2)
      (fun U hU => by
        obtain ⟨g, hg, he⟩ := (hE i hi U hU).1
        exact ⟨fun ω => 2 * p * g ω, hg.const_mul _, he.mono fun ω h => by
          change 2 * p * E i U ω = 2 * p * g ω
          rw [h]⟩)
      (fun U hU => hhalf (hEm i hi U hU) (hσ i hi1) (hE i hi U hU).2)
    rw [Nat.cast_ofNat] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_
      (mul_nonneg (by positivity) (hw0 i hi1).le))))
    have h1 := mul_le_mul_of_nonneg_right (hsmall i hi1)
      (Nat.cast_nonneg (α := ℝ) (mom7Cubes rec i).card)
    simp only [hw]
    linarith only [h1]
  have hL := mom7_block_sum (P := P) (range (k + 1)) nonempty_range_add_one
    (fun i ω => ∑ U ∈ mom7Cubes rec i, 2 * p * E i U ω) (fun i => (6 : ℝ) ^ d * w i)
    (fun i => ((mom7Cubes rec i).card : ℝ) / 10 ^ 3)
    (fun i hi => Finset.aemeasurable_fun_sum _ fun U hU => (hEm i (hle i hi) U hU).const_mul _)
    (fun i hi => mul_pos (by positivity) (hw0 i ((hle i hi).trans k.le_succ)))
    (fun i hi => hlevel i (hle i hi))
  -- the five root summands
  have hR := mom7_block_sum (P := P) (Icc k (k + 4)) (nonempty_Icc.2 (Nat.le_add_right k 4))
    (fun j ω => 2 * p * Droot j ω) (fun _ => w (k + 1)) (fun _ => 1 / 10 ^ 3)
    (fun j hj => (hroot j hj).1.const_mul _) (fun _ _ => hw0 _ le_rfl)
    (fun j hj => by
      refine (hhalf (hroot j hj).1 (hσ _ le_rfl) (hroot j hj).2).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      rw [le_div_iff₀ (hw0 _ le_rfl)]
      have h1 := hsmall _ (le_refl (k + 1))
      simp only [hw]
      linarith only [h1])
  have hcard : (Icc k (k + 4)).card = 5 := by
    rw [Nat.card_Icc]
    omega
  set W1 : ℝ := ∑ i ∈ range (k + 1), (6 : ℝ) ^ d * w i with hW1
  set W2 : ℝ := ∑ _j ∈ Icc k (k + 4), w (k + 1) with hW2
  have hW10 : 0 < W1 := sum_pos
    (fun i hi => mul_pos (by positivity) (hw0 i ((hle i hi).trans k.le_succ)))
    nonempty_range_add_one
  have hW20 : 0 < W2 := sum_pos (fun _ _ => hw0 _ le_rfl)
    (nonempty_Icc.2 (Nat.le_add_right k 4))
  set A : Ω → ℝ := fun ω => ∑ i ∈ range (k + 1), ∑ U ∈ mom7Cubes rec i, 2 * p * E i U ω with hAd
  set B : Ω → ℝ := fun ω => ∑ j ∈ Icc k (k + 4), 2 * p * Droot j ω with hBd
  have hAm : AEMeasurable A P := Finset.aemeasurable_fun_sum _ fun i hi =>
    Finset.aemeasurable_fun_sum _ fun U hU => (hEm i (hle i hi) U hU).const_mul _
  have hBm : AEMeasurable B P :=
    Finset.aemeasurable_fun_sum _ fun j hj => (hroot j hj).1.const_mul _
  have h2 := mom7_block_sum (P := P) (univ : Finset Bool) univ_nonempty
    (fun b => cond b A B) (fun b => cond b W1 W2)
    (fun b => cond b (∑ i ∈ range (k + 1), ((mom7Cubes rec i).card : ℝ) / 10 ^ 3)
      (∑ _j ∈ Icc k (k + 4), (1 : ℝ) / 10 ^ 3))
    (fun b _ => by cases b <;> assumption)
    (fun b _ => by cases b <;> assumption)
    (fun b _ => by cases b; exacts [hR, hL])
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h2
  have hsum (ω : Ω) : A ω + B ω = 2 * p * ((∑ i ∈ range (k + 1),
      ∑ U ∈ mom7Cubes rec i, E i U ω) + ∑ j ∈ Icc k (k + 4), Droot j ω) := by
    simp only [hAd, hBd, ← mul_sum, mul_add]
  have h5 : ∑ _j ∈ Icc k (k + 4), (1 : ℝ) / 10 ^ 3 = 5 / 10 ^ 3 := by
    rw [sum_const, hcard]
    norm_num
  simp only [hsum, h5] at h2
  refine ⟨W1 + W2, add_pos hW10 hW20, ?_, h2, ?_⟩
  · have h6 : W1 = 4 * p * ((6 : ℝ) ^ d * ∑ i ∈ range (k + 1), σ i) := by
      rw [hW1, mul_sum, mul_sum]
      exact sum_congr rfl fun i _ => by simp only [hw]; ring
    have h7 : W2 = 4 * p * (5 * σ (k + 1)) := by
      rw [hW2, sum_const, hcard, nsmul_eq_mul]
      simp only [hw]
      push_cast
      ring
    rw [h6, h7, ← mul_add]
    exact hW
  · exact (hAm.add hBm).congr (Filter.Eventually.of_forall hsum)

/-- **The exponential bound** (Section 14): for a fixed record `Π`,
`E exp(2A' ∑_{h<I} B_h + 2Υ Φ) ≤ exp(10⁻² (1 + ∑_{i≤I} n_i))`.

Here `I = k + 1`, `b = k + 5`, `r_h = 3^{m h}`, `p = Υ`, `δ = δ₁`; `mk h q` is the event
`J_q = 1` for the cell `q` of level `h`; `σ i` is the `Γ₁` size of the summands of level `i`
(`σ 0` for the base summands, `σ I` for the root summands). -/
theorem mom7_exponential_bound [IsProbabilityMeasure P]
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} {lam η α : ℝ}
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs)
    (rec : Mom7Record L k T) (m : ℕ → ℕ) (mk : ℕ → (Fin d → ℤ) → Ω → Prop)
    (D : ℕ → (Fin d → ℤ) → Ω → ℝ) (Droot : ℕ → Ω → ℝ) (Dbase : (Fin d → ℤ) → Ω → ℝ)
    (σ : ℕ → ℝ) {p δ A' : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hA : 0 < A')
    -- the marks are local, and the mark bound
    (hloc : ∀ h ≤ k, ∀ q ∈ mom7Region rec h, ∃ E : Set Ω,
      MeasurableSet[fieldSigma a bs (m h)
        (cube ((3 : ℝ) ^ m h • latticePoint q) (65 * (3 : ℝ) ^ m h))] E ∧
        {ω | mk h q ω} =ᵐ[P] E)
    (hmark : ∀ h ≤ k, ∀ q ∈ mom7Region rec h,
      P {ω | mk h q ω} ≤ ENNReal.ofReal (((3 : ℝ) ^ m h) ^ (-(p * δ / 2))))
    -- the summands of `μ̄_i X_i`, `1 ≤ i < I`
    (hD : ∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i,
      (∃ g : Ω → ℝ, Measurable[fieldSigma a bs (m i)
        (cube ((3 : ℝ) ^ m i • latticePoint U) (4 * (3 : ℝ) ^ m i))] g ∧ D i U =ᵐ[P] g) ∧
        IsBigOGammaOne P (fun ω => ENNReal.ofReal (D i U ω)) (σ i))
    -- the base summands
    (hbase : ∀ u ∈ mom7Cubes rec 0,
      (∃ g : Ω → ℝ, Measurable[fieldSigma a bs (m 0)
        (cube ((3 : ℝ) ^ m 0 • latticePoint u) (4 * (3 : ℝ) ^ m 0))] g ∧ Dbase u =ᵐ[P] g) ∧
        IsBigOGammaOne P (fun ω => ENNReal.ofReal (Dbase u ω)) (σ 0))
    -- the root summands
    (hroot : ∀ j ∈ Icc k (k + 4), AEMeasurable (Droot j) P ∧
      IsBigOGammaOne P (fun ω => ENNReal.ofReal (Droot j ω)) (σ (k + 1)))
    -- the base-scale conditions and the smallness of `η`
    (hm : ∀ h ≤ k, 1 ≤ m h)
    (ℓ : ℕ → ℕ) (hℓ : ∀ h ≤ k, mom7Ratio rec (h + 1) ≤ ℓ h)
    (hregion : ∀ h ≤ k, (4 * (ℓ h : ℝ) + 2) ^ d * ((3 : ℝ) ^ m h) ^ (-(3 * p * δ / 8)) ≤
      1 / 10 ^ 3)
    (hθ : ∑ h ∈ range (k + 1), 16 * 67 ^ d * A' / (p * δ * Real.log ((3 : ℝ) ^ m h)) ≤
      1 / 4)
    (hσ : ∀ i ≤ k + 1, 0 < σ i) (hsmall : ∀ i ≤ k + 1, 6 * p * σ i ≤ 1 / 10 ^ 3)
    (hW : 4 * p * ((6 : ℝ) ^ d * (∑ i ∈ range (k + 1), σ i) + 5 * σ (k + 1)) ≤ 1 / 4) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      (2 * A' * (mom7MarkSum rec (fun h q => mk h q ω) : ℝ) +
        2 * p * mom7PhiOf rec D Droot Dbase ω)) ∂P ≤
      ENNReal.ofReal (Real.exp ((1 + (mom7Count rec : ℝ)) / 100)) := by
  obtain ⟨W1, h10, h11, h1, h1m⟩ := mom7_block_marks (P := P) henv hscale rec m mk hp hδ hA
    hloc hmark hm ℓ hℓ hregion hθ
  set E : ℕ → (Fin d → ℤ) → Ω → ℝ := fun i U => if i = 0 then Dbase U else D i U with hEd
  have hE : ∀ i ≤ k, ∀ U ∈ mom7Cubes rec i,
      (∃ g : Ω → ℝ, Measurable[fieldSigma a bs (m i)
        (cube ((3 : ℝ) ^ m i • latticePoint U) (4 * (3 : ℝ) ^ m i))] g ∧ E i U =ᵐ[P] g) ∧
        IsBigOGammaOne P (fun ω => ENNReal.ofReal (E i U ω)) (σ i) := by
    intro i hi U hU
    rcases eq_or_ne i 0 with rfl | h0
    · simp only [hEd, ite_true]
      exact hbase U hU
    · simp only [hEd, ite_eq_right h0]
      exact hD i (Nat.one_le_iff_ne_zero.2 h0) hi U hU
  obtain ⟨W2, h20, h21, h2, h2m⟩ := mom7_block_drift (P := P) henv hscale rec m E Droot σ hp
    hσ hsmall hE hroot hW
  have hPhi (ω : Ω) : (∑ i ∈ range (k + 1), ∑ U ∈ mom7Cubes rec i, E i U ω) +
      ∑ j ∈ Icc k (k + 4), Droot j ω = mom7PhiOf rec D Droot Dbase ω := by
    have hsplit : ∑ i ∈ range (k + 1), ∑ U ∈ mom7Cubes rec i, E i U ω =
        (∑ i ∈ Icc 1 k, ∑ U ∈ mom7Cubes rec i, D i U ω) +
          ∑ u ∈ mom7Cubes rec 0, Dbase u ω := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos k), add_comm]
      congr 1
      refine sum_congr (Finset.Ico_add_one_right_eq_Icc 1 k) fun i hi => ?_
      have h0 : i ≠ 0 := Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hi).1
      simp only [hEd, ite_eq_right h0]
    rw [hsplit, mom7PhiOf]
    ring
  simp only [hPhi] at h2 h2m
  set A : Ω → ℝ := fun ω => 2 * A' * (mom7MarkSum rec (fun h q => mk h q ω) : ℝ) with hAd
  set B : Ω → ℝ := fun ω => 2 * p * mom7PhiOf rec D Droot Dbase ω with hBd
  set c1 : ℝ := ∑ h ∈ range (k + 1), ((mom7Cubes rec (h + 1)).card : ℝ) / 10 ^ 3 with hc1
  set c2 : ℝ := (∑ i ∈ range (k + 1), ((mom7Cubes rec i).card : ℝ) / 10 ^ 3) + 5 / 10 ^ 3
    with hc2
  have h3 := mom7_block_sum (P := P) (univ : Finset Bool) univ_nonempty
    (fun b => cond b A B) (fun b => cond b W1 W2) (fun b => cond b c1 c2)
    (fun b _ => by cases b <;> assumption)
    (fun b _ => by cases b <;> assumption)
    (fun b _ => by cases b; exacts [h2, h1])
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h3
  have h4 := mom7_block_final (P := P) (S := fun ω => A ω + B ω) (h1m.add h2m)
    (add_pos h10 h20) (by linarith only [h11, h21]) h3
  refine h4.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hn1 : c1 ≤ (mom7Count rec : ℝ) / 10 ^ 3 := by
    rw [hc1, ← sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : ∑ h ∈ range (k + 1), (mom7Cubes rec (h + 1)).card ≤ mom7Count rec := by
      rw [mom7Count, sum_range_succ' (fun i => (mom7Cubes rec i).card) (k + 1)]
      exact Nat.le_add_right _ _
    exact_mod_cast this
  have hn2 : c2 ≤ (mom7Count rec : ℝ) / 10 ^ 3 + 5 / 10 ^ 3 := by
    rw [hc2, ← sum_div]
    refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl
    have : ∑ i ∈ range (k + 1), (mom7Cubes rec i).card ≤ mom7Count rec := by
      rw [mom7Count, sum_range_succ (fun i => (mom7Cubes rec i).card) (k + 1)]
      exact Nat.le_add_right _ _
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ mom7Count rec := Nat.cast_nonneg _
  linarith only [hn1, hn2, h0]

end IsotropicDrift.Moments7

end
