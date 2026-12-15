/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.Records
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import IsotropicDrift.Foundations.MomentComb.Record
import IsotropicDrift.Foundations.MomentComb.WalkCount
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The marked cells of a record and the weight of the realized record (Section 14)

For a marking `mk h q` of the cells of level `h`, `B_h` is the number of marked cells of level `h`
meeting `⋃_{U ∈ 𝒬_{h+1}} 4U`, and `m(U)` the number of marked cells of level `i - 1` meeting
`4U`. A cell with index `q` meets `4U` exactly when `|q - a|_∞ ≤ 2 ℓ`, for the centre `a` and the
ratio `ℓ` of `U`.

`mom7_nu_log_le` is e.mom.nu for a record with the visit count of e.mom.count as a hypothesis and
the charging of the paper as hypotheses: every nonempty leg of a sparse cube below the top has a
starting occurrence (`x_A`, `p_obs`, or an extreme of a dense cube of a higher level below the
top), and a starting occurrence is charged at most one leg per level.
-/

public section

open Finset
open scoped ENNReal

namespace IsotropicDrift.Moments7

variable {d : ℕ} {L : ℕ → ℕ} {k : ℕ} {T : Finset ((Fin d → ℤ) × ℕ)}

/-- The indices of the cells meeting `4U`, for the centre `a` and ratio `ℓ` of `U`. -/
@[expose] def mom7Window (a : Fin d → ℤ) (ℓ : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc (a j - 2 * (ℓ : ℤ)) (a j + 2 * (ℓ : ℤ))

/-- Membership in the window. -/
theorem mom7_mem_window {a q : Fin d → ℤ} {ℓ : ℕ} :
    q ∈ mom7Window a ℓ ↔ ∀ j, |q j - a j| ≤ 2 * (ℓ : ℤ) := by
  rw [mom7Window, Fintype.mem_piFinset]
  refine forall_congr' fun j => ?_
  rw [Finset.mem_Icc, abs_le]
  omega

/-- A window has at most `(4ℓ+2)^d` cells. -/
theorem mom7_card_window_le (a : Fin d → ℤ) (ℓ : ℕ) :
    (mom7Window a ℓ).card ≤ (4 * ℓ + 2) ^ d := by
  rw [mom7Window, Fintype.card_piFinset]
  refine (prod_le_prod (g := fun _ => 4 * ℓ + 2) fun j _ => ?_).trans_eq ?_
  · rw [Int.card_Icc]
    omega
  · rw [prod_const, card_univ, Fintype.card_fin]

/-- The set `ℛ_h` of cells of level `h` meeting `⋃_{U ∈ 𝒬_{h+1}} 4U`. -/
@[expose] def mom7Region (rec : Mom7Record L k T) (h : ℕ) : Finset (Fin d → ℤ) :=
  (mom7Cubes rec (h + 1)).biUnion fun U =>
    mom7Window (mom7CubeCenter rec (h + 1) U) (mom7Ratio rec (h + 1))

open scoped Classical in
/-- The marked cells of level `h` meeting `⋃_{U ∈ 𝒬_{h+1}} 4U`; its cardinality is `B_h`. -/
@[expose] noncomputable def mom7Marks (rec : Mom7Record L k T) (mk : ℕ → (Fin d → ℤ) → Prop)
    (h : ℕ) : Finset (Fin d → ℤ) :=
  (mom7Region rec h).filter (mk h)

/-- `∑_{h<I} B_h`. -/
@[expose] noncomputable def mom7MarkSum (rec : Mom7Record L k T)
    (mk : ℕ → (Fin d → ℤ) → Prop) : ℕ :=
  ∑ h ∈ range (k + 1), (mom7Marks rec mk h).card

open scoped Classical in
/-- `m(U)`: the number of marked cells of level `i - 1` meeting `4U`, `U ∈ 𝒬_i`. -/
@[expose] noncomputable def mom7CubeMarks (rec : Mom7Record L k T)
    (mk : ℕ → (Fin d → ℤ) → Prop) (i : ℕ) (U : Fin d → ℤ) : ℕ :=
  ((mom7Window (mom7CubeCenter rec i U) (mom7Ratio rec i)).filter (mk (i - 1))).card

/-- `|ℛ_h| ≤ (4ℓ+2)^d n_{h+1}` when the ratios of level `h + 1` are at most `ℓ`. -/
theorem mom7_card_region_le (rec : Mom7Record L k T) (h : ℕ) {ℓ : ℕ}
    (hℓ : mom7Ratio rec (h + 1) ≤ ℓ) :
    (mom7Region rec h).card ≤ (4 * ℓ + 2) ^ d * (mom7Cubes rec (h + 1)).card := by
  refine card_biUnion_le.trans ?_
  rw [mul_comm]
  refine (sum_le_card_nsmul _ _ ((4 * ℓ + 2) ^ d) fun U _ => ?_).trans_eq (by rw [smul_eq_mul])
  exact (mom7_card_window_le _ _).trans (Nat.pow_le_pow_left (by omega) d)

/-- A cell of level `h` meets `4U` for at most `5^d` cubes of level `h + 1`:
`∑_{U ∈ 𝒬_{h+1}} m(U) ≤ 5^d B_h`. -/
theorem mom7_sum_cubeMarks_le (rec : Mom7Record L k T) (mk : ℕ → (Fin d → ℤ) → Prop)
    (hL : ∀ j < k, 1 ≤ L j) {h : ℕ} (hh : h ≤ k) :
    ∑ U ∈ mom7Cubes rec (h + 1), mom7CubeMarks rec mk (h + 1) U ≤
      5 ^ d * (mom7Marks rec mk h).card := by
  classical
  let M (U : Fin d → ℤ) : Finset (Fin d → ℤ) :=
    (mom7Window (mom7CubeCenter rec (h + 1) U) (mom7Ratio rec (h + 1))).filter (mk h)
  have hsub : ∀ U ∈ mom7Cubes rec (h + 1), M U ⊆ mom7Marks rec mk h := by
    intro U hU q hq
    rw [mom7Marks, mem_filter, mom7Region, mem_biUnion]
    exact ⟨⟨U, hU, (mem_filter.1 hq).1⟩, (mem_filter.1 hq).2⟩
  have hinc : ∀ q ∈ mom7Marks rec mk h,
      ((mom7Cubes rec (h + 1)).filter fun U => q ∈ M U).card ≤ 5 ^ d := by
    intro q _
    rcases eq_or_lt_of_le hh with rfl | hlt
    · refine (card_filter_le _ _).trans ?_
      rw [mom7_cubes_top, card_singleton]
      exact Nat.one_le_pow _ _ (by norm_num)
    · refine Foundations.MomentComb.card_windows_meeting_cell_le (hL h hlt) q _ fun u hu j => ?_
      have hq := mom7_mem_window.1 (mem_filter.1 (mem_filter.1 hu).2).1 j
      have h1 : h + 1 ≠ k + 1 := by omega
      simp only [mom7CubeCenter, mom7Ratio, ite_eq_right h1, Nat.add_sub_cancel] at hq
      exact_mod_cast hq
  have heq : ∑ U ∈ mom7Cubes rec (h + 1), mom7CubeMarks rec mk (h + 1) U =
      ∑ U ∈ mom7Cubes rec (h + 1), (M U).card :=
    sum_congr rfl fun U _ => by simp only [mom7CubeMarks, Nat.add_sub_cancel, M]
  have hswap : ∑ U ∈ mom7Cubes rec (h + 1), (M U).card =
      ∑ q ∈ mom7Marks rec mk h, ((mom7Cubes rec (h + 1)).filter fun U => q ∈ M U).card := by
    have h1 : ∀ U ∈ mom7Cubes rec (h + 1), (M U).card =
        ∑ q ∈ mom7Marks rec mk h, if q ∈ M U then 1 else 0 := by
      intro U hU
      rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.2 (hsub U hU)]
    rw [sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun q _ => by rw [sum_boole, Nat.cast_id]
  rw [heq, hswap, mul_comm]
  exact (sum_le_card_nsmul _ _ (5 ^ d) hinc).trans_eq (by rw [smul_eq_mul])

/-- The constant `C₁ = 700 d^{3/2} 5^d` of e.mom.count. -/
@[expose] noncomputable def mom7C1 (d : ℕ) : ℝ := 700 * (d : ℝ) ^ (3 / 2 : ℝ) * 5 ^ d

/-- The constant `c₁ = d log 3 C₁ + 5^d` of e.mom.nu. -/
@[expose] noncomputable def mom7c1 (d : ℕ) : ℝ := (d : ℝ) * Real.log 3 * mom7C1 d + 5 ^ d

/-- `C₁` is nonnegative. -/
theorem mom7_C1_nonneg (d : ℕ) : 0 ≤ mom7C1 d := by
  unfold mom7C1
  positivity

/-- `c₁` is nonnegative. -/
theorem mom7_c1_nonneg (d : ℕ) : 0 ≤ mom7c1 d := by
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have := mom7_C1_nonneg d
  unfold mom7c1
  positivity

/-- The telescoping sum of the first-cell costs of the levels `1, …, n`. -/
private theorem mom7_sum_log_ratio (L : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (n : ℕ)
    (hL : ∀ j < n, 1 ≤ L j) (hrL : ∀ j < n, (L j : ℝ) * r j = r (j + 1)) :
    ∑ i ∈ Icc 1 n, Real.log (3 * (L (i - 1) : ℝ)) =
      n * Real.log 3 + Real.log (r n) - Real.log (r 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.le_add_left 1 n),
      ih (fun j hj => hL j (hj.trans n.lt_succ_self))
        (fun j hj => hrL j (hj.trans n.lt_succ_self)), Nat.add_sub_cancel]
    have h0 : (0 : ℝ) < L n := by exact_mod_cast hL n n.lt_succ_self
    rw [Real.log_mul (by norm_num) h0.ne', ← hrL n n.lt_succ_self,
      Real.log_mul h0.ne' (hr n).ne']
    push_cast
    ring

/-- **e.mom.nu** (Section 14) for a record with the visit count of e.mom.count
(`hvisits`) and the charging of the paper (`hstart`, `hinj`, `hdense`). Here `r i = r_i`,
`L i = r_{i+1}/r_i` below `I - 1 = k`, `R = r_b`, and `hscale` is the base-scale inequality used
for the dense cubes. `start i U a` is the starting occurrence of the leg `a` of the sparse cube
`U` of level `i`: `inl o` for `x_A` or `p_obs`, and `inr (i', V, e)` for the extreme `e` of the
dense cube `V` of level `i'`. -/
theorem mom7_nu_log_le (rec : Mom7Record L k T) (mk : ℕ → (Fin d → ℤ) → Prop)
    (r : ℕ → ℝ) (R : ℝ) (hr : ∀ i, 0 < r i) (hr0 : 1 ≤ r 0)
    (hL : ∀ j < k, 1 ≤ L j) (hrL : ∀ j < k, (L j : ℝ) * r j = r (j + 1))
    (hR : 1 ≤ R) (hlevel : ((k + 1 : ℕ) : ℝ) ≤ Real.log R)
    (htop : (2 * (rec.1.1.2 : ℝ) + 1) * r k ≤ R)
    (hscale : ∀ i, 1 ≤ i → i ≤ k →
      2 * (d : ℝ) * Real.log (3 * (L (i - 1) : ℝ)) +
        2 * d * (Real.log (r (i - 1)) + 2 * i) ≤ (L (i - 1) : ℝ) / (100 * Real.sqrt d))
    (dense : ℕ → (Fin d → ℤ) → Prop)
    (start : ℕ → (Fin d → ℤ) → Fin 2 → Fin 2 ⊕ (ℕ × (Fin d → ℤ) × Fin 2))
    (hstart : ∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i, ∀ a, mom7Leg rec i U a ≠ none →
      ¬ dense i U → ∀ i' V e, start i U a = Sum.inr (i', V, e) →
        i < i' ∧ i' ≤ k ∧ V ∈ mom7Cubes rec i' ∧ dense i' V)
    (hinj : ∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i, ∀ U' ∈ mom7Cubes rec i, ∀ a a',
      mom7Leg rec i U a ≠ none → mom7Leg rec i U' a' ≠ none → ¬ dense i U → ¬ dense i U' →
        start i U a = start i U' a' → U = U' ∧ a = a')
    (hdense : ∀ i, 1 ≤ i → i ≤ k → ∀ V ∈ mom7Cubes rec i, dense i V →
      (L (i - 1) : ℝ) / (100 * Real.sqrt d) < mom7CubeMarks rec mk i V)
    (hvisits : (mom7LegTotal rec : ℝ) ≤
      2 * ((k + 1 : ℕ) : ℝ) + mom7C1 d * mom7MarkSum rec mk) :
    -Real.log (mom7Nu rec) ≤ 2 * Real.log 2 * mom7Count rec +
      mom7c1 d * mom7MarkSum rec mk + 11 * d * Real.log (3 * R) := by
  classical
  set Q : Finset (Σ _ : ℕ, Fin d → ℤ) := (Icc 1 (k + 1)).sigma (mom7Cubes rec) with hQ
  set len : (Σ _ : ℕ, Fin d → ℤ) → Fin 2 → ℕ :=
    fun u a => mom7LegLength (mom7Leg rec u.1 u.2 a) with hlen
  set Lq : (Σ _ : ℕ, Fin d → ℤ) → ℝ := fun u => (mom7Ratio rec u.1 : ℝ) with hLq
  set c : ℕ → ℝ := fun i => d * Real.log (3 * (L (i - 1) : ℝ)) with hc
  set Dset : Finset (Σ _ : ℕ, Fin d → ℤ) :=
    (Icc 1 k).sigma fun i => (mom7Cubes rec i).filter (dense i) with hDset
  have hc0 (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ k) : 0 ≤ c i := by
    have : (1 : ℝ) ≤ L (i - 1) := by exact_mod_cast hL (i - 1) (by omega)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith only [this]))
  -- the costs of the dense legs
  have hD : ∑ i ∈ Icc 1 k, ∑ U ∈ mom7Cubes rec i, ∑ _a : Fin 2,
      (if dense i U then c i else 0) = ∑ x ∈ Dset, 2 * c x.1 := by
    rw [hDset, sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun U _ => ?_
    split <;> simp
  -- the costs of the sparse legs, injected into the starting occurrences
  set P : Finset (Σ _ : ℕ, (Fin d → ℤ) × Fin 2) :=
    ((Icc 1 k).sigma fun i => mom7Cubes rec i ×ˢ univ).filter
      (fun p => mom7Leg rec p.1 p.2.1 p.2.2 ≠ none ∧ ¬ dense p.1 p.2.1) with hP
  let ψ : (Σ _ : ℕ, (Fin d → ℤ) × Fin 2) →
      (Fin 2 × ℕ) ⊕ (Σ _ : (Σ _ : ℕ, Fin d → ℤ), Fin 2 × ℕ) := fun p =>
    Sum.elim (fun o => Sum.inl (o, p.1))
      (fun x => Sum.inr ⟨⟨x.1, x.2.1⟩, (x.2.2, p.1)⟩) (start p.1 p.2.1 p.2.2)
  let g : (Fin 2 × ℕ) ⊕ (Σ _ : (Σ _ : ℕ, Fin d → ℤ), Fin 2 × ℕ) → ℝ :=
    Sum.elim (fun y => c y.2) (fun y => c y.2.2)
  set Tg := ((univ : Finset (Fin 2)) ×ˢ Icc 1 k).disjSum
    (Dset.sigma fun x => (univ : Finset (Fin 2)) ×ˢ Icc 1 (x.1 - 1)) with hTg
  have hgψ (p : Σ _ : ℕ, (Fin d → ℤ) × Fin 2) : g (ψ p) = c p.1 := by
    dsimp only [g, ψ]
    cases start p.1 p.2.1 p.2.2 <;> rfl
  have hψinj : Set.InjOn ψ P := by
    intro p hp p' hp' he
    obtain ⟨hpm, hpn, hps⟩ := mem_filter.1 hp
    obtain ⟨hpm', hpn', hps'⟩ := mem_filter.1 hp'
    obtain ⟨i, U, a⟩ := p
    obtain ⟨i', U', a'⟩ := p'
    have key : i = i' ∧ start i U a = start i' U' a' := by
      dsimp only [ψ] at he
      rcases h1 : start i U a with o | ⟨x1, x2, x3⟩ <;>
        rcases h2 : start i' U' a' with o' | ⟨y1, y2, y3⟩ <;>
        rw [h1, h2] at he <;> simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
        exact ⟨rfl, rfl⟩
      · obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj he)
        obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1 h3 |>.imp id eq_of_heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h4)
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hs⟩ := key
    obtain ⟨hi, hU⟩ := mem_sigma.1 hpm
    obtain ⟨_, hU'⟩ := mem_sigma.1 hpm'
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    obtain ⟨rfl, rfl⟩ := hinj i h1 h2 U (mem_product.1 hU).1 U' (mem_product.1 hU').1 a a'
      hpn hpn' hps hps' hs
    rfl
  have hψT : P.image ψ ⊆ Tg := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    obtain ⟨hpm, hpn, hps⟩ := mem_filter.1 hp
    obtain ⟨hi, hU⟩ := mem_sigma.1 hpm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    dsimp only [ψ]
    rcases h : start p.1 p.2.1 p.2.2 with o | ⟨i', V, e⟩
    · exact inl_mem_disjSum.2 (mem_product.2 ⟨mem_univ _, hi⟩)
    · obtain ⟨h3, h4, h5, h6⟩ :=
        hstart p.1 h1 h2 p.2.1 (mem_product.1 hU).1 p.2.2 hpn hps i' V e h
      refine inr_mem_disjSum.2 (mem_sigma.2 ⟨mem_sigma.2
        ⟨Finset.mem_Icc.2 ⟨show 1 ≤ i' by omega, h4⟩, mem_filter.2 ⟨h5, h6⟩⟩,
        mem_product.2 ⟨mem_univ _, Finset.mem_Icc.2 ⟨h1, show p.1 ≤ i' - 1 by omega⟩⟩⟩)
  have hg0 : ∀ y ∈ Tg, 0 ≤ g y := by
    rintro (y | y) hy
    · obtain ⟨_, h⟩ := mem_product.1 (inl_mem_disjSum.1 hy)
      exact hc0 _ (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    · obtain ⟨hx, h⟩ := mem_sigma.1 (inr_mem_disjSum.1 hy)
      obtain ⟨_, h'⟩ := mem_product.1 h
      have hx' := (Finset.mem_Icc.1 (mem_sigma.1 hx).1).2
      have h'' := Finset.mem_Icc.1 h'
      exact hc0 _ h''.1 (show y.2.2 ≤ k by omega)
  have hS : ∑ p ∈ P, c p.1 ≤ 2 * ∑ i ∈ Icc 1 k, c i +
      ∑ x ∈ Dset, 2 * ∑ i ∈ Icc 1 (x.1 - 1), c i := by
    calc ∑ p ∈ P, c p.1 = ∑ y ∈ P.image ψ, g y := by
          rw [sum_image hψinj]
          exact sum_congr rfl fun p _ => (hgψ p).symm
      _ ≤ ∑ y ∈ Tg, g y := sum_le_sum_of_subset_of_nonneg hψT fun y hy _ => hg0 y hy
      _ = _ := by
          rw [hTg, sum_disjSum, sum_sigma]
          simp only [g, Sum.elim_inl, Sum.elim_inr, sum_product, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  -- all legs below the top
  have hlow : ∑ i ∈ Icc 1 k, ∑ U ∈ mom7Cubes rec i, ∑ a : Fin 2,
      (if mom7LegLength (mom7Leg rec i U a) = 0 then 0
        else (d : ℝ) * Real.log (3 * (mom7Ratio rec i : ℝ))) ≤
      (∑ x ∈ Dset, 2 * c x.1) + ∑ p ∈ P, c p.1 := by
    have hPsum : ∑ p ∈ P, c p.1 = ∑ i ∈ Icc 1 k, ∑ U ∈ mom7Cubes rec i, ∑ a : Fin 2,
        (if mom7Leg rec i U a ≠ none ∧ ¬ dense i U then c i else 0) := by
      rw [hP, sum_filter, sum_sigma]
      exact sum_congr rfl fun i _ => sum_product _ _ _
    rw [← hD, hPsum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    rw [← sum_add_distrib]
    refine sum_le_sum fun U _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have hik : i ≠ k + 1 := by omega
    have hcost : (d : ℝ) * Real.log (3 * (mom7Ratio rec i : ℝ)) = c i := by
      simp only [hc, mom7Ratio, ite_eq_right hik]
    rw [hcost]
    have h0 := hc0 i h1 h2
    cases hl : mom7Leg rec i U a with
    | none =>
      simp only [mom7LegLength, ite_true, ne_eq, not_true_eq_false, false_and, ite_false,
        add_zero]
      split
      · exact h0
      · exact le_rfl
    | some q =>
      simp only [mom7LegLength, Nat.add_one_ne_zero, ite_false, ne_eq, reduceCtorEq,
        not_false_eq_true, true_and, ite_not]
      split <;> simp
  -- the dense cubes
  have hdc : ∀ x ∈ Dset, 2 * c x.1 + 2 * ∑ i ∈ Icc 1 (x.1 - 1), c i ≤
      mom7CubeMarks rec mk x.1 x.2 := by
    intro x hx
    obtain ⟨hi, hV⟩ := mem_sigma.1 hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    obtain ⟨hV1, hV2⟩ := mem_filter.1 hV
    have htel := mom7_sum_log_ratio L r hr (x.1 - 1) (fun j hj => hL j (by omega))
      (fun j hj => hrL j (by omega))
    have hsum : ∑ i ∈ Icc 1 (x.1 - 1), c i =
        d * (((x.1 - 1 : ℕ) : ℝ) * Real.log 3 + Real.log (r (x.1 - 1)) - Real.log (r 0)) := by
      rw [← htel, mul_sum]
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith only [this]
    have h0 : 0 ≤ Real.log (r 0) := Real.log_nonneg hr0
    have hn : ((x.1 - 1 : ℕ) : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have hb : ((x.1 - 1 : ℕ) : ℝ) * Real.log 3 + Real.log (r (x.1 - 1)) - Real.log (r 0) ≤
        Real.log (r (x.1 - 1)) + 2 * x.1 := by
      have h4 := mul_le_mul hn h3 (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      linarith only [h4, h0]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hb' := mul_le_mul_of_nonneg_left hb hd0
    have hs := hscale x.1 h1 h2
    have hm := hdense x.1 h1 h2 x.2 hV1 hV2
    rw [hsum]
    simp only [hc]
    linarith only [hb', hs, hm]
  have hDm : ∑ x ∈ Dset, (mom7CubeMarks rec mk x.1 x.2 : ℝ) ≤
      5 ^ d * mom7MarkSum rec mk := by
    have h : ∑ x ∈ Dset, mom7CubeMarks rec mk x.1 x.2 ≤ 5 ^ d * mom7MarkSum rec mk := by
      rw [hDset, sum_sigma, mom7MarkSum]
      have h1 : ∑ i ∈ Icc 1 k, ∑ U ∈ (mom7Cubes rec i).filter (dense i),
          mom7CubeMarks rec mk i U ≤ ∑ h ∈ range k, 5 ^ d * (mom7Marks rec mk h).card := by
        have h2 : ∑ h ∈ range k, 5 ^ d * (mom7Marks rec mk h).card =
            ∑ i ∈ Icc 1 k, 5 ^ d * (mom7Marks rec mk (i - 1)).card := by
          rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
          simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
        rw [h2]
        refine sum_le_sum fun i hi => ?_
        obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hi
        have h5 := mom7_sum_cubeMarks_le rec mk hL (h := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at h5
        exact (sum_le_sum_of_subset (filter_subset _ _)).trans h5
      rw [← mul_sum] at h1
      refine h1.trans (Nat.mul_le_mul_left _ ?_)
      exact sum_le_sum_of_subset (range_subset_range.2 k.le_succ)
    exact_mod_cast h
  -- the top cube
  have htopc : ∑ U ∈ mom7Cubes rec (k + 1), ∑ a : Fin 2,
      (if mom7LegLength (mom7Leg rec (k + 1) U a) = 0 then 0
        else (d : ℝ) * Real.log (3 * (mom7Ratio rec (k + 1) : ℝ))) ≤
      2 * (d * Real.log (3 * (2 * (rec.1.1.2 : ℝ) + 1))) := by
    have hratio : (mom7Ratio rec (k + 1) : ℝ) = 2 * (rec.1.1.2 : ℝ) + 1 := by
      simp [mom7Ratio]
    have hM : (0 : ℝ) ≤ rec.1.1.2 := Nat.cast_nonneg _
    have h0 : 0 ≤ (d : ℝ) * Real.log (3 * (2 * (rec.1.1.2 : ℝ) + 1)) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith only [hM]))
    rw [mom7_cubes_top, sum_singleton, hratio]
    refine (sum_le_card_nsmul _ _ (d * Real.log (3 * (2 * (rec.1.1.2 : ℝ) + 1)))
      fun a _ => ?_).trans_eq (by simp)
    split
    · exact h0
    · exact le_rfl
  have hcharge : (∑ u ∈ Q, ∑ a, if len u a = 0 then 0 else d * Real.log (3 * Lq u)) ≤
      (4 * d * Real.log (3 * R) + 4 * d * ((k + 1 : ℕ) : ℝ)) +
        5 ^ d * mom7MarkSum rec mk := by
    rw [hQ, sum_sigma, sum_Icc_succ_top (Nat.le_add_left 1 k)]
    simp only [hlen, hLq]
    have htel := mom7_sum_log_ratio L r hr k hL hrL
    have hsum : ∑ i ∈ Icc 1 k, c i =
        d * ((k : ℝ) * Real.log 3 + Real.log (r k) - Real.log (r 0)) := by
      rw [← htel, mul_sum]
    have hDall : (∑ x ∈ Dset, 2 * c x.1) +
        ∑ x ∈ Dset, 2 * ∑ i ∈ Icc 1 (x.1 - 1), c i ≤ 5 ^ d * mom7MarkSum rec mk := by
      rw [← sum_add_distrib]
      exact (sum_le_sum hdc).trans hDm
    have hM : (0 : ℝ) ≤ rec.1.1.2 := Nat.cast_nonneg _
    have hroot : 2 * (d * Real.log (3 * (2 * (rec.1.1.2 : ℝ) + 1))) +
        2 * ∑ i ∈ Icc 1 k, c i ≤ 4 * d * Real.log (3 * R) + 4 * d * ((k + 1 : ℕ) : ℝ) := by
      have hM' : (0 : ℝ) < 2 * (rec.1.1.2 : ℝ) + 1 := by linarith only [hM]
      have h1 : Real.log (3 * (2 * (rec.1.1.2 : ℝ) + 1)) + Real.log (r k) ≤
          Real.log (3 * R) := by
        rw [← Real.log_mul (by positivity) (hr k).ne']
        refine Real.log_le_log (mul_pos (by positivity) (hr k)) ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left htop (by norm_num)
      have h0 : 0 ≤ Real.log (r 0) := Real.log_nonneg hr0
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith only [this]
      have h4 : (k : ℝ) * Real.log 3 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
        have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast k.le_succ
        have h5 := mul_le_mul this h3 (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
        linarith only [h5]
      have h6 : 0 ≤ Real.log (3 * R) := Real.log_nonneg (by linarith only [hR])
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have h7 : Real.log (3 * (2 * (rec.1.1.2 : ℝ) + 1)) +
          ((k : ℝ) * Real.log 3 + Real.log (r k) - Real.log (r 0)) ≤
          2 * Real.log (3 * R) + 2 * ((k + 1 : ℕ) : ℝ) := by
        linarith only [h1, h4, h0, h6]
      have h8 := mul_le_mul_of_nonneg_left h7 hd0
      rw [hsum]
      linarith only [h8]
    linarith only [hlow, htopc, hS, hDall, hroot]
  have hLq1 : ∀ u ∈ Q, 1 ≤ Lq u := by
    intro u hu
    obtain ⟨hi, _⟩ := mem_sigma.1 hu
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    simp only [hLq]
    exact_mod_cast mom7_ratio_pos rec hL h1 h2
  have hvis : (∑ u ∈ Q, ∑ a, (len u a : ℝ)) ≤ 2 * ((k + 1 : ℕ) : ℝ) +
      (700 * (d : ℝ) ^ (3 / 2 : ℝ) * 5 ^ d) * mom7MarkSum rec mk := by
    refine le_trans (le_of_eq ?_) hvisits
    rw [hQ, sum_sigma, mom7LegTotal]
    push_cast
    rfl
  have h := Foundations.MomentComb.comparison_record_weight d (k + 1) Q len Lq R
    (mom7MarkSum rec mk) _ _ hLq1 hlevel hR hvis hcharge le_rfl le_rfl
  have hnu : (∏ u ∈ Q, ∏ i : Fin 2, if len u i = 0 then (1 / 2 : ℝ)
      else (1 / 2) * ((3 * Lq u) ^ d)⁻¹ * ((3 : ℝ) ^ (d * len u i))⁻¹) = mom7Nu rec := by
    rw [hQ, prod_sigma]
    rfl
  rw [hnu, one_div, Real.log_inv] at h
  have hcard : (Q.card : ℝ) ≤ mom7Count rec := by
    have h1 : Q.card ≤ mom7Count rec := by
      rw [hQ, card_sigma, mom7Count]
      refine sum_le_sum_of_subset fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      rw [mem_range]
      omega
    exact_mod_cast h1
  have h2 := mul_le_mul_of_nonneg_left hcard
    (show 0 ≤ 2 * Real.log 2 by have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); positivity)
  refine h.trans ?_
  unfold mom7c1 mom7C1
  linarith only [h2]

end IsotropicDrift.Moments7

end
