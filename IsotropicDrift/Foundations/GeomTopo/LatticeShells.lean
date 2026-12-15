/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomTopo.LatticeCone
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

/-! # Sup-distance shells of the lattice and the `ℓ^{p'}` norm of `ω_a` (Section 14)

"With `p' ≔ 2d/(2d-1)`, summing over the shells `l ≤ 4√d L_U` gives `‖ω_a‖_{ℓ^{p'}} ≤ C L_U^{1/2}`,
because `(d-1)(1-p') > -1`", where `ω_a(u) = C (1 + l)^{1-d}`, `l` the sup-distance from `a` to `u`.

* `latticeBall a M`: the lattice points at sup-distance at most `M` from `a`
  (`(2M+1)^d` points); the shell at distance `y ≥ 1` has at most `2d (2y+1)^{d-1}` points.
* `exists_lp_omega_le`: there is `C = C(d)` with
  `(∑_{u ∈ latticeBall a M} ((1 + l(u))^{1-d})^{p'})^{1/p'} ≤ C (M + 1)^{1/2}`.
-/

public section

open Finset

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- Lattice points at sup-distance at most `M` from `a`. -/
@[expose] def latticeBall (a : Fin d → ℤ) (M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k => Finset.Icc (a k - M) (a k + M)

theorem mem_latticeBall_iff {a u : Fin d → ℤ} {M : ℕ} :
    u ∈ latticeBall a M ↔ latticeDist a u ≤ M := by
  rw [latticeBall, Fintype.mem_piFinset, latticeDist, Finset.sup_le_iff]
  refine forall_congr' fun k => ?_
  simp only [Finset.mem_univ, true_imp_iff, Finset.mem_Icc]
  omega

theorem card_latticeBall (a : Fin d → ℤ) (M : ℕ) : (latticeBall a M).card = (2 * M + 1) ^ d := by
  rw [latticeBall, Fintype.card_piFinset]
  have h : ∀ k : Fin d, (Finset.Icc (a k - M) (a k + M)).card = 2 * M + 1 := fun k => by
    rw [Int.card_Icc]; omega
  simp [h]

/-- `(u + 2)^{n+1} - u^{n+1} ≤ 2 (n+1) (u+2)^n`. -/
theorem pow_succ_sub_pow_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (u + 2) ^ (n + 1) - u ^ (n + 1) ≤ 2 * (n + 1) * (u + 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : u ^ (n + 1) ≤ (u + 2) ^ (n + 1) := pow_le_pow_left₀ hu (by linarith) _
    have h2 : (u + 2) ^ (n + 1 + 1) - u ^ (n + 1 + 1) =
        (u + 2) * ((u + 2) ^ (n + 1) - u ^ (n + 1)) + 2 * u ^ (n + 1) := by ring
    rw [h2]
    have h3 : (u + 2) * ((u + 2) ^ (n + 1) - u ^ (n + 1)) ≤
        (u + 2) * (2 * (n + 1) * (u + 2) ^ n) := by gcongr
    have h4 : 2 * u ^ (n + 1) ≤ 2 * (u + 2) ^ (n + 1) := by linarith
    calc (u + 2) * ((u + 2) ^ (n + 1) - u ^ (n + 1)) + 2 * u ^ (n + 1)
        ≤ (u + 2) * (2 * (n + 1) * (u + 2) ^ n) + 2 * (u + 2) ^ (n + 1) := by linarith
      _ = 2 * ((n + 1 : ℕ) + 1 : ℝ) * (u + 2) ^ (n + 1) := by push_cast; ring

/-- The sup-distance shell of radius `y ≥ 1` has at most `2 d (2y+1)^{d-1}` points. -/
theorem card_shell_le (hd : 1 ≤ d) (a : Fin d → ℤ) {y : ℕ} (hy : 1 ≤ y) :
    (((latticeBall a y) \ (latticeBall a (y - 1))).card : ℝ) ≤ 2 * d * (2 * (y : ℝ) + 1) ^ (d - 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hsub : latticeBall a (y - 1) ⊆ latticeBall a y := fun u hu => by
    rw [mem_latticeBall_iff] at hu ⊢; omega
  rw [Finset.card_sdiff_of_subset hsub, card_latticeBall, card_latticeBall]
  have hle : (2 * (y - 1) + 1) ^ (e + 1) ≤ (2 * y + 1) ^ (e + 1) :=
    Nat.pow_le_pow_left (by omega) _
  rw [Nat.cast_sub hle]
  have hu : (0 : ℝ) ≤ 2 * (y : ℝ) - 1 := by
    have : (1 : ℝ) ≤ y := by exact_mod_cast hy
    linarith
  have := pow_succ_sub_pow_le e hu
  have e1 : (2 * (y : ℝ) - 1) + 2 = 2 * y + 1 := by ring
  rw [e1] at this
  have e2 : ((2 * (y - 1) + 1 : ℕ) : ℝ) = 2 * (y : ℝ) - 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hy]; push_cast; ring
  push_cast at e2 ⊢
  rw [e2]
  convert this using 1

/-- Concavity of `x ↦ x^q`: `q (N+1)^{q-1} ≤ (N+1)^q - N^q`, `0 < q ≤ 1`. -/
theorem rpow_step {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (N : ℕ) :
    q * ((N : ℝ) + 1) ^ (q - 1) ≤ ((N : ℝ) + 1) ^ q - (N : ℝ) ^ q := by
  set x : ℝ := (N : ℝ) + 1 with hx
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hxpos : 0 < x := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hB := rpow_one_add_le_one_add_mul_self (s := -1 / x)
    (by rw [neg_div, neg_le_neg_iff, div_le_one hxpos]; exact hx1) hq0.le hq1
  have e1 : 1 + -1 / x = N / x := by
    rw [hx]; field_simp; ring
  rw [e1, Real.div_rpow hN hxpos.le] at hB
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hxpos q
  have h2 : (N : ℝ) ^ q ≤ x ^ q * (1 + q * (-1 / x)) := by
    rwa [div_le_iff₀ hxq, mul_comm] at hB
  have h3 : x ^ q * (q * (-1 / x)) = -(q * x ^ (q - 1)) := by
    rw [Real.rpow_sub_one hxpos.ne']
    field_simp
  nlinarith [h2, h3]

theorem sum_rpow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (N : ℕ) :
    ∑ y ∈ Finset.range N, ((y : ℝ) + 1) ^ (q - 1) ≤ (N : ℝ) ^ q / q := by
  induction N with
  | zero => simp [Real.zero_rpow hq0.ne']
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h := rpow_step hq0 hq1 N
    push_cast
    calc ∑ y ∈ Finset.range N, ((y : ℝ) + 1) ^ (q - 1) + ((N : ℝ) + 1) ^ (q - 1)
        ≤ (N : ℝ) ^ q / q + (((N : ℝ) + 1) ^ q - (N : ℝ) ^ q) / q := by
          gcongr
          rw [le_div_iff₀ hq0]; linarith
      _ = ((N : ℝ) + 1) ^ q / q := by ring

/-- The exponent bookkeeping `(d-1) + (1-d) p' = q - 1` with `p' = 2d/(2d-1)`, `q = d/(2d-1)`. -/
theorem omega_exponent (hd : 1 ≤ d) :
    ((d : ℝ) - 1) + (1 - (d : ℝ)) * (2 * d / (2 * d - 1)) = (d : ℝ) / (2 * d - 1) - 1 := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (2 * (d : ℝ) - 1) ≠ 0 := by linarith
  have key : ∀ x D : ℝ, D ≠ 0 → 2 * x = D + 1 → (x - 1) + (1 - x) * (2 * x / D) = x / D - 1 := by
    intro x D hD hx
    have : x = (D + 1) / 2 := by linarith
    subst this
    field_simp
    ring
  exact key d (2 * d - 1) hD (by ring)

/-- The `p'`-th power sum of `ω_a(u) = (1 + l(u))^{1-d}` over a sup-ball (Section 14). -/
theorem sum_omega_rpow_le (hd : 1 ≤ d) (a : Fin d → ℤ) (M : ℕ) :
    ∑ u ∈ latticeBall a M, ((1 + (latticeDist a u : ℝ)) ^ (1 - (d : ℝ))) ^ (2 * (d : ℝ) / (2 * d - 1))
      ≤ 4 * d * 2 ^ (d - 1) * ((M : ℝ) + 1) ^ ((d : ℝ) / (2 * d - 1)) := by
  classical
  set p : ℝ := 2 * (d : ℝ) / (2 * d - 1) with hp
  set q : ℝ := (d : ℝ) / (2 * d - 1) with hq
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d : (0 : ℝ) < 2 * d - 1 := by linarith
  have hq0 : 0 < q := div_pos (by linarith) h2d
  have hq1 : q ≤ 1 := by rw [hq, div_le_one h2d]; linarith
  have hq2 : (1 / 2 : ℝ) ≤ q := by
    rw [hq, le_div_iff₀ h2d]; linarith
  set f : ℕ → ℝ := fun y => ((1 + (y : ℝ)) ^ (1 - (d : ℝ))) ^ p with hf
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := latticeBall a M) (t := Finset.range (M + 1))
    (g := latticeDist a) (fun u hu => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (mem_latticeBall_iff.mp hu))) (fun u => f (latticeDist a u))
  rw [← hfiber]
  have hterm : ∀ y ∈ Finset.range (M + 1),
      ∑ u ∈ (latticeBall a M).filter (fun u => latticeDist a u = y), f (latticeDist a u)
        ≤ 2 * d * 2 ^ (d - 1) * ((y : ℝ) + 1) ^ (q - 1) := by
    intro y hy
    have hfy : ∀ u ∈ (latticeBall a M).filter (fun u => latticeDist a u = y),
        f (latticeDist a u) = f y := fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hfy, Finset.sum_const, nsmul_eq_mul]
    have hy1 : (1 : ℝ) ≤ 1 + (y : ℝ) := by
      have : (0 : ℝ) ≤ y := Nat.cast_nonneg y
      linarith
    have hfy' : f y = (1 + (y : ℝ)) ^ ((1 - (d : ℝ)) * p) := by
      rw [hf]; dsimp only
      rw [← Real.rpow_mul (by linarith)]
    have hcard : (((latticeBall a M).filter (fun u => latticeDist a u = y)).card : ℝ)
        ≤ 2 * d * 2 ^ (d - 1) * (1 + (y : ℝ)) ^ (d - 1) := by
      rcases Nat.eq_zero_or_pos y with rfl | hy0
      · have hsub : (latticeBall a M).filter (fun u => latticeDist a u = 0) ⊆ latticeBall a 0 := by
          intro u hu
          rw [mem_latticeBall_iff]
          exact le_of_eq (Finset.mem_filter.mp hu).2
        have h1 := Finset.card_le_card hsub
        rw [card_latticeBall] at h1
        simp only [mul_zero, zero_add, one_pow] at h1
        simp only [Nat.cast_zero, add_zero, one_pow, mul_one]
        have : (1 : ℝ) ≤ 2 * d * 2 ^ (d - 1) := by
          have : (1 : ℝ) ≤ 2 ^ (d - 1) := one_le_pow₀ (by norm_num)
          nlinarith
        have h1' : (((latticeBall a M).filter (fun u => latticeDist a u = 0)).card : ℝ) ≤ 1 := by
          exact_mod_cast h1
        linarith
      · have hsub : (latticeBall a M).filter (fun u => latticeDist a u = y) ⊆
            latticeBall a y \ latticeBall a (y - 1) := by
          intro u hu
          have := (Finset.mem_filter.mp hu).2
          rw [Finset.mem_sdiff, mem_latticeBall_iff, mem_latticeBall_iff]
          omega
        refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
        refine (card_shell_le hd a hy0).trans ?_
        have : (2 * (y : ℝ) + 1) ^ (d - 1) ≤ (2 * (1 + (y : ℝ))) ^ (d - 1) := by
          gcongr; linarith
        calc 2 * (d : ℝ) * (2 * (y : ℝ) + 1) ^ (d - 1)
            ≤ 2 * d * (2 * (1 + (y : ℝ))) ^ (d - 1) := by gcongr
          _ = 2 * d * 2 ^ (d - 1) * (1 + (y : ℝ)) ^ (d - 1) := by rw [mul_pow]; ring
    calc ((latticeBall a M).filter (fun u => latticeDist a u = y)).card * f y
        ≤ (2 * d * 2 ^ (d - 1) * (1 + (y : ℝ)) ^ (d - 1)) * f y := by
          gcongr
      _ = 2 * d * 2 ^ (d - 1) * ((1 + (y : ℝ)) ^ (d - 1) * (1 + (y : ℝ)) ^ ((1 - (d : ℝ)) * p)) := by
          rw [hfy']; ring
      _ = 2 * d * 2 ^ (d - 1) * ((y : ℝ) + 1) ^ (q - 1) := by
          rw [← Real.rpow_natCast (1 + (y : ℝ)) (d - 1), ← Real.rpow_add (by linarith)]
          have : ((d - 1 : ℕ) : ℝ) + (1 - (d : ℝ)) * p = q - 1 := by
            rw [Nat.cast_sub hd, Nat.cast_one]
            exact omega_exponent hd
          rw [this, add_comm (1 : ℝ)]
  calc ∑ y ∈ Finset.range (M + 1), ∑ u ∈ (latticeBall a M).filter (fun u => latticeDist a u = y),
        f (latticeDist a u)
      ≤ ∑ y ∈ Finset.range (M + 1), 2 * d * 2 ^ (d - 1) * ((y : ℝ) + 1) ^ (q - 1) :=
        Finset.sum_le_sum hterm
    _ = 2 * d * 2 ^ (d - 1) * ∑ y ∈ Finset.range (M + 1), ((y : ℝ) + 1) ^ (q - 1) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * d * 2 ^ (d - 1) * (((M + 1 : ℕ) : ℝ) ^ q / q) := by
        gcongr
        exact sum_rpow_le hq0 hq1 (M + 1)
    _ ≤ 4 * d * 2 ^ (d - 1) * ((M : ℝ) + 1) ^ q := by
        push_cast
        have hx : 0 ≤ ((M : ℝ) + 1) ^ q := Real.rpow_nonneg (by positivity) q
        have h1 : ((M : ℝ) + 1) ^ q / q ≤ 2 * ((M : ℝ) + 1) ^ q := by
          rw [div_le_iff₀ hq0]; nlinarith
        have h2 : (0 : ℝ) ≤ 2 * d * 2 ^ (d - 1) := by positivity
        calc 2 * (d : ℝ) * 2 ^ (d - 1) * (((M : ℝ) + 1) ^ q / q)
            ≤ 2 * d * 2 ^ (d - 1) * (2 * ((M : ℝ) + 1) ^ q) := by gcongr
          _ = 4 * d * 2 ^ (d - 1) * ((M : ℝ) + 1) ^ q := by ring

/-- **Section 14.** `‖ω_a‖_{ℓ^{p'}} ≤ C (M+1)^{1/2}` over the sup-ball of radius `M`, with
`ω_a(u) = (1 + l)^{1-d}`, `p' = 2d/(2d-1)` and `C = C(d)`. -/
theorem exists_lp_omega_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin d → ℤ) (M : ℕ),
      (∑ u ∈ latticeBall a M,
          ((1 + (latticeDist a u : ℝ)) ^ (1 - (d : ℝ))) ^ (2 * (d : ℝ) / (2 * d - 1))) ^
        ((2 * (d : ℝ) - 1) / (2 * d)) ≤ C * ((M : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set r : ℝ := (2 * (d : ℝ) - 1) / (2 * d) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  set A : ℝ := 4 * d * 2 ^ (d - 1) with hA
  have hApos : 0 < A := by positivity
  refine ⟨A ^ r, Real.rpow_pos_of_pos hApos r, fun a M => ?_⟩
  have hsum := sum_omega_rpow_le hd a M
  have hnn : 0 ≤ ∑ u ∈ latticeBall a M,
      ((1 + (latticeDist a u : ℝ)) ^ (1 - (d : ℝ))) ^ (2 * (d : ℝ) / (2 * d - 1)) :=
    Finset.sum_nonneg fun u _ => by positivity
  have hx : 0 ≤ ((M : ℝ) + 1) := by positivity
  calc (∑ u ∈ latticeBall a M,
          ((1 + (latticeDist a u : ℝ)) ^ (1 - (d : ℝ))) ^ (2 * (d : ℝ) / (2 * d - 1))) ^ r
      ≤ (A * ((M : ℝ) + 1) ^ ((d : ℝ) / (2 * d - 1))) ^ r :=
        Real.rpow_le_rpow hnn hsum hr0.le
    _ = A ^ r * ((M : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow hApos.le (Real.rpow_nonneg hx _), ← Real.rpow_mul hx]
        have h2 : (2 * (d : ℝ) - 1) ≠ 0 := by linarith
        have h3 : (d : ℝ) ≠ 0 := by linarith
        have key : ∀ x D : ℝ, D ≠ 0 → x ≠ 0 → x / D * (D / (2 * x)) = 1 / 2 := by
          intro x D hD hx
          field_simp
        rw [hr, key d (2 * d - 1) h2 h3]

end IsotropicDrift.Foundations
