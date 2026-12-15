/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.CurrentBound
public import IsotropicDrift.Proofs.UpdateWeights.GreenWeight

/-!
# Finitely many nonzero weights: `|{k : a_k ≠ 0}| ≤ C (S/H)^d` (Section 11)

A cell with a nonzero weight is selected by `z'` or `z₀`, so its centre lies in `B_{6S}(c)`; the
cell centres are `z + H ℤ^d`, so at most `(12 S/H + 1)^d` cells lie in each ball.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem exists_finset_int_near {H R : ℝ} (hH : 0 < H) (hR : 0 ≤ R) (t : ℝ) :
    ∃ s : Finset ℤ, (∀ m : ℤ, |H * m - t| < R → m ∈ s) ∧ (s.card : ℝ) ≤ 2 * R / H + 1 := by
  refine ⟨Finset.Icc ⌈(t - R) / H⌉ ⌊(t + R) / H⌋, fun m hm => ?_, ?_⟩
  · rw [abs_lt] at hm
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hH, le_div_iff₀ hH]
    constructor <;> nlinarith [hm.1, hm.2]
  · rw [Int.card_Icc]
    have h1 : ((⌊(t + R) / H⌋ : ℤ) : ℝ) ≤ (t + R) / H := Int.floor_le _
    have h2 : (t - R) / H ≤ ((⌈(t - R) / H⌉ : ℤ) : ℝ) := Int.le_ceil _
    have h3 : (t + R) / H - (t - R) / H = 2 * R / H := by field_simp; ring
    have h4 : 0 ≤ 2 * R / H := by positivity
    by_cases hc : 0 ≤ ⌊(t + R) / H⌋ + 1 - ⌈(t - R) / H⌉
    · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hc]
      push_cast
      linarith
    · rw [Int.toNat_of_nonpos (not_le.mp hc).le]
      simp only [Nat.cast_zero]
      linarith

theorem exists_finset_cells_near {H R : ℝ} (hH : 0 < H) (hR : 0 ≤ R) (t : Vec d) :
    ∃ s : Finset (Fin d → ℤ), (∀ k : Fin d → ℤ, (∀ i, |H * k i - t i| < R) → k ∈ s) ∧
      (s.card : ℝ) ≤ (2 * R / H + 1) ^ d := by
  choose s hs hcard using fun i : Fin d => exists_finset_int_near hH hR (t i)
  refine ⟨Fintype.piFinset s, fun k hk => Fintype.mem_piFinset.mpr fun i => hs i _ (hk i), ?_⟩
  rw [Fintype.card_piFinset]
  push_cast
  calc ∏ i, ((s i).card : ℝ) ≤ ∏ _i : Fin d, (2 * R / H + 1) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => hcard i
    _ = _ := by simp

/-- A selected cell has its centre in `B_{6S}(c)`, hence its index in the box of cells near `c`. -/
theorem selected_cell_near (p : ConstructionParams d) {n ν : ℕ} {z : Fin d → ℤ} {c : Vec d}
    {k : Fin d → ℤ} (hs : inSelector p n ν c (cellCenter p n z k)) (i : Fin d) :
    |p.rShifted (n + 1) * k i - (c i - z i)| < 6 * substepScale p n (ν + 1) := by
  have hH := rShifted_pos p (n + 1)
  have hmem : cellCenter p n z k ∈ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) := by
    intro j _
    simp only [mem_Ioo]
    constructor <;> linarith
  have h1 : vecEuclideanNorm (cellCenter p n z k - c) < 6 * substepScale p n (ν + 1) -
      4 * p.rShifted (n + 1) := hs hmem
  have h2 := abs_apply_le_vecEuclideanNorm (cellCenter p n z k - c) i
  have h3 : (cellCenter p n z k - c) i = z i + p.rShifted (n + 1) * k i - c i := by
    simp [cellCenter, latticePoint]
  rw [h3] at h2
  have h4 := (abs_le.mp h2)
  rw [abs_lt]
  constructor <;> linarith [h4.1, h4.2]

theorem substepScale_div_ge_one (p : ConstructionParams d) (n ν : ℕ)
    (hSH : 10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1)) (hd : 3 ≤ d) :
    1 ≤ substepScale p n (ν + 1) / p.rShifted (n + 1) := by
  have hH := rShifted_pos p (n + 1)
  rw [one_le_div hH]
  have : (1 : ℝ) ≤ 10 * d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  nlinarith

/-- The support of the weights of a family is contained in the cells selected by a centre. -/
theorem cells_in_box (p : ConstructionParams d) (n ν : ℕ) (z : Fin d → ℤ) (c : Vec d) :
    ∃ s : Finset (Fin d → ℤ), {k | inSelector p n ν c (cellCenter p n z k)} ⊆ ↑s ∧
      (s.card : ℝ) ≤ (12 * substepScale p n (ν + 1) / p.rShifted (n + 1) + 1) ^ d := by
  obtain ⟨s, hs, hc⟩ := exists_finset_cells_near (rShifted_pos p (n + 1)) (R := 6 * substepScale p n (ν + 1))
    (by have := weights_substepScale_pos p n (ν + 1); positivity) (fun i => c i - z i : Vec d)
  refine ⟨s, fun k hk => hs k fun i => selected_cell_near p hk i, ?_⟩
  convert hc using 3
  ring_nf

private theorem support_card_of_subset {p : ConstructionParams d} {n ν : ℕ} {hd : 3 ≤ d}
    (hSH : 10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1))
    {a : (Fin d → ℤ) → Vec d} (t : Finset (Fin d → ℤ)) (hsub : {k | a k ≠ 0} ⊆ ↑t)
    (hcard : (t.card : ℝ) ≤ 2 * (12 * substepScale p n (ν + 1) / p.rShifted (n + 1) + 1) ^ d) :
    {k | a k ≠ 0}.Finite ∧ (({k | a k ≠ 0}.ncard : ℕ) : ℝ) ≤
      2 * 13 ^ d * (substepScale p n (ν + 1) / p.rShifted (n + 1)) ^ d := by
  have hH := rShifted_pos p (n + 1)
  have h1 := substepScale_div_ge_one p n ν hSH hd
  refine ⟨t.finite_toSet.subset hsub, ?_⟩
  have hn : ({k | a k ≠ 0}.ncard : ℝ) ≤ t.card := by
    exact_mod_cast (Set.ncard_le_ncard hsub t.finite_toSet).trans (by simp)
  refine hn.trans (hcard.trans ?_)
  have : 12 * substepScale p n (ν + 1) / p.rShifted (n + 1) + 1 ≤
      13 * (substepScale p n (ν + 1) / p.rShifted (n + 1)) := by
    rw [mul_div_assoc]; linarith
  calc 2 * (12 * substepScale p n (ν + 1) / p.rShifted (n + 1) + 1) ^ d
      ≤ 2 * (13 * (substepScale p n (ν + 1) / p.rShifted (n + 1))) ^ d := by
        have h0 : 0 ≤ 12 * substepScale p n (ν + 1) / p.rShifted (n + 1) + 1 := by
          have := weights_substepScale_pos p n (ν + 1); positivity
        gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **Finitely many nonzero weights** (Section 11): the cells with `a_k ≠ 0` are finitely many, at most
`2·13^d (S/H)^d`, in both families. -/
theorem weight_support_card (kit : Kit d) (hΦ : MollifierSpec kit.mollifier) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ConstructionParams d) (n ν : ℕ) (z : Fin d → ℤ)
      (a : (Fin d → ℤ) → Vec d),
      10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1) →
      (IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a) →
      {k | a k ≠ 0}.Finite ∧ (({k | a k ≠ 0}.ncard : ℕ) : ℝ) ≤
        C * (substepScale p n (ν + 1) / p.rShifted (n + 1)) ^ d := by
  refine ⟨2 * 13 ^ d, by positivity, fun p n ν z a hSH h => ?_⟩
  rcases h with h | h
  · obtain ⟨z₀, z', x, -, -, -, -, hform⟩ := h.exists_formula p
    obtain ⟨s', hs', hc'⟩ := cells_in_box p n ν z (latticePoint z')
    obtain ⟨s₀, hs₀, hc₀⟩ := cells_in_box p n ν z (latticePoint z₀)
    refine support_card_of_subset (hd := hd) hSH (s' ∪ s₀) (fun k hk => ?_) ?_
    · change a k ≠ 0 at hk
      rw [hform k] at hk
      by_cases h' : inSelector p n ν (latticePoint z') (cellCenter p n z k)
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp (hs' h')))
      by_cases h₀ : inSelector p n ν (latticePoint z₀) (cellCenter p n z k)
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp (hs₀ h₀)))
      exfalso
      refine hk ?_
      unfold greenWeightFormula greenCellDiff
      unfold inSelector at h' h₀
      simp [h', h₀]
    · refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
      push_cast
      linarith
  · obtain ⟨z₀, x, i, -, -, -, -, hform⟩ := h.exists_formula p kit hΦ hd hSH
    obtain ⟨s₀, hs₀, hc₀⟩ := cells_in_box p n ν z (latticePoint z₀)
    refine support_card_of_subset (hd := hd) hSH s₀ (fun k hk => ?_) ?_
    · change a k ≠ 0 at hk
      rw [hform k] at hk
      by_cases h₀ : inSelector p n ν (latticePoint z₀) (cellCenter p n z k)
      · exact hs₀ h₀
      exfalso
      refine hk ?_
      funext j
      simp [currentWeight, h₀]
    · have := substepScale_div_ge_one p n ν hSH hd
      linarith

end IsotropicDrift.Construction

end
