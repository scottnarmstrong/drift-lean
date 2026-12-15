/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateD.WeightNear
public import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Proofs.UpdateWeights.FamilyScales

/-!
# The cells of a weight family lie in the window `z + 58 T □₀` (Section 11)

The cells involved lie within sup-distance `½R_ν + 9S` of `z`, and `½R_ν + 9S + 0.2 D_ν ≤ 29T`
(the substep scales grow by a factor at least `1000`, so `R_ν ≤ 54 T` for `ν + 2 ≤ n_sub` and
`s_{ν+1} ≤ T/1000`).
-/

public section

open MeasureTheory Set PDE Finset

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.UpdateConcentration

variable {d : ℕ}

private theorem sum_geom_bound (f : ℕ → ℝ) (hpos : ∀ j, 0 < f j) (a b : ℕ) (hab : a ≤ b)
    (hr : ∀ j, a ≤ j → j < b → 1000 * f j ≤ f (j + 1)) :
    ∑ j ∈ Finset.Ico a b, f (j + 1) ≤ 1.01 * f b := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (hpos a).le
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have h1 := ih fun j hj hjb => hr j hj (Nat.lt_succ_of_lt hjb)
    have h2 := hr b hab (Nat.lt_succ_self b)
    linarith [hpos (b + 1), hpos b]

/-- `R_ν ≤ 54 T` and `s_{ν+1} ≤ T/1000` unless `ν + 1 = n_sub`; `R_ν = 34 T`, `s_{ν+1} ≤ T`
otherwise. -/
theorem workSide_window (p : ConstructionParams d) (n ν : ℕ) (hν : ν + 1 ≤ nSub d)
    (hratio : ∀ j, j + 1 ≤ nSub d →
      1000 * substepScale p n j ≤ substepScale p n (j + 1)) :
    workSide p n ν / 2 + 9.9 * substepScale p n (ν + 1) ≤ 29 * p.S.r (n + 1) := by
  have hT : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  have hS := substepScale_le_T p n (j := ν + 1) hν
  by_cases h : ν + 1 = nSub d
  · unfold workSide
    rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    linarith
  · have hν2 : ν + 2 ≤ nSub d := by omega
    have hS1 : 1000 * substepScale p n (ν + 1) ≤ p.S.r (n + 1) :=
      (hratio (ν + 1) hν2).trans (substepScale_le_T p n hν2)
    have hpos : ∀ j, 0 < substepScale p n j := fun j => substepScale_pos p n j
    have hsum := sum_geom_bound (substepScale p n) hpos (ν + 1) (nSub d - 1) (by omega)
      (fun j _ hj => hratio j (by omega))
    have hlast : 1000 * substepScale p n (nSub d - 1) ≤ p.S.r (n + 1) :=
      (hratio (nSub d - 1) (by omega : nSub d - 1 + 1 ≤ nSub d)).trans (by
        have := substepScale_le_T p n (j := nSub d - 1 + 1) (by omega)
        exact this)
    have hR : workSide p n ν ≤ 54 * p.S.r (n + 1) := by
      unfold workSide
      rw [ite_eq_right_iff.mpr (fun hn => absurd hn h)]
      linarith
    linarith

/-- **The window of a weight family** (Section 11). -/
theorem weight_window (kit : Kit d) (hΦ : MollifierSpec kit.mollifier) (hd : 3 ≤ d)
    (p : ConstructionParams d) (n ν : ℕ) (z : Fin d → ℤ) (C₁ : ℝ) (hν : ν + 1 ≤ nSub d)
    (hSH : 10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1))
    (hratio : ∀ j, j + 1 ≤ nSub d →
      1000 * substepScale p n j ≤ substepScale p n (j + 1))
    (hD : updateRange p C₁ n ν ≤ substepScale p n (ν + 1))
    {a : (Fin d → ℤ) → Vec d} (h : IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a)
    (k : Fin d → ℤ) (hk : a k ≠ 0) :
    cube (cellCenter p n z k) (0.4 * updateRange p C₁ n ν) ⊆
      cube (latticePoint z) (2 * (29 * p.S.r (n + 1))) := by
  have hS := weights_substepScale_pos p n (ν + 1)
  have hH1 := one_le_rShifted p (n + 1)
  have hd10 : 10 * (d : ℝ) ≤ substepScale p n (ν + 1) := by
    have := mul_le_mul_of_nonneg_left hH1 (by positivity : (0 : ℝ) ≤ 10 * d)
    linarith
  have hw := workSide_window p n ν hν hratio
  have hD0 : 0 ≤ updateRange p C₁ n ν := (substepScale_pos p n ν).le.trans
    (substepScale_le_updateRange p C₁ n ν)
  -- the position of the cell relative to `z`
  have hpos : ∀ i, |cellCenter p n z k i - latticePoint z i| ≤
      workSide p n ν / 2 + 9.7 * substepScale p n (ν + 1) := by
    intro i
    rcases h with h | h
    · obtain ⟨z₀, z', x, hz₀, hzz, -, -, hform⟩ := h.exists_formula p
      have hkk := hk
      rw [hform k] at hkk
      have h0 : |latticePoint z₀ i - latticePoint z i| ≤
          workSide p n ν / 2 + 0.6 * substepScale p n (ν + 1) := by
        have := hz₀ i (mem_univ _)
        simp only [Set.mem_Ioo] at this
        rw [abs_le]
        constructor <;> linarith [this.1, this.2]
      have hnear : |cellCenter p n z k i - latticePoint z₀ i| ≤ 9 * substepScale p n (ν + 1) := by
        by_cases h' : inSelector p n ν (latticePoint z') (cellCenter p n z k)
        · have h1 := cell_near_aux p h' i
          have h2 := abs_apply_le_vecEuclideanNorm (latticePoint z' - latticePoint z₀) i
          have h2' : |latticePoint z' i - latticePoint z₀ i| ≤
              21 / 10 * substepScale p n (ν + 1) := h2.trans hzz
          have h3 : cellCenter p n z k i - latticePoint z₀ i =
              (cellCenter p n z k i - latticePoint z' i) +
                (latticePoint z' i - latticePoint z₀ i) := by ring
          rw [h3]
          calc _ ≤ |cellCenter p n z k i - latticePoint z' i| +
                |latticePoint z' i - latticePoint z₀ i| := abs_add_le _ _
            _ ≤ _ := by linarith
        · by_cases h₀ : inSelector p n ν (latticePoint z₀) (cellCenter p n z k)
          · have := cell_near_aux p h₀ i
            linarith
          · exfalso
            refine hkk ?_
            unfold greenWeightFormula greenCellDiff
            unfold inSelector at h' h₀
            simp [h', h₀]
      have h3 : cellCenter p n z k i - latticePoint z i =
          (cellCenter p n z k i - latticePoint z₀ i) + (latticePoint z₀ i - latticePoint z i) := by
        ring
      rw [h3]
      calc _ ≤ |cellCenter p n z k i - latticePoint z₀ i| +
            |latticePoint z₀ i - latticePoint z i| := abs_add_le _ _
        _ ≤ _ := by linarith
    · obtain ⟨z₀, x, i₀, -, hxc, hxz, -, hform⟩ := h.exists_formula p kit hΦ hd hSH
      have hkk := hk
      rw [hform k] at hkk
      have hsel : inSelector p n ν (latticePoint z₀) (cellCenter p n z k) := by
        by_contra h₀
        refine hkk ?_
        funext j
        simp [currentWeight, h₀]
      have h1 := cell_near_aux p hsel i
      have h2 := abs_apply_le_vecEuclideanNorm (x - latticePoint z₀) i
      have h2' : |x i - latticePoint z₀ i| ≤ d / 2 := h2.trans hxz
      have hx := hxc i (mem_univ _)
      simp only [Set.mem_Ioo] at hx
      have h3 : cellCenter p n z k i - latticePoint z i =
          (cellCenter p n z k i - latticePoint z₀ i) + (latticePoint z₀ i - x i) + (x i - latticePoint z i) := by
        ring
      rw [h3]
      have h4 : |latticePoint z₀ i - x i| ≤ d / 2 := by rw [abs_sub_comm]; exact h2'
      have h5 : |x i - latticePoint z i| ≤ (workSide p n ν + 2 * substepScale p n (ν + 1)) / 2 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      calc _ ≤ |cellCenter p n z k i - latticePoint z₀ i| + |latticePoint z₀ i - x i| +
            |x i - latticePoint z i| := by
              refine (abs_add_le _ _).trans ?_
              gcongr
              exact abs_add_le _ _
        _ ≤ _ := by linarith
  intro x hx i _
  have h1 := hx i (mem_univ _)
  simp only [Set.mem_Ioo] at h1 ⊢
  have h2 := abs_le.mp (hpos i)
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, hw, hD]

end IsotropicDrift.UpdateD

end
