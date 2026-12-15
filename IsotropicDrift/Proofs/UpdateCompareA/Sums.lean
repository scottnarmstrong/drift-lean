/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateCompareA.Terms

/-!
# The cell sum over the selector and the depth constant

* `cmpA_finsum_eq`: `Σ_{W∈𝒮_{z_c}} p_W·Y_W = Σ_{W∈𝒮'} p_W·Y_W`, since a cell of the selector
  outside `𝒮'` is not clean and carries no mass (Section 11);
* `cmpA_depth`: `1 + n ≤ C_d^{n+1}` and `C^{n+1} + 1 ≤ 2 C_d^{n+1}`.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

/-- The sum over the cells of the selector `𝒮_{z_c}` is the sum over `𝒮'`: a cell of the
selector outside `𝒮'` is not clean, hence carries no mass. -/
theorem cmpA_finsum_eq {p : ConstructionParams d} {kit : Kit d} {n ν : ℕ} {Pm : Set (Vec d)}
    {st : State d} {ω : Realization d} {f : Vec d → Vec d} {z zc : Fin d → ℤ}
    {Y : (Fin d → ℤ) → Vec d}
    (hY : ∀ k, IsCellMass p kit n ν Pm st ω f (cellCenter p n z k) (Y k))
    (F : Vec d → Vec d) [∀ k : Fin d → ℤ,
      Decidable (inSelector p n ν (latticePoint zc) (cellCenter p n z k))] :
    (∑ᶠ k, if inSelector p n ν (latticePoint zc) (cellCenter p n z k) then
        vecDot (testPW p n (cellCenter p n z k) F) (Y k) else 0) =
      ∑ k ∈ cmpAS p n ν z zc Pm,
        vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) (Y k) := by
  rw [finsum_eq_sum_of_support_subset (s := cmpAS p n ν z zc Pm)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_left (mem_cmpAS.mp hk).1]
    rfl
  · intro k hk
    have hk' : (if inSelector p n ν (latticePoint zc) (cellCenter p n z k) then
        vecDot (testPW p n (cellCenter p n z k) F) (Y k) else 0) ≠ 0 := hk
    by_cases hsel : inSelector p n ν (latticePoint zc) (cellCenter p n z k)
    swap
    · exact absurd (ite_eq_right hsel) hk'
    rw [ite_eq_left hsel] at hk'
    refine Finset.mem_coe.mpr (mem_cmpAS.mpr ⟨hsel, Or.inl ?_⟩)
    by_contra hD
    refine hk' ?_
    rw [(hY k).1 fun h => hD h.1]
    simp [vecDot]

/-- The absorption `1 + n ≤ C_d^{n+1}` and `C^{n+1} + 1 ≤ 2 C_d^{n+1}`. -/
theorem cmpA_depth {C cD : ℝ} (hC : 1 ≤ C) (h2 : 2 ≤ cD) (hCD : C ≤ cD) (n : ℕ) :
    1 ≤ cD ^ (n + 1) ∧ 1 + (n : ℝ) ≤ cD ^ (n + 1) ∧ C ^ (n + 1) + 1 ≤ 2 * cD ^ (n + 1) := by
  have h1 : 1 ≤ cD := (by norm_num : (1 : ℝ) ≤ 2).trans h2
  have hp : 1 ≤ cD ^ (n + 1) := one_le_pow₀ h1
  refine ⟨hp, ?_, ?_⟩
  · have h : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le
    have h' : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one, add_comm] at h'
    exact h'.trans (pow_le_pow_left₀ (by norm_num) h2 _)
  · have h := pow_le_pow_left₀ (zero_le_one.trans hC) hCD (n + 1)
    linarith only [h, hp]

end IsotropicDrift.UpdateCompareA
