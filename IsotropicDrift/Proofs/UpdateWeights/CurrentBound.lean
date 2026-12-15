/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.CurrentIdentify
public import IsotropicDrift.Proofs.UpdateWeights.CurrentWeight
public import IsotropicDrift.Proofs.UpdateWeights.GreenWeight

/-!
# `currentWeight_bound` and its `x`-Lipschitz version (p.update, Step 3, Section 11)

For `IsCurrentWeight p kit n ν z a` every cell weight is the average of `V + ∇w` over `3W/2`
(`currentWeight`, evaluated at the pole `x`) for `w` the Dirichlet solution of `-Δw = ∇·V` on
`B_{6S}(z₀)`; the bound `|a_W| ≤ C S^{1-d}` and the Lipschitz estimate in `x` follow from the
adapted Schauder estimate of `CurrentField`. The constant `C = C(d, Φ)` depends on the fixed
mollifier `Φ = kit.mollifier` and not on the scales; the margin `10 d r_{n-1} ≤ s_{ν+1}` places
`x` within `2S` of its nearest lattice point `z₀`.
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Construction

open PDE Foundations.NewtonGreen Foundations.NewtonForms

variable {d : ℕ} (p : ConstructionParams d) (kit : Kit d)

theorem one_le_rShifted (i : ℕ) : 1 ≤ p.rShifted i := by
  unfold ConstructionParams.rShifted
  exact one_le_pow₀ (by norm_num)

private theorem norm_sub_round_le (x : Vec d) :
    vecEuclideanNorm (x - fun j => (round (x j) : ℝ)) ≤ d / 2 := by
  refine (vecEuclideanNorm_le_sum_abs _).trans ?_
  calc _ ≤ ∑ _j : Fin d, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun j _ => by simpa using abs_sub_round (x j)
    _ = _ := by simp [Finset.sum_const]; ring

/-- The weights of the family *smooth currents* are given by `currentWeight`. -/
theorem IsCurrentWeight.exists_formula (hΦ : MollifierSpec kit.mollifier) (hd : 3 ≤ d)
    {n ν : ℕ} {z : Fin d → ℤ} {a : (Fin d → ℤ) → Vec d}
    (hSH : 10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1))
    (h : IsCurrentWeight p kit n ν z a) :
    ∃ (z₀ : Fin d → ℤ) (x : Vec d) (i : Fin d),
      x ∈ latticeNet (latticePoint z) (substepScale p n (ν + 1)) (substepRatio p n ν) ∧
      x ∈ cube (latticePoint z) (workSide p n ν + 2 * substepScale p n (ν + 1)) ∧
      vecEuclideanNorm (x - latticePoint z₀) ≤ d / 2 ∧
      x ∈ euclideanClosedBall (latticePoint z₀) (2 * substepScale p n (ν + 1)) ∧
      ∀ k, a k = currentWeight kit.mollifier (substepScale p n (ν + 1)) (latticePoint z₀)
        (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))
        (inSelector p n ν (latticePoint z₀) (cellCenter p n z k)) i x := by
  obtain ⟨x, i, z₀, w, Dw, hnet, hcube, hnear, hsol, hk⟩ := h
  have hS : 0 < substepScale p n (ν + 1) := weights_substepScale_pos p n (ν + 1)
  set S := substepScale p n (ν + 1) with hSdef
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hH := one_le_rShifted p (n + 1)
  have hxd : vecEuclideanNorm (x - latticePoint z₀) ≤ d / 2 :=
    (hnear fun j => round (x j)).trans (norm_sub_round_le x)
  have hxz : vecEuclideanNorm (x - latticePoint z₀) ≤ 2 * S := by
    refine hxd.trans ?_
    nlinarith
  have hx : x ∈ euclideanClosedBall (latticePoint z₀) (2 * S) := by
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)]
    exact hxz
  refine ⟨z₀, x, i, hnet, hcube, hxd, hx, fun k => ?_⟩
  have hB : eBall (latticePoint z₀) (6 * S) = euclideanBall (latticePoint z₀) (6 * S) :=
    eBall_eq_euclideanBall (by positivity)
  rw [hB] at hsol
  have hsol' : IsDirichletSolution (euclideanBall (latticePoint z₀) (6 * S)) (fun _ => 1)
      (currentTest kit.mollifier S i x) (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw := by
    have : currentTest kit.mollifier S i x = fun y =>
        (S * mollifierScaled kit.mollifier S (x - y)) • (Pi.single i (1 : ℝ) : Vec d) :=
      funext fun y => currentTest_eq_smul S i x y
    rw [this]
    convert hsol using 3
  have hae := currentField_ae_eq_of_isDirichletSolution hΦ hd hS (latticePoint z₀) i hx hsol'
  obtain ⟨hk1, hk2⟩ := hk k
  have hVeq : ∀ y, (S * mollifierScaled kit.mollifier S (x - y)) • (Pi.single i (1 : ℝ) : Vec d) =
      currentTest kit.mollifier S i x y := fun y => (currentTest_eq_smul S i x y).symm
  simp only [hVeq] at hk1
  by_cases hs : inSelector p n ν (latticePoint z₀) (cellCenter p n z k)
  swap
  · funext j
    rw [hk2 hs]
    simp [currentWeight, hs]
  have hQB : cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ⊆
      euclideanBall (latticePoint z₀) (6 * S) :=
    cube_subset_euclideanBall hS (rShifted_pos p (n + 1)).le hs
  have hfin : IsFiniteMeasure (volume.restrict (euclideanBall (latticePoint z₀) (6 * S))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (volume_euclideanBall_ne_top _ (by positivity)).lt_top⟩
  obtain ⟨-, -, -, -, hDw, -, -, -⟩ := hsol'
  have hVL2 := memVectorL2_currentTest hΦ hS i x (euclideanBall (latticePoint z₀) (6 * S))
  have hint (j : Fin d) : IntegrableOn (fun y => (currentTest kit.mollifier S i x y + Dw y) j)
      (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))) := by
    have h1 : IntegrableOn (fun y => currentTest kit.mollifier S i x y j)
        (euclideanBall (latticePoint z₀) (6 * S)) := (hVL2 j).integrable one_le_two
    have h2 : IntegrableOn (fun y => Dw y j) (euclideanBall (latticePoint z₀) (6 * S)) :=
      (hDw j).integrable one_le_two
    exact (h1.add h2).mono_set hQB
  funext j
  rw [hk1 hs, average_apply_eq_integralAverage hint]
  simp only [currentWeight, hs, ite_true]
  unfold integralAverage
  congr 1
  refine integral_congr_ae ?_
  have := ae_restrict_of_ae_restrict_of_subset hQB hae
  filter_upwards [this] with y hy
  rw [hy]

/-- **`currentWeight_bound`** (Section 11): `|a_k| ≤ C S^{1-d}` for the smooth-current weights,
`C = C(d, Φ)`, under the scale margin `10 d r_{n-1} ≤ s_{ν+1}`. -/
theorem currentWeight_bound (kit : Kit d) (hΦ : MollifierSpec kit.mollifier) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ConstructionParams d) (n ν : ℕ) (z : Fin d → ℤ)
      (a : (Fin d → ℤ) → Vec d),
      10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1) →
      IsCurrentWeight p kit n ν z a → ∀ k, vecEuclideanNorm (a k) ≤
        C * substepScale p n (ν + 1) ^ (1 - (d : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_currentWeight_bounds hΦ hd
  refine ⟨d * C, by positivity, fun p n ν z a hSH hcur k => ?_⟩
  obtain ⟨z₀, x, i, -, -, -, hx, hform⟩ := hcur.exists_formula p kit hΦ hd hSH
  have hS := weights_substepScale_pos p n (ν + 1)
  rw [hform k]
  refine (vecEuclideanNorm_le_sum_abs _).trans ?_
  calc _ ≤ ∑ _j : Fin d, C * substepScale p n (ν + 1) ^ (1 - (d : ℝ)) :=
        Finset.sum_le_sum fun j _ => (h hS (latticePoint z₀)
          (measurableSet_cube _ _) _ (cube_subset_euclideanBall hS (rShifted_pos p (n + 1)).le)
          i j x hx).1
    _ = _ := by simp [Finset.sum_const]; ring

/-- **The `x`-Lipschitz version of `currentWeight_bound`** (Section 11, `|∇_x a_W| ≤ C S^{-d}`): with
the centre `z₀` fixed, `x ↦ a_W(x)` is `C S^{-d}`-Lipschitz on `B̄_{2S}(z₀)`. -/
theorem currentWeight_lipschitz (kit : Kit d) (hΦ : MollifierSpec kit.mollifier) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ConstructionParams d) (n ν : ℕ) (z z₀ : Fin d → ℤ) (i : Fin d)
      (k : Fin d → ℤ),
      ∀ x ∈ euclideanClosedBall (latticePoint z₀) (2 * substepScale p n (ν + 1)),
      ∀ x' ∈ euclideanClosedBall (latticePoint z₀) (2 * substepScale p n (ν + 1)),
        vecEuclideanNorm
            (currentWeight kit.mollifier (substepScale p n (ν + 1)) (latticePoint z₀)
                (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))
                (inSelector p n ν (latticePoint z₀) (cellCenter p n z k)) i x' -
              currentWeight kit.mollifier (substepScale p n (ν + 1)) (latticePoint z₀)
                (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))
                (inSelector p n ν (latticePoint z₀) (cellCenter p n z k)) i x) ≤
          C * substepScale p n (ν + 1) ^ (-(d : ℝ)) * vecEuclideanNorm (x' - x) := by
  obtain ⟨C, hC, h⟩ := exists_currentWeight_bounds hΦ hd
  refine ⟨d * C, by positivity, fun p n ν z z₀ i k x hx x' hx' => ?_⟩
  have hS := weights_substepScale_pos p n (ν + 1)
  refine (vecEuclideanNorm_le_sum_abs _).trans ?_
  calc _ ≤ ∑ _j : Fin d, C * substepScale p n (ν + 1) ^ (-(d : ℝ)) * vecEuclideanNorm (x' - x) :=
        Finset.sum_le_sum fun j _ => (h hS (latticePoint z₀)
          (measurableSet_cube _ _) _ (cube_subset_euclideanBall hS (rShifted_pos p (n + 1)).le)
          i j x hx).2 x' hx'
    _ = _ := by simp [Finset.sum_const]; ring

end IsotropicDrift.Construction

end
