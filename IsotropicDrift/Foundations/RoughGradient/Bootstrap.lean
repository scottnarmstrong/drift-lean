/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Ambient.MatrixPerturbation
import IsotropicDrift.Foundations.RoughGradient.BootstrapStep

/-! # The gradient bootstrap for equations with rough coefficients

The iteration in the "Bootstrap" step of the proof of Lemma `l.rough`(ii)
(Section 6): the exponents `p_k = 2d / (d - k)` and radii
`s_k = 1/2 - k / (4 (d - 1))`, `0 ≤ k ≤ d - 1`, lead from `H¹` on the ball of radius `1/2`
to `∇v ∈ L^{2d}` on the ball of radius `1/4`.
-/

public section

namespace IsotropicDrift.Foundations.RoughGradient

open MeasureTheory PDE
open scoped ENNReal

variable {d : ℕ}

/-- The gradient estimate for the normalized equation
`-∇ · a∇v + e · ∇v = ∇ · F + f` on the ball of radius `1/2`. -/
theorem exists_memLp_grad_normalized (hd : 3 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ a : Vec d → Mat d,
        (∀ i j, AEStronglyMeasurable (fun x => a x i j) volume) →
        (∀ᵐ x ∂volume, IsMatrixPerturbationLE δ (a x) 1) →
        ∀ e F : Vec d → Vec d,
          (∀ i, MemLp (fun x => e x i) (ENNReal.ofReal (2 * d))
            (volumeOn (euclideanBall (0 : Vec d) (1 / 2)))) →
          (∀ i, MemLp (fun x => F x i) (ENNReal.ofReal (2 * d))
            (volumeOn (euclideanBall (0 : Vec d) (1 / 2)))) →
          ∀ f : Vec d → ℝ,
            MemLp f (ENNReal.ofReal d) (volumeOn (euclideanBall (0 : Vec d) (1 / 2))) →
            ∀ v : H1Function (euclideanBall (0 : Vec d) (1 / 2)),
              (∀ φ : WeakTestFunction (euclideanBall (0 : Vec d) (1 / 2)),
                ∫ x in euclideanBall (0 : Vec d) (1 / 2),
                    vecDot (matVecMul (a x) (v.grad x)) (φ.grad x) =
                  -(∫ x in euclideanBall (0 : Vec d) (1 / 2), vecDot (F x) (φ.grad x)) +
                    ∫ x in euclideanBall (0 : Vec d) (1 / 2),
                      (f x - vecDot (e x) (v.grad x)) * φ x) →
              ∀ i, MemLp (fun x => v.grad x i) (ENNReal.ofReal (2 * d))
                (volumeOn (euclideanBall (0 : Vec d) (1 / 4))) := by
  obtain ⟨δ, hδ0, hδhalf, step⟩ := exists_bootstrap_step hd
  refine ⟨δ, hδ0, hδhalf, ?_⟩
  intro a ha hδ e F he hF f hf v heq
  have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- the iteration
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith only [h3]
  set s : ℕ → ℝ := fun k => 1 / 2 - k / (4 * ((d : ℝ) - 1)) with hs
  set P : ℕ → ℝ := fun k => 2 * d / ((d : ℝ) - k) with hP
  have hiter (k : ℕ) (hk : k ≤ d - 1) :
      MemLp v.toFun (ENNReal.ofReal (P k)) (volumeOn (euclideanBall (0 : Vec d) (s k))) ∧
        ∀ i, MemLp (fun x => v.grad x i) (ENNReal.ofReal (P k))
          (volumeOn (euclideanBall (0 : Vec d) (s k))) := by
    induction k with
    | zero =>
      have hP0 : ENNReal.ofReal (P 0) = 2 := by
        have : P 0 = 2 := by
          simp only [hP, Nat.cast_zero, sub_zero]
          field_simp
        rw [this, ENNReal.ofReal_ofNat]
      have hs0 : s 0 = 1 / 2 := by simp [hs]
      rw [hP0, hs0]
      exact ⟨v.memL2, v.gradMemL2⟩
    | succ k ih =>
      obtain ⟨hv, hgv⟩ := ih (by omega)
      have hkd : (k : ℝ) + 2 ≤ d := by exact_mod_cast (show k + 2 ≤ d by omega)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hdk : (0 : ℝ) < (d : ℝ) - k := by linarith only [hkd]
      have hdk1 : (0 : ℝ) < (d : ℝ) - (k + 1) := by linarith only [hkd]
      have hdk2 : (0 : ℝ) < (d : ℝ) - k + 1 := by linarith only [hkd]
      have hsk : s (k + 1) < s k := by
        simp only [hs, Nat.cast_add, Nat.cast_one]
        have : (k : ℝ) / (4 * ((d : ℝ) - 1)) < ((k : ℝ) + 1) / (4 * ((d : ℝ) - 1)) :=
          div_lt_div_of_pos_right (lt_add_one _) (by positivity)
        linarith only [this]
      have hskhalf : s k ≤ 1 / 2 := by
        have : 0 ≤ (k : ℝ) / (4 * ((d : ℝ) - 1)) := div_nonneg hk0 (by positivity)
        simp only [hs]
        linarith only [this]
      have hskpos : 0 < s (k + 1) := by
        have : ((k : ℝ) + 1) / (4 * ((d : ℝ) - 1)) ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]
          linarith only [hkd]
        simp only [hs, Nat.cast_add, Nat.cast_one]
        linarith only [this]
      refine step a ha hδ e F he hF f hf v heq (P k) (P (k + 1))
        (2 * d / ((d : ℝ) - k + 1)) (s k) (s (k + 1)) ?_ ?_ ?_ ?_ ?_ hskpos hsk hskhalf hv hgv
      · simp only [hP]
        rw [le_div_iff₀ hdk]
        linarith only [hk0]
      · simp only [hP, Nat.cast_add, Nat.cast_one]
        rw [le_div_iff₀ hdk1]
        linarith only [hk0]
      · simp only [hP, Nat.cast_add, Nat.cast_one]
        rw [div_le_iff₀ hdk1]
        have : (1 : ℝ) ≤ (d : ℝ) - (k + 1) := by linarith only [hkd]
        exact le_mul_of_one_le_right (by positivity) this
      · simp only [hP, Nat.cast_add, Nat.cast_one, inv_div]
        field_simp
        ring
      · simp only [hP, inv_div]
        field_simp
  have hlast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hPlast : P (d - 1) = 2 * d := by
    simp only [hP, hlast, sub_sub_cancel, div_one]
  have hslast : s (d - 1) = 1 / 4 := by
    simp only [hs, hlast]
    field_simp
    ring
  intro i
  have := (hiter (d - 1) le_rfl).2 i
  rwa [hPlast, hslast] at this

end IsotropicDrift.Foundations.RoughGradient
