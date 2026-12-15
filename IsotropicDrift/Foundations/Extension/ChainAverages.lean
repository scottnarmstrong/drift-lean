/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.CubeAverages
public import IsotropicDrift.Foundations.Extension.ChainOverlap

/-!
# Telescoping the interior means

Section 4 of an earlier version. Compare means along the equal-radius interior
chains using their half-radius overlaps and the cube Poincaré inequality.
-/

public section

open MeasureTheory Set Metric PDE PDE.Gehring

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

private theorem abs_sub_le_sum_steps {N : ℕ} (m : Fin (N + 1) → ℝ) :
    |m 0 - m (Fin.last N)| ≤ ∑ k : Fin N, |m k.castSucc - m k.succ| := by
  have heq : ∑ k : Fin N, (m k.castSucc - m k.succ) = m 0 - m (Fin.last N) := by
    rw [Finset.sum_sub_distrib]
    have h1 := Fin.sum_univ_succ m
    have h2 := Fin.sum_univ_castSucc m
    linarith
  rw [← heq]
  exact Finset.abs_sum_le_sum_abs _ _

/-- The difference of endpoint averages of a chain is bounded by the sum
of the local (L^1) gradient costs. All balls are in the sup metric. -/
theorem abs_average_sub_average_le_cubeChain {N : ℕ} (z : Fin (N + 1) → Vec d)
    {r : ℝ} (hr : 0 < r)
    (hsub : ∀ k, ball (z k) (3 * r / 2) ⊆ V)
    (hstep : ∀ k : Fin N, dist (z k.castSucc) (z k.succ) ≤ r)
    (u : W1pFunction V 1) :
    |integralAverage (ball (z 0) (3 * r / 2)) u.toFun -
      integralAverage (ball (z (Fin.last N)) (3 * r / 2)) u.toFun| ≤
        ((r ^ d)⁻¹ * ((2 : ℝ) ^ d * (Real.sqrt (d : ℝ) * (3 * r)))) *
          ∑ k : Fin N,
            ((∫ x in ball (z k.castSucc) (3 * r / 2), vecEuclideanNorm (u.grad x)) +
             (∫ x in ball (z k.succ) (3 * r / 2), vecEuclideanNorm (u.grad x))) := by
  refine (abs_sub_le_sum_steps
    (fun k => integralAverage (ball (z k) (3 * r / 2)) u.toFun)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hsmall : ball (z k.castSucc) (r / 2) ⊆ ball (z k.castSucc) (3 * r / 2) :=
    ball_subset_ball (by linarith)
  have hshare : ball (z k.castSucc) (r / 2) ⊆ ball (z k.succ) (3 * r / 2) := by
    intro x hx
    rw [mem_ball] at hx ⊢
    have := dist_triangle x (z k.castSucc) (z k.succ)
    linarith [hstep k]
  have h := abs_average_sub_average_le_overlapping_cubes (by positivity : 0 < 3 * r / 2)
    (by positivity : 0 < 3 * r / 2) (half_pos hr) (hsub k.castSucc) (hsub k.succ)
    hsmall hshare u
  have hr1 : 2 * (r / 2) = r := by ring
  have hr2 : 2 * (3 * r / 2) = 3 * r := by ring
  rw [hr1, hr2] at h
  exact h.trans_eq (by ring)

/-- Connect means on two possibly larger endpoint cubes by a fixed-radius
interior chain, charging every step to one containing interior region. -/
theorem abs_average_sub_average_le_of_cubeChain {N : ℕ} (z : Fin (N + 1) → Vec d)
    {r R₀ R₁ : ℝ} (hr : 0 < r) (hR₀ : r / 2 ≤ R₀) (hR₁ : r / 2 ≤ R₁)
    {D : Set (Vec d)} (hD : D ⊆ V) (h₀ : ball (z 0) R₀ ⊆ D)
    (h₁ : ball (z (Fin.last N)) R₁ ⊆ D)
    (hsub : ∀ k, ball (z k) (3 * r / 2) ⊆ D)
    (hstep : ∀ k : Fin N, dist (z k.castSucc) (z k.succ) ≤ r)
    (u : W1pFunction V 1) :
    |integralAverage (ball (z 0) R₀) u.toFun -
      integralAverage (ball (z (Fin.last N)) R₁) u.toFun| ≤
      (r ^ d)⁻¹ * ((2 : ℝ) ^ d * Real.sqrt (d : ℝ)) *
        (2 * R₀ + 2 * R₁ + (6 * N + 6) * r) *
        ∫ x in D, vecEuclideanNorm (u.grad x) := by
  let f := fun x => vecEuclideanNorm (u.grad x)
  let I := ∫ x in D, f x
  let c := (r ^ d)⁻¹ * ((2 : ℝ) ^ d * Real.sqrt (d : ℝ))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hI : 0 ≤ I := integral_nonneg fun _ => vecEuclideanNorm_nonneg _
  have hM {T : Set (Vec d)} (hT : T ⊆ D) : (∫ x in T, f x) ≤ I := by
    have hF : IntegrableOn f V := memLp_one_iff_integrable.mp u.gradMemLp.memLp_vecEuclideanNorm
    exact setIntegral_mono_set (hF.mono_set hD)
      (Filter.Eventually.of_forall fun _ => vecEuclideanNorm_nonneg _) hT.eventuallySubset
  have hpair (j : Fin (N + 1)) {R : ℝ} (hR : r / 2 ≤ R) (hRD : ball (z j) R ⊆ D) :
      |integralAverage (ball (z j) R) u.toFun -
        integralAverage (ball (z j) (3 * r / 2)) u.toFun| ≤ c * (2 * R + 3 * r) * I := by
    have hRp : 0 < R := (half_pos hr).trans_le hR
    have h := abs_average_sub_average_le_overlapping_cubes hRp
      (by positivity : 0 < 3 * r / 2) (half_pos hr) (hRD.trans hD) ((hsub j).trans hD)
      (ball_subset_ball hR) (ball_subset_ball (by linarith)) u
    have hr1 : 2 * (r / 2) = r := by ring
    have hr2 : 2 * (3 * r / 2) = 3 * r := by ring
    rw [hr1, hr2] at h
    calc
      _ ≤ ((r ^ d)⁻¹ * ((2 : ℝ) ^ d * (Real.sqrt (d : ℝ) * (2 * R)))) * I +
          ((r ^ d)⁻¹ * ((2 : ℝ) ^ d * (Real.sqrt (d : ℝ) * (3 * r)))) * I := by
        refine h.trans ?_
        have ha := mul_le_mul_of_nonneg_left (hM hRD)
          (show 0 ≤ (r ^ d)⁻¹ * ((2 : ℝ) ^ d * (Real.sqrt (d : ℝ) * (2 * R))) by positivity)
        have hb := mul_le_mul_of_nonneg_left (hM (hsub j))
          (show 0 ≤ (r ^ d)⁻¹ * ((2 : ℝ) ^ d * (Real.sqrt (d : ℝ) * (3 * r))) by positivity)
        simpa only [mul_assoc] using add_le_add ha hb
      _ = _ := by dsimp only [c]; ring
  have hsteps : ∑ k : Fin N, ((∫ x in ball (z k.castSucc) (3 * r / 2), f x) +
      ∫ x in ball (z k.succ) (3 * r / 2), f x) ≤ (N : ℝ) * (I + I) := by
    calc
      _ ≤ ∑ _k : Fin N, (I + I) := Finset.sum_le_sum fun k _ =>
        add_le_add (hM (hsub k.castSucc)) (hM (hsub k.succ))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmiddle := (abs_average_sub_average_le_cubeChain z hr (fun k => (hsub k).trans hD) hstep u).trans
    (mul_le_mul_of_nonneg_left hsteps (by positivity))
  let a := integralAverage (ball (z 0) R₀) u.toFun
  let b := integralAverage (ball (z 0) (3 * r / 2)) u.toFun
  let e := integralAverage (ball (z (Fin.last N)) (3 * r / 2)) u.toFun
  let g := integralAverage (ball (z (Fin.last N)) R₁) u.toFun
  have hm : |b - e| ≤ c * (6 * N * r) * I := hmiddle.trans_eq (by dsimp only [c]; ring)
  change |a - g| ≤ _
  calc
    _ ≤ |a - b| + |b - e| + |g - e| := by
      rw [abs_sub_comm g e, add_assoc]
      exact (abs_sub_le a b g).trans (add_le_add_right (abs_sub_le b e g) _)
    _ ≤ c * (2 * R₀ + 3 * r) * I + c * (6 * N * r) * I + c * (2 * R₁ + 3 * r) * I :=
      add_le_add (add_le_add (hpair 0 hR₀ h₀) hm) (hpair (Fin.last N) hR₁ h₁)
    _ = _ := by dsimp only [c, I, f]; ring

end IsotropicDrift.Foundations.Extension
