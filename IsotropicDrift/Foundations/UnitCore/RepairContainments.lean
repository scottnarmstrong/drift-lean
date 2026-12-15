/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.UnitCore.RepairGeometry

/-!
# Containment of the repair collars

The core and candidate inclusions and separations in Section 13, imply the collar inclusions used by the conductor
argument in the paper.
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations.UnitCore

variable {d N J : ℕ}

private theorem ball_le_ball {c x : Vec d} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hx : x ∈ euclideanBall c a) : x ∈ euclideanBall c b :=
  euclideanBall_mono ha.le hab hx

private theorem closed_le_closed {c x : Vec d} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : x ∈ euclideanClosedBall c a) : x ∈ euclideanClosedBall c b := by
  exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (ha.trans hab)).mpr
    (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le ha).mp hx).trans hab)

/-- The original and padded conductors lie inside the repair ball.
The outer candidate collar misses all original cores, and the whole
4-radius neighborhood of a core misses all other cores. -/
theorem repair_collar_containments {z : Vec d} {R sCore A Q : ℝ} (hR : 0 < R)
    (hCore : 4 < sCore) (hA : 1 ≤ A) (hQ : 5 * A ≤ Q)
    (y : Fin N → Vec d) (ρ : Fin N → ℝ) (c : Fin J → Vec d) (t : Fin J → ℝ)
    (f : Fin N → Fin J) (hρ : ∀ i, 0 < ρ i) (ht : ∀ j, 0 < t j)
    (hcore : ∀ i, euclideanBall (y i) (sCore * ρ i) ⊆ euclideanClosedBall (c (f i)) (t (f i)))
    (hcand : ∀ j, euclideanClosedBall (c j) (4 * (A * t j)) ⊆ euclideanClosedBall z R)
    (hsep₁ : ∀ i j, i ≠ j → 6 * (ρ i + ρ j) < vecEuclideanNorm (y i - y j))
    (hsep₂ : ∀ j k, j ≠ k → Q * (t j + t k) < vecEuclideanNorm (c j - c k)) :
    let W := euclideanBall z (2 * R)
    let H := fun i => euclideanClosedBall (y i) (3.5 * ρ i)
    let G := fun j => euclideanClosedBall (c j) (4 * (A * t j))
    let Ω := W \ ⋃ i, H i
    (∀ i, H i ⊆ G (f i)) ∧ (∀ j, G j ⊆ W) ∧
    (∀ i, euclideanClosedBall (y i) (4 * ρ i) ⊆ W) ∧
    (Pairwise fun i j => Disjoint (H i) (H j)) ∧
    (∀ i, euclideanBall (y i) (1.14 * (3.501 * ρ i)) \
      euclideanClosedBall (y i) (3.501 * ρ i) ⊆ Ω) ∧
    (∀ j, euclideanBall (c j) (1.14 * (4.01 * (A * t j))) ⊆ W) ∧
    (∀ j, euclideanBall (c j) (1.14 * (4.01 * (A * t j))) \
      euclideanClosedBall (c j) (4.01 * (A * t j)) ⊆ Ω) := by
  intro W H G Ω
  have hCore₀ : 0 < sCore := (by norm_num : (0 : ℝ) < 4).trans hCore
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hAt (j : Fin J) : 0 < A * t j := mul_pos hA₀ (ht j)
  have htAt (j : Fin J) : t j ≤ A * t j := le_mul_of_one_le_left (ht j).le hA
  have h4G (i : Fin N) : euclideanClosedBall (y i) (4 * ρ i) ⊆ G (f i) := by
    intro x hx
    have hρi := hρ i
    have hs := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity : 0 ≤ 4 * ρ i)).mp hx
    have hCore' := mul_lt_mul_of_pos_right hCore (hρ i)
    exact closed_le_closed (ht _).le (by linarith only [htAt (f i), hAt (f i)])
      (hcore i ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr (hs.trans_lt hCore')))
  have hGW (j : Fin J) : G j ⊆ W := by
    intro x hx
    exact euclideanClosedBall_subset_euclideanBall hR.le (by linarith only [hR]) (hcand j hx)
  have h4W (i : Fin N) := (h4G i).trans (hGW (f i))
  have hHG (i : Fin N) : H i ⊆ G (f i) :=
    fun _ hx => h4G i (closed_le_closed (mul_nonneg (by norm_num) (hρ i).le) (by linarith only [hρ i]) hx)
  have hdisj : Pairwise fun i j => Disjoint (H i) (H j) := by
    intro i j hij
    apply (core_neighborhood_disjoint hρ hsep₁ hij).mono_left
    exact fun _ hx => closed_le_closed (mul_nonneg (by norm_num) (hρ i).le) (by linarith only [hρ i]) hx
  have hcover (j : Fin J) : euclideanBall (c j) (1.14 * (4.01 * (A * t j))) ⊆ W := by
    intro x hx
    have hj := hAt j
    exact enlargement_subset_repairBall (show 0 < 4 * (A * t j) by positivity) hR (hcand j)
      (ball_le_ball (by positivity) (by linarith only [hAt j]) hx)
  refine ⟨hHG, hGW, h4W, hdisj, ?_, hcover, ?_⟩
  · intro i x hx
    have hρi := hρ i
    have hx₄ := (padded_core_collar_subset (hρ i) hx).1
    refine ⟨h4W i hx₄, fun ht₀ => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht₀
    by_cases hij : i = j
    · subst j
      exact hx.2 (closed_le_closed (by positivity) (by linarith only [hρ i]) hj)
    · exact Set.disjoint_left.mp (core_neighborhood_disjoint hρ hsep₁ hij) hx₄ hj
  · intro j x hx
    refine ⟨hcover j hx.1, fun ht₀ => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht₀
    by_cases hji : j = f i
    · subst j
      have hj := hAt (f i)
      exact hx.2 (closed_le_closed (by positivity) (by linarith only [hj]) (hHG i hi))
    · have hρi := hρ i
      have hj := hAt j
      have htj := ht j
      have hti := ht (f i)
      have hy := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (ht (f i)).le).mp
        (hcore i (by
          have hrad := mul_lt_mul_of_pos_right hCore (hρ i)
          have hi' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le
            (show 0 ≤ 3.5 * ρ i by positivity)).mp hi
          exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr
            (by linarith only [hi', hrad, hρ i])))
      have hx' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hx.1
      have htri := vecEuclideanNorm_add_le (c j - x) (x - c (f i))
      rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm (c j) x] at htri
      have hsep := hsep₂ j (f i) hji
      have hm := mul_le_mul_of_nonneg_right hQ (show 0 ≤ t j + t (f i) by positivity)
      have he : 5 * A * (t j + t (f i)) = 5 * (A * t j) + 5 * (A * t (f i)) := by ring
      rw [he] at hm
      linarith only [htri, hsep, hm, hx', hy, hAt j, htAt (f i), hAt (f i)]

end IsotropicDrift.Foundations.UnitCore
