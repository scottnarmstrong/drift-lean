/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Geometry of the child comparison balls

A parent samples a child on a much larger allowed ball. At the same time,
the buffer and same-generation separation exclude obstacles of that
generation and above from the double child.
-/

public section

open PDE Set
open scoped NNReal

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda Construction

variable {d : ℕ}

private theorem norm_lt_of_roundInfDist_lt {x c : Vec d} {a q : ℝ}
    (ha : 0 < a) (h : roundInfDist x (eBall c a) < q) :
    vecEuclideanNorm (x - c) < q + a := by
  have hc : c ∈ eBall c a := by
    rw [eBall_eq_roundBall c ha]
    exact center_mem_euclideanBall c ha
  obtain ⟨_, ⟨z, hz, rfl⟩, hdist⟩ := (Metric.infDist_lt_iff
    ⟨_, mem_image_of_mem Internal.toHilbert hc⟩).1 h
  rw [dist_toHilbert_eq] at hdist
  exact (norm_sub_triangle x z c).trans_lt (add_lt_add hdist hz)

/-- The bounds in Section 8. The input `L` is the sublist of
balls meeting the double parent. The buffer gives the quantitative
exclusion of the enlarged pair off `V` (Section 7). The inequalities
for a retained ball and its assigned member are those of Section 8.
The order of radii and the separation are `e.grad.geo` (Section 8). -/
theorem child_geometry (hd : 3 ≤ d) (n : ℕ) (y x : Vec d) (R : ℝ)
    (hx : x ∈ eBall y R) (L : Set (LBall d)) (B : LBall d) (hB : B ∈ L)
    (hpos : ∀ D ∈ L, 0 < D.radius)
    (hmeets : ∀ D ∈ L, (D.ball ∩ eBall y (2 * R)).Nonempty)
    (hbuffer : ∀ D ∈ L, eBall D.center ((1 + muStage d n / 4) * D.radius) ⊆
      ({x}ᶜ : Set (Vec d)))
    (horder : ∀ D ∈ L, B.label.generation < D.label.generation → B.radius ≤ D.radius)
    (hsep : ∀ D ∈ L, D ≠ B → D.label.generation = B.label.generation →
      (6 * (cRad d * cAttach d) + 2) * (B.radius + D.radius) ≤
        vecEuclideanNorm (B.center - D.center))
    (I : Finset (LBall d))
    (hret : ∀ A ∈ I, 0 < A.radius ∧ ∃ D ∈ L,
      A.radius ≤ 2 * (cRad d * cAttach d) * D.radius ∧
      vecEuclideanNorm (A.center - D.center) ≤ 3 * (cRad d * cAttach d) * D.radius) :
    let Cₐ := cRad d * cAttach d
    let t := muStage d n * B.radius / 2000
    let l := obstacleCutoff I LBall.center LBall.radius
    vecEuclideanNorm (x - B.center) < 6 * Cₐ * B.radius →
    (∀ D ∈ L, vecEuclideanNorm (x - D.center) < 6 * Cₐ * D.radius → D.radius ≤ B.radius) →
    eBall x t ⊆ eBall y (1.5 * R) ∧
    eBall x (10 * t) ⊆ eBall y (2 * R) ∧
    (∀ D ∈ L, (D.ball ∩ eBall x (10 * t)).Nonempty → D.label.generation < B.label.generation) ∧
    ∀ z ∈ eBall x t, (l z : ℝ) ≤ Cₐ * B.radius / 200 ∧
      (l z : ℝ) < Cₐ * B.radius ∧ eBall x (10 * t) ⊆ eBall z (Cₐ * B.radius) := by
  dsimp only
  intro hnear hmax
  let Cₐ := cRad d * cAttach d
  let μ := muStage d n
  let t := μ * B.radius / 2000
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hμpow : 1 ≤ (2 * (d : ℝ)) ^ (n + 10) := one_le_pow₀ (by linarith only [hd'])
  have hμ₀ : 0 < μ := inv_pos.mpr (zero_lt_one.trans_le hμpow)
  have hμ₁ : μ ≤ 1 := inv_le_one_of_one_le₀ hμpow
  have hCr : 1 ≤ cRad d := by
    unfold cRad
    linarith only [show (0 : ℝ) ≤ 12 ^ d by positivity]
  have hCa : 1 ≤ Cₐ := by
    apply one_le_mul_of_one_le_of_one_le hCr
    unfold cAttach mAttach
    exact one_le_pow₀ (by linarith only [Real.sqrt_nonneg (2 * ((d : ℝ) + 1))])
  have hb := hpos B hB
  have ht : 0 < t := by dsimp only [t]; positivity
  have htb : t ≤ B.radius / 2000 := by
    have h := mul_le_mul_of_nonneg_right hμ₁ hb.le
    rw [one_mul] at h
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hbuf (D : LBall d) (hD : D ∈ L) :
      D.radius + μ * D.radius / 4 ≤ vecEuclideanNorm (x - D.center) := by
    have h := fun h => (hbuffer D hD h : x ∉ ({x} : Set (Vec d))) (mem_singleton x)
    change ¬vecEuclideanNorm (x - D.center) < (1 + μ / 4) * D.radius at h
    linarith only [le_of_not_gt h]
  have hdist : vecEuclideanNorm (x - y) < R := hx
  obtain ⟨v, hvB, hvy⟩ := hmeets B hB
  have hvB' : vecEuclideanNorm (v - B.center) < B.radius := hvB
  have hvy' : vecEuclideanNorm (v - y) < 2 * R := hvy
  have hvx : vecEuclideanNorm (x - v) < 3 * R := by
    apply (norm_sub_triangle x y v).trans_lt
    rw [vecEuclideanNorm_sub_comm y v]
    linarith only [hdist, hvy']
  have hsmall : 500 * t < 3 * R := by
    linarith only [hbuf B hB, norm_sub_triangle x v B.center, hvB', hvx,
      show 500 * t = μ * B.radius / 4 by dsimp only [t]; ring]
  change eBall x t ⊆ eBall y (1.5 * R) ∧ eBall x (10 * t) ⊆ eBall y (2 * R) ∧
    (∀ D ∈ L, (D.ball ∩ eBall x (10 * t)).Nonempty → D.label.generation < B.label.generation) ∧
    ∀ z ∈ eBall x t, (obstacleCutoff I LBall.center LBall.radius z : ℝ) ≤ Cₐ * B.radius / 200 ∧
      (obstacleCutoff I LBall.center LBall.radius z : ℝ) < Cₐ * B.radius ∧
      eBall x (10 * t) ⊆ eBall z (Cₐ * B.radius)
  refine ⟨eBall_subset_of_norm_add_le (by linarith only [hdist, hsmall, ht]),
    eBall_subset_of_norm_add_le (by linarith only [hdist, hsmall, ht]), ?_, ?_⟩
  · intro D hD hchild
    obtain ⟨w, hwD, hwx⟩ := hchild
    have hwD' : vecEuclideanNorm (w - D.center) < D.radius := hwD
    have hwx' : vecEuclideanNorm (w - x) < 10 * t := hwx
    have hDx : vecEuclideanNorm (x - D.center) < D.radius + 10 * t := by
      apply (norm_sub_triangle x w D.center).trans_lt
      rw [vecEuclideanNorm_sub_comm x w]
      linarith only [hwD', hwx']
    have hrlt : D.radius < B.radius := by
      by_contra! hre
      have h := mul_le_mul_of_nonneg_left hre hμ₀.le
      linarith only [hDx, hbuf D hD, h, ht, show μ * B.radius = 2000 * t by dsimp only [t]; ring]
    have hne : D ≠ B := fun he => (lt_irrefl _ (he ▸ hrlt))
    rcases lt_trichotomy D.label.generation B.label.generation with hk | hk | hk
    · exact hk
    · exfalso
      have hs := hsep D hD hne hk
      rw [mul_add, add_mul, add_mul] at hs
      have htri := norm_sub_triangle B.center x D.center
      rw [vecEuclideanNorm_sub_comm B.center x] at htri
      have hCD : D.radius ≤ 6 * Cₐ * D.radius :=
        le_mul_of_one_le_left (hpos D hD).le (by linarith only [hCa])
      linarith only [hs, htri, hnear, hDx, htb, hb, hCD, hpos D hD]
    · exact False.elim (not_le_of_gt hrlt (horder D hD hk))
  · intro z hz
    have hzx : vecEuclideanNorm (z - x) < t := hz
    have hCb : B.radius ≤ Cₐ * B.radius := le_mul_of_one_le_left hb.le hCa
    have hCb₀ : 0 < Cₐ * B.radius := hb.trans_le hCb
    have hcut : (obstacleCutoff I LBall.center LBall.radius z : ℝ) ≤ Cₐ * B.radius / 200 := by
      apply (NNReal.coe_le_coe.mpr (Finset.sup_le ?_)).trans_eq
        (Real.coe_toNNReal _ (by positivity))
      intro A hA
      obtain ⟨ha, D, hD, hAD, hc⟩ := hret A hA
      let e := ((1 / 50 : ℝ) * A.radius - roundInfDist z A.ball) / 8
      change Real.toNNReal e ≤ Real.toNNReal (Cₐ * B.radius / 200)
      apply Real.toNNReal_mono
      by_cases he : 0 < e
      · have hinf : roundInfDist z A.ball < A.radius / 50 := by dsimp only [e] at he; linarith only [he]
        have hza := norm_lt_of_roundInfDist_lt ha hinf
        have htri := norm_sub_triangle x z D.center
        rw [vecEuclideanNorm_sub_comm x z] at htri
        have htri' := norm_sub_triangle z A.center D.center
        have hrD : D.radius ≤ B.radius := by
          by_contra! hlarge
          have htD := htb.trans (div_le_div_of_nonneg_right hlarge.le (by norm_num))
          have hCD : D.radius ≤ Cₐ * D.radius := le_mul_of_one_le_left (hpos D hD).le hCa
          exact (not_le_of_gt hlarge) (hmax D hD
            (by linarith only [htri, htri', hza, hzx, hAD, hc, htD, hCD, hpos D hD]))
        have hcD := mul_le_mul_of_nonneg_left hrD (show 0 ≤ 2 * Cₐ by linarith only [hCa])
        have hnonneg : 0 ≤ roundInfDist z A.ball := Metric.infDist_nonneg
        dsimp only [e]
        linarith only [hAD, hcD, hnonneg]
      · linarith only [le_of_not_gt he, hCb₀]
    refine ⟨hcut, hcut.trans_lt (by linarith only [hCb₀]), eBall_subset_of_norm_add_le ?_⟩
    rw [vecEuclideanNorm_sub_comm x z]
    linarith only [hzx, htb, hCb, hb]

end IsotropicDrift.Foundations.GradientCore

end
