/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Strips.PoissonCollar
import IsotropicDrift.Foundations.NewtonForms.CubePoissonForms
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-! # Poisson boundary strip estimates

The paper, Section 15 and
Section 11. The latter cube has side
`2 * H` and the strip has thickness `3 * l`.
-/

public section

open MeasureTheory PDE Set

namespace IsotropicDrift.Foundations.Strips

private theorem sum_integral_coord_sq {d : ℕ} {U S : Set (Vec d)} {G : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) 2 (volumeOn U)) (hSU : S ⊆ U) :
    (∫ x in S, vecNormSq (G x)) = ∑ i, ∫ x in S, G x i ^ 2 := by
  simp only [vecNormSq_eq_sum_sq]
  exact integral_finsetSum _ (fun i _ => ((hG i).mono_measure (Measure.restrict_mono hSU le_rfl)).integrable_sq)

/-- `e.end.strip`, Section 15. -/
theorem exists_cube_poisson_strip_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R t σ : ℝ}, 0 < t → t ≤ R → 1 / 2 ≤ σ →
      let U := cube z R
      let S := cubeBoundaryStrip z R t
      ∀ {h : Vec d → ℝ}, MemLp h 2 (volumeOn U) →
      ∀ φ : H10Function U,
      (∀ ψ : H10Function U,
        σ * (∫ x in U, vecDot (φ.grad x) (ψ.grad x)) = ∫ x in U, h x * ψ.toFun x) →
      Real.sqrt (∫ x in S, vecNormSq (φ.grad x)) +
          t⁻¹ * Real.sqrt (∫ x in S, φ.toFun x ^ 2) ≤
        C * Real.sqrt (t * R) * Real.sqrt (∫ x in U, h x ^ 2) := by
  obtain ⟨C, hC, hslice⟩ := exists_cube_boundary_slice_bounds d
  let D := Real.sqrt ((d : ℝ) * (3 * C))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨(1 + C) * D, mul_nonneg (by linarith only [hC]) hD, ?_⟩
  intro z R t σ ht htR hσ U S h hh φ hφ
  have hR := ht.trans_le htR
  let N := Real.sqrt (∫ x in U, h x ^ 2)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hSU : S ⊆ U := fun _ hx => hx.1
  obtain ⟨H, hHw, hHm, hH, hG⟩ :=
    NewtonForms.exists_cube_dirichlet_poisson_endgame_bounds z hR hσ hh φ hφ
  change Real.sqrt (∑ i, ∑ j, ∫ x in U, H x i j ^ 2) ≤ 2 * N at hH
  change Real.sqrt (∫ x in U, vecNormSq (φ.grad x)) ≤ R * N at hG
  have hcomp (i : Fin d) : (∫ x in S, φ.grad x i ^ 2) ≤ 3 * C * (t * R) * N ^ 2 := by
    let v : H1Function U :=
      ⟨fun x => φ.grad x i, fun x => H x i, φ.gradMemL2 i, hHm i, hHw i⟩
    have hvi : Real.sqrt (∫ x in U, v.toFun x ^ 2) ≤ R * N := by
      refine (Real.sqrt_le_sqrt ?_).trans hG
      rw [sum_integral_coord_sq φ.gradMemL2 Subset.rfl]
      exact Finset.single_le_sum (fun j _ => integral_nonneg fun x => sq_nonneg (φ.grad x j))
        (Finset.mem_univ i)
    have hvg : Real.sqrt (∫ x in U, vecNormSq (v.grad x)) ≤ 2 * N := by
      refine (Real.sqrt_le_sqrt ?_).trans hH
      change (∫ x in U, vecNormSq (H x i)) ≤ _
      rw [sum_integral_coord_sq (U := U) (hHm i) Subset.rfl]
      exact Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg (H x k j))
        (Finset.mem_univ i)
    have hsq : (∫ x in U, v.toFun x ^ 2) ≤ (R * N) ^ 2 :=
      (Real.sqrt_le_left (mul_nonneg hR.le hN)).mp hvi
    have hp := mul_le_mul hvi hvg (Real.sqrt_nonneg _) (mul_nonneg hR.le hN)
    refine ((hslice z ht htR).2 v).trans ?_
    calc
      _ ≤ C * t * (R⁻¹ * (R * N) ^ 2 + (R * N) * (2 * N)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hR.le)) hp)
          (mul_nonneg hC ht.le)
      _ = _ := by field_simp [hR.ne']; ring
  have hmass : Real.sqrt (∫ x in S, vecNormSq (φ.grad x)) ≤ D * Real.sqrt (t * R) * N := by
    apply (Real.sqrt_le_left
      (mul_nonneg (mul_nonneg hD (Real.sqrt_nonneg _)) hN)).mpr
    rw [sum_integral_coord_sq φ.gradMemL2 hSU]
    refine (Finset.sum_le_sum fun i _ => hcomp i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg ht.le hR.le)]
    dsimp only [D]
    rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (by norm_num) hC))]
    ring
  have hval := mul_le_mul_of_nonneg_left ((hslice z ht htR).1 φ) (inv_nonneg.mpr ht.le)
  have he (a : ℝ) : t⁻¹ * (C * t * a) = C * a := by field_simp
  rw [he] at hval
  calc
    _ ≤ (1 + C) * Real.sqrt (∫ x in S, vecNormSq (φ.grad x)) := by linarith only [hval]
    _ ≤ (1 + C) * (D * Real.sqrt (t * R) * N) :=
      mul_le_mul_of_nonneg_left hmass (by linarith only [hC])
    _ = _ := by ring

/-- `e.const.slice`, Section 11. -/
theorem exists_cube_poisson_const_slice_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {H l σ : ℝ}, 0 < l → 40 * l ≤ H →
      σ ∈ Icc (1 / 2 : ℝ) 2 →
      let U := cube z (2 * H)
      let S := cubeBoundaryStrip z (2 * H) (3 * l)
      ∀ {η : Vec d → ℝ}, MemLp η 2 (volumeOn U) →
      ∀ φ : H10Function U,
      (∀ ψ : H10Function U,
        σ * (∫ x in U, vecDot (φ.grad x) (ψ.grad x)) = ∫ x in U, η x * ψ.toFun x) →
      Real.sqrt (∫ x in S, vecNormSq (φ.grad x)) +
          l⁻¹ * Real.sqrt (∫ x in S, φ.toFun x ^ 2) ≤
        C * Real.sqrt (l * H) * Real.sqrt (∫ x in U, η x ^ 2) := by
  obtain ⟨C, hC, hs⟩ := exists_cube_poisson_strip_bound d
  refine ⟨3 * C * Real.sqrt 6, by positivity, ?_⟩
  intro z H l σ hl hH hσ U S η hη φ hφ
  have h := hs z (by positivity : 0 < 3 * l) (by linarith only [hl, hH] : 3 * l ≤ 2 * H)
    hσ.1 hη φ hφ
  change Real.sqrt (∫ x in S, vecNormSq (φ.grad x)) +
    (3 * l)⁻¹ * Real.sqrt (∫ x in S, φ.toFun x ^ 2) ≤
      C * Real.sqrt ((3 * l) * (2 * H)) * Real.sqrt (∫ x in U, η x ^ 2) at h
  have hh : (3 * l) * (2 * H) = 6 * (l * H) := by ring
  have he : (3 * l)⁻¹ * 3 = l⁻¹ := by field_simp
  rw [hh, Real.sqrt_mul (by norm_num : 0 ≤ (6 : ℝ))] at h
  have h3 := mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (3 : ℝ))
  calc
    _ ≤ 3 * (Real.sqrt (∫ x in S, vecNormSq (φ.grad x)) +
        (3 * l)⁻¹ * Real.sqrt (∫ x in S, φ.toFun x ^ 2)) := by
      rw [mul_add, ← mul_assoc 3 ((3 * l)⁻¹), mul_comm 3 ((3 * l)⁻¹), he]
      linarith only [Real.sqrt_nonneg (∫ x in S, vecNormSq (φ.grad x))]
    _ ≤ _ := h3.trans_eq (by ring)

end IsotropicDrift.Foundations.Strips
