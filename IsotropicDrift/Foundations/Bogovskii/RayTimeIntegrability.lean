/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayChangeOfVariables
import IsotropicDrift.Foundations.Bogovskii.RoundKernel
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Time integrability in the round skew homotopy

Section 4 of an earlier version. Off the diagonal, compact
support of the averaging density cuts off the ray in inverse time.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The scalar kernel at fixed source and observation points in
the manuscript's original time variable. -/
@[expose] noncomputable def skewTimeDensity {d : ℕ} (θ : Vec d → ℝ) (x z : Vec d) (t : ℝ) : ℝ :=
  t ^ (d - 2) * ((t - 1) ^ (d + 1))⁻¹ * θ (x + (t - 1)⁻¹ • (x - z))

/-- The time kernel is absolutely integrable off its spatial diagonal. -/
theorem integrableOn_skewTimeDensity {d : ℕ} (hd : 2 ≤ d) {θ : Vec d → ℝ}
    (hθ : Continuous θ) {c x z : Vec d} {R : ℝ} (hR : 0 < R)
    (hθs : ∀ y ∉ euclideanBall c R, θ y = 0) (hxz : x ≠ z) :
    IntegrableOn (skewTimeDensity θ x z) (Ioi 1) := by
  let L := (R + vecEuclideanNorm (x - c)) / vecEuclideanNorm (x - z)
  let F (v : ℝ) := v * (1 + v) ^ (d - 2) * θ (x + v • (x - z))
  let f (t : ℝ) := (t - 1)⁻¹
  let f' (t : ℝ) := -((t - 1) ^ 2)⁻¹
  have hF : Continuous F := by unfold F; fun_prop
  have hFz (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) (hvL : v ∉ Icc 0 L) : F v = 0 := by
    have ho : x + v • (x - z) ∉ euclideanBall c R := by
      intro hy
      have h := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
      have hb := vecEuclideanNorm_add_le (x + v • (x - z) - c) (-(x - c))
      rw [show x + v • (x - z) - c + -(x - c) = v • (x - z) by abel,
        vecEuclideanNorm_smul, vecEuclideanNorm_neg, abs_of_pos hv] at hb
      have hLt : L < v := lt_of_not_ge (fun h => hvL ⟨hv.le, h⟩)
      have hB : R + vecEuclideanNorm (x - c) < v * vecEuclideanNorm (x - z) :=
        (div_lt_iff₀ (vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxz))).mp hLt
      linarith only [hb, hB, h]
    simp only [F, hθs _ ho, mul_zero]
  have hFi : IntegrableOn F (Ioi 0) := by
    have h := hF.continuousOn.integrableOn_Icc (μ := volume) (a := 0) (b := L)
    have h' := (h.integrable_indicator measurableSet_Icc).integrableOn (s := Ioi (0 : ℝ))
    apply h'.congr_fun (fun v hv => ?_) measurableSet_Ioi
    by_cases hvL : v ∈ Icc 0 L
    · rw [indicator_of_mem hvL]
    · rw [indicator_of_notMem hvL, hFz v hv hvL]
  have himage : Set.image f (Ioi (1 : ℝ)) = Ioi (0 : ℝ) := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact inv_pos.mpr (sub_pos.mpr ht)
    · intro hv
      exact ⟨1 + v⁻¹, lt_add_of_pos_right _ (inv_pos.mpr hv), by simp [f]⟩
  have hf : InjOn f (Ioi (1 : ℝ)) := by
    intro a _ b _ hab
    exact sub_left_inj.mp (inv_injective hab)
  have hf' (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) :
      HasDerivWithinAt f (f' t) (Ioi 1) t := by
    have h₁ : HasDerivAt (fun r : ℝ => r - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have he := h₁.inv (sub_pos.mpr ht).ne'
    rw [neg_div, one_div] at he
    exact he.hasDerivWithinAt
  have hT := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hf F).mp
    (himage.symm ▸ hFi)
  apply hT.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have hpos : 0 < t - 1 := sub_pos.mpr ht
  have hp : d + 1 = 2 + 1 + (d - 2) := by omega
  dsimp only [f, f', F, skewTimeDensity, smul_eq_mul]
  rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hpos 2)),
    show 1 + (t - 1)⁻¹ = t / (t - 1) by field_simp; ring, div_pow,
    show (t - 1) ^ (d + 1) = (t - 1) ^ 2 * (t - 1) * (t - 1) ^ (d - 2) by rw [hp, pow_add, pow_succ]]
  field_simp [hpos.ne']

end IsotropicDrift.Foundations.Bogovskii
