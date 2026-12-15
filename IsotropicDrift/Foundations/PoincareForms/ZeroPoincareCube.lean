/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.TriadicCube
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.PoincareForms.ZeroPoincare
import IsotropicDrift.Foundations.PoincareForms.ZeroTrace
import PDEFoundation.Measure.LpPower

/-! # Poincaré's inequality for `H¹₀`, on cubes

The `H¹₀` and cube forms of `exists_poincare_zeroBoundary`, the energy estimate
`‖v‖_{L̲²} ≤ C R² κ⁻¹ ‖F‖_{L̲²}` and its `3^{2m}` form on triadic cubes
(Section 5).
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set
open scoped ENNReal

/-- Poincaré for `H¹₀` of an open set of Euclidean diameter at most `D`. -/
theorem exists_poincare_h10 (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → ∀ D : ℝ,
      HasEuclideanDiameterLE U D → ∀ u : H10Function U,
        eLpNorm u.toH1Function.toFun 2 (volume.restrict U) ≤
          ENNReal.ofReal (C * D) *
            eLpNorm (fun x => vecEuclideanNorm (u.toH1Function.grad x)) 2
              (volume.restrict U) := by
  obtain ⟨C, hC, h⟩ := exists_poincare_zeroBoundary d hd
  refine ⟨C, hC, fun U hU D hD u => ?_⟩
  have := h 2 one_le_two U hU D hD (toW1pTwo u.toH1Function)
    (hasSupportedSmoothApproximation_toW1pTwo u)
  simpa only [toW1pTwo_toFun, toW1pTwo_grad, ENNReal.ofReal_ofNat] using this

/-- Zero-boundary Poincaré on open subsets of a cube of side `R`, uniformly in
the exponent. -/
theorem exists_poincare_zeroBoundary_subset_cube (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → ∀ (x : Vec d) (R : ℝ), 0 < R →
      ∀ (U : Set (Vec d)), IsOpen U → U ⊆ cube x R →
      ∀ u : W1pFunction U (ENNReal.ofReal p), u.HasSupportedSmoothApproximation →
        eLpNorm u.toFun (ENNReal.ofReal p) (volume.restrict U) ≤
          ENNReal.ofReal (C * R) *
            eLpNorm (fun y => vecEuclideanNorm (u.grad y)) (ENNReal.ofReal p)
              (volume.restrict U) := by
  obtain ⟨C, hC, h⟩ := exists_poincare_zeroBoundary d hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  refine ⟨C * Real.sqrt d, mul_pos hC hs, fun p hp x R hR U hU hsub u hu => ?_⟩
  rw [mul_assoc]
  exact h p hp U hU _ (fun y hy z hz => hasEuclideanDiameterLE_cube x hR (hsub hy) (hsub hz))
    u hu

/-- Zero-boundary Poincaré on a cube in the underlined norms. -/
theorem exists_poincare_zeroBoundary_cube_avg (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → ∀ (x : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (cube x R) (ENNReal.ofReal p), u.HasSupportedSmoothApproximation →
        avgLpNorm (ENNReal.ofReal p) (cube x R) u.toFun ≤
          ENNReal.ofReal (C * R) *
            avgLpNorm (ENNReal.ofReal p) (cube x R)
              (fun y => vecEuclideanNorm (u.grad y)) := by
  obtain ⟨C, hC, h⟩ := exists_poincare_zeroBoundary_subset_cube d hd
  refine ⟨C, hC, fun p hp x R hR u hu => ?_⟩
  exact avgLpNorm_le_mul_of_eLpNorm_le (volume_cube_lt_top x hR).ne
    (h p hp x R hR _ (isOpen_cube x R) Subset.rfl u hu)

/-- `H¹₀` Poincaré on a cube in the underlined `L²` norms. -/
theorem exists_poincare_h10_cube_avg (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (R : ℝ), 0 < R → ∀ u : H10Function (cube x R),
      avgLpNorm 2 (cube x R) u.toH1Function.toFun ≤
        ENNReal.ofReal (C * R) *
          avgLpNorm 2 (cube x R) (fun y => vecEuclideanNorm (u.toH1Function.grad y)) := by
  obtain ⟨C, hC, h⟩ := exists_poincare_zeroBoundary_cube_avg d hd
  refine ⟨C, hC, fun x R hR u => ?_⟩
  have := h 2 one_le_two x R hR (toW1pTwo u.toH1Function)
    (hasSupportedSmoothApproximation_toW1pTwo u)
  simpa only [toW1pTwo_toFun, toW1pTwo_grad, ENNReal.ofReal_ofNat] using this

private theorem le_of_energy {a g f L κ : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f)
    (hκ : 0 < κ) (hP : a ≤ L * g) (hE : κ * g ^ 2 ≤ f * a) :
    a ≤ L ^ 2 / κ * f := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    positivity
  have h2 : a ^ 2 ≤ L ^ 2 * g ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ha hP 2
  have h3 : κ * a ^ 2 ≤ L ^ 2 * (f * a) :=
    calc κ * a ^ 2 ≤ κ * (L ^ 2 * g ^ 2) := mul_le_mul_of_nonneg_left h2 hκ.le
      _ = L ^ 2 * (κ * g ^ 2) := by ring
      _ ≤ L ^ 2 * (f * a) := mul_le_mul_of_nonneg_left hE (sq_nonneg L)
  have h4 : (κ * a) * a ≤ (L ^ 2 * f) * a := by
    calc (κ * a) * a = κ * a ^ 2 := by ring
      _ ≤ L ^ 2 * (f * a) := h3
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_right h4 h
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm]
  exact h5

/-- The energy estimate on a cube: if `κ ‖∇v‖² ≤ ∫ F v` for `v ∈ H¹₀(Q)`, then
`‖v‖_{L̲²(Q)} ≤ C R² κ⁻¹ ‖F‖_{L̲²(Q)}`. -/
theorem exists_cube_h10_energy_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (R : ℝ), 0 < R → ∀ κ : ℝ, 0 < κ →
      ∀ (v : H10Function (cube x R)) (F : Vec d → ℝ),
        MemLp F 2 (volume.restrict (cube x R)) →
        (κ * ∫ y in cube x R, vecNormSq (v.toH1Function.grad y)) ≤
          (∫ y in cube x R, F y * v.toH1Function.toFun y) →
        avgLpNorm 2 (cube x R) v.toH1Function.toFun ≤
          ENNReal.ofReal (C * R ^ 2 / κ) * avgLpNorm 2 (cube x R) F := by
  obtain ⟨C, hC, h⟩ := exists_poincare_h10 d hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  refine ⟨(C * Real.sqrt d) ^ 2, by positivity, fun x R hR κ hκ v F hF hE => ?_⟩
  refine avgLpNorm_le_mul_of_eLpNorm_le (volume_cube_lt_top x hR).ne ?_
  set μ := volume.restrict (cube x R)
  set u := v.toH1Function.toFun
  set G := fun y => vecEuclideanNorm (v.toH1Function.grad y)
  have hu : MemLp u 2 μ := v.toH1Function.memL2
  have hG : MemLp G 2 μ :=
    (toW1pTwo v.toH1Function).gradMemLp.memLp_vecEuclideanNorm |> fun h => by
      simpa only [toW1pTwo_grad, ENNReal.ofReal_ofNat, volumeOn] using h
  have hL : 0 ≤ C * Real.sqrt d * R := by positivity
  have hP : (eLpNorm u 2 μ).toReal ≤ C * Real.sqrt d * R * (eLpNorm G 2 μ).toReal := by
    have h1 := h _ (isOpen_cube x R) _ (hasEuclideanDiameterLE_cube x hR) v
    rw [← mul_assoc] at h1
    have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at h2
  have hGsq : (eLpNorm G 2 μ).toReal ^ 2 = ∫ y, vecNormSq (v.toH1Function.grad y) ∂μ := by
    rw [toReal_eLpNorm_two_sq_eq_integral_sq hG]
    exact integral_congr_ae (ae_of_all _ fun y =>
      Real.sq_sqrt (vecNormSq_nonneg _))
  have hFu : (∫ y, F y * u y ∂μ) ≤ (eLpNorm F 2 μ).toReal * (eLpNorm u 2 μ).toReal := by
    have h1 : eLpNorm (fun y => F y * u y) 1 μ ≤ eLpNorm F 2 μ * eLpNorm u 2 μ := by
      have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
      have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
        hu.aestronglyMeasurable hF.aestronglyMeasurable
      rw [mul_comm (eLpNorm F 2 μ)]
      refine le_trans (le_of_eq (congrArg (fun f => eLpNorm f 1 μ) ?_)) this
      funext y
      exact mul_comm _ _
    have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hF.eLpNorm_ne_top hu.eLpNorm_ne_top) h1
    rw [ENNReal.toReal_mul] at h2
    refine le_trans ?_ h2
    rw [eLpNorm_one_eq_lintegral_enorm
      (hF.aestronglyMeasurable.fun_mul hu.aestronglyMeasurable),
      ← integral_norm_eq_lintegral_enorm
        (f := fun y => F y * u y) (hF.aestronglyMeasurable.fun_mul hu.aestronglyMeasurable)]
    exact (le_abs_self _).trans (norm_integral_le_integral_norm (fun y => F y * u y))
  have hfin := le_of_energy ENNReal.toReal_nonneg ENNReal.toReal_nonneg hκ hP
    (by rw [hGsq]; exact hE.trans hFu)
  have hrw : (C * Real.sqrt d * R) ^ 2 / κ = (C * Real.sqrt d) ^ 2 * R ^ 2 / κ := by ring
  rw [hrw] at hfin
  rw [← ENNReal.ofReal_toReal hu.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hF.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfin

/-- The `3^{2m}` estimate: the weak solution `v ∈ H¹₀(□_m)` of `-Δv = F` satisfies
`‖v‖_{L̲²(□_m)} ≤ C 3^{2m} ‖F‖_{L̲²(□_m)}`. -/
theorem exists_triadicCube_dirichlet_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (v : H10Function (triadicCube d m)) (F : Vec d → ℝ),
      MemLp F 2 (volume.restrict (triadicCube d m)) →
      (∀ φ : H10Function (triadicCube d m),
        (∫ y in triadicCube d m, vecDot (v.toH1Function.grad y) (φ.toH1Function.grad y)) =
          ∫ y in triadicCube d m, F y * φ.toH1Function.toFun y) →
      avgLpNorm 2 (triadicCube d m) v.toH1Function.toFun ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (2 * m)) * avgLpNorm 2 (triadicCube d m) F := by
  obtain ⟨C, hC, h⟩ := exists_cube_h10_energy_bound d hd
  refine ⟨C, hC, fun m v F hF hweak => ?_⟩
  have := h 0 ((3 : ℝ) ^ m) (by positivity) 1 one_pos v F hF (by
    rw [one_mul]
    exact (hweak v).le)
  rwa [div_one, ← pow_mul, mul_comm m 2] at this

end IsotropicDrift.Foundations.PoincareForms

end
