/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
import IsotropicDrift.Foundations.NewtonGreen.Distribution

/-! # Derivative bounds for the mollified Newton potential `Γ * Φ_S`

The smooth part `Γ - Γ_S = Γ * Φ_S` of the Newtonian kernel scales exactly and
satisfies `|∂ᵢ(Γ * Φ_S)| ≤ C S^{1-d}` and `|∂ⱼ∂ᵢ(Γ * Φ_S)| ≤ C S^{-d}` on the
whole space. This removes the truncation in the Calderón–Zygmund estimate for
the full Newton potential.
-/

public section

open MeasureTheory Set Filter Topology

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

private theorem fundamental_smul {S : ℝ} (hS : 0 < S) (z : Vec d) :
    fundamental (S • z) = S ^ (2 - (d : ℝ)) * fundamental z := by
  rw [fundamental_eq_radial, fundamental_eq_radial, vecEuclideanNorm_smul, abs_of_pos hS,
    Real.mul_rpow hS.le (vecEuclideanNorm_nonneg z)]
  ring

/-- Exact scaling of the mollified Newton potential. -/
theorem fundamentalPotential_radialMollifier_scale {S : ℝ} (hS : 0 < S) (x : Vec d) :
    fundamentalPotential (radialMollifier S) x =
      S ^ (2 - (d : ℝ)) * fundamentalPotential (radialMollifier 1) (S⁻¹ • x) := by
  have hmol (w : Vec d) : radialMollifier S (S • w) = S⁻¹ ^ d * radialMollifier 1 w := by
    have h1 : S⁻¹ ^ 2 * (S ^ 2 * vecNormSq w) = vecNormSq w := by
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hS.ne'), one_mul]
    unfold radialMollifier radialMollifierProfile
    rw [vecNormSq_smul, h1]
    simp only [inv_one, one_pow, one_mul]
    ring
  have h := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y : Vec d => fundamental (x - y) * radialMollifier S y) S (hR := hS.le)
  rw [Module.finrank_fin_fun, smul_eq_mul] at h
  have hl (w : Vec d) : fundamental (x - S • w) * radialMollifier S (S • w) =
      (S ^ (2 - (d : ℝ)) * S⁻¹ ^ d) *
        (fundamental (S⁻¹ • x - w) * radialMollifier 1 w) := by
    have hx : x - S • w = S • (S⁻¹ • x - w) := by
      rw [smul_sub, smul_inv_smul₀ hS.ne']
    rw [hx, fundamental_smul hS, hmol]
    ring
  simp_rw [hl] at h
  rw [integral_const_mul] at h
  unfold fundamentalPotential
  have hSd : (S ^ d)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero d hS.ne')
  refine mul_left_cancel₀ hSd ?_
  rw [← h, inv_pow]
  ring

private theorem contDiff_potential (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S) :
    ContDiff ℝ (⊤ : ℕ∞) (fundamentalPotential (radialMollifier (d := d) S)) :=
  contDiff_fundamentalPotential hd (contDiff_radialMollifier d S)
    (hasCompactSupport_radialMollifier d hS)

private theorem coordDeriv_comp_const_smul {f : Vec d → ℝ} (hf : Differentiable ℝ f)
    (c t : ℝ) (i : Fin d) :
    euclideanCoordDeriv i (fun x => c * f (t • x)) =
      fun x => c * t * euclideanCoordDeriv i f (t • x) := by
  funext x
  have h : HasFDerivAt (fun x : Vec d => c * f (t • x))
      (c • (fderiv ℝ f (t • x)).comp (t • ContinuousLinearMap.id ℝ (Vec d))) x :=
    ((hf (t • x)).hasFDerivAt.comp x
      ((ContinuousLinearMap.id ℝ (Vec d)).hasFDerivAt.const_smul t)).const_mul c
  unfold euclideanCoordDeriv
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]
  ring

private theorem abs_jacobian_le {x : Vec d} (hx : 1 ≤ vecEuclideanNorm x) (i j : Fin d) :
    |newtonKernelJacobian x i j| ≤
      (1 + (d : ℝ)) / ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal) := by
  let b : ℝ := (d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg
  have hsq : vecNormSq x = vecEuclideanNorm x ^ 2 := (vecEuclideanNorm_sq x).symm
  have hpos : 0 < vecEuclideanNorm x := lt_of_lt_of_le one_pos hx
  have hnum : |(if i = j then (1 : ℝ) else 0) - (d : ℝ) * (x i * x j) / vecNormSq x| ≤
      1 + (d : ℝ) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · split <;> norm_num
    have hxy : |x i * x j| ≤ vecNormSq x := by
      rw [hsq, abs_mul, sq]
      exact mul_le_mul (abs_apply_le_vecEuclideanNorm x i) (abs_apply_le_vecEuclideanNorm x j)
        (abs_nonneg _) hpos.le
    have hsq0 : 0 < vecNormSq x := by
      rw [hsq]
      positivity
    rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hsq0, div_le_iff₀ hsq0]
    exact mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg d)
  change |((if i = j then (1 : ℝ) else 0) - (d : ℝ) * (x i * x j) / vecNormSq x) /
    (b * vecEuclideanNorm x ^ d)| ≤ (1 + (d : ℝ)) / b
  rcases hb.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, div_zero, abs_zero, div_zero]
  have hp : 1 ≤ vecEuclideanNorm x ^ d := one_le_pow₀ hx
  rw [abs_div, abs_of_pos (mul_pos h0 (lt_of_lt_of_le one_pos hp))]
  exact div_le_div₀ (by positivity) hnum h0 (le_mul_of_one_le_right h0.le hp)

private theorem exists_unit_potential_bounds (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : Fin d) (x : Vec d),
      |euclideanCoordDeriv i (fundamentalPotential (radialMollifier 1)) x| ≤ C ∧
      |euclideanCoordSecondDeriv i j (fundamentalPotential (radialMollifier 1)) x| ≤ C := by
  let P : Vec d → ℝ := fundamentalPotential (radialMollifier 1)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := contDiff_potential hd one_pos
  let K : Set (Vec d) := euclideanClosedBall 0 2
  have hK : IsCompact K := isCompact_euclideanClosedBall 0 zero_le_two
  have hD (i : Fin d) : Continuous (euclideanCoordDeriv i P) :=
    (contDiff_euclideanCoordDeriv hP i).continuous
  have hDD (i j : Fin d) : Continuous (euclideanCoordSecondDeriv i j P) :=
    (contDiff_euclideanCoordSecondDeriv hP i j).continuous
  let M : Vec d → ℝ := fun x => ∑ i, (|euclideanCoordDeriv i P x| +
    ∑ j, |euclideanCoordSecondDeriv i j P x|)
  have hM : Continuous M := continuous_finsetSum _ fun i _ =>
    (hD i).abs.add (continuous_finsetSum _ fun j _ => (hDD i j).abs)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hM.continuousOn
  let b : ℝ := (1 + (d : ℝ)) / ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal)
  have hb : 0 ≤ b := div_nonneg (by positivity)
    (mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg)
  have hn : 0 ≤ newtonConst d := newtonConst_nonneg
  refine ⟨max B 0 + b + newtonConst d, add_nonneg (add_nonneg (le_max_right _ _) hb) hn,
    fun i j x => ?_⟩
  have hB0 : B ≤ max B 0 := le_max_left _ _
  have hm0 : 0 ≤ max B 0 := le_max_right _ _
  by_cases hx : x ∈ K
  · have h := (Real.le_norm_self _).trans (hB x hx)
    have hi : |euclideanCoordDeriv i P x| + ∑ j, |euclideanCoordSecondDeriv i j P x| ≤ M x :=
      Finset.single_le_sum (f := fun i => |euclideanCoordDeriv i P x| +
        ∑ j, |euclideanCoordSecondDeriv i j P x|)
        (fun i _ => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _))
        (Finset.mem_univ i)
    have hj : |euclideanCoordSecondDeriv i j P x| ≤
        ∑ j, |euclideanCoordSecondDeriv i j P x| :=
      Finset.single_le_sum (f := fun j => |euclideanCoordSecondDeriv i j P x|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have hs : 0 ≤ ∑ j, |euclideanCoordSecondDeriv i j P x| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have ha := abs_nonneg (euclideanCoordDeriv i P x)
    exact ⟨by linarith only [h, hi, hs, hB0, hb, hn],
      by linarith only [h, hi, hj, ha, hB0, hb, hn]⟩
  have hx2 : 2 < vecEuclideanNorm x := by
    have h := hx
    change x ∉ euclideanClosedBall 0 2 at h
    rwa [mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_two, sub_zero, not_le] at h
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hx2
    have h0 : vecEuclideanNorm (0 : Vec d) = 0 := by
      simp [vecEuclideanNorm, vecNormSq, vecDot]
    linarith only [hx2, h0]
  have hev : ∀ᶠ y in 𝓝 x, P y = fundamental y ∧ y ≠ 0 := by
    have ho : IsOpen (Kᶜ) := (isClosed_euclideanClosedBall (0 : Vec d) 2).isOpen_compl
    filter_upwards [ho.mem_nhds hx] with y hy
    change y ∉ euclideanClosedBall 0 2 at hy
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_two, sub_zero, not_le] at hy
    refine ⟨fundamentalPotential_radialMollifier_eq hd one_pos (by linarith), fun h => ?_⟩
    rw [h] at hy
    have h0 : vecEuclideanNorm (0 : Vec d) = 0 := by
      simp [vecEuclideanNorm, vecNormSq, vecDot]
    linarith only [hy, h0]
  have hfirst : ∀ᶠ y in 𝓝 x, euclideanCoordDeriv i P y = -newtonKernel y i := by
    filter_upwards [hev.eventually_nhds] with y hy
    have h0 : y ≠ 0 := hy.self_of_nhds.2
    have heq : P =ᶠ[𝓝 y] fundamental := hy.mono fun z hz => hz.1
    unfold euclideanCoordDeriv
    rw [heq.fderiv_eq]
    exact congrFun (classicalGradient_fundamental hd h0) i
  constructor
  · rw [hfirst.self_of_nhds, abs_neg]
    have h := (abs_apply_le_vecEuclideanNorm _ i).trans (vecEuclideanNorm_newtonKernel_le x)
    have hpow : vecEuclideanNorm x ^ (1 - (d : ℝ)) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h' := h.trans (mul_le_mul_of_nonneg_left hpow hn)
    rw [mul_one] at h'
    linarith only [h', hm0, hb]
  · have hsec : euclideanCoordSecondDeriv i j P x = -newtonKernelJacobian x i j := by
      have hD' := (PDE.newtonKernel_hasFDerivAt d (by omega)).2 x hx0
      have hi := ((ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt.comp x hD').neg
      have heq : euclideanCoordDeriv i P =ᶠ[𝓝 x]
          -(⇑(ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ) ∘ newtonKernel) :=
        hfirst.mono fun y hy => hy
      change fderiv ℝ (euclideanCoordDeriv i P) x (basisVec j) = _
      rw [heq.fderiv_eq, hi.fderiv]
      simp [Matrix.toLin'_apply, basisVec]
    rw [hsec, abs_neg]
    have h := abs_jacobian_le (x := x) (by linarith) i j
    change _ ≤ b at h
    linarith only [h, hm0, hn]

/-- `|∂ᵢ(Γ * Φ_S)| ≤ C(d) S^{1-d}` and `|∂ⱼ∂ᵢ(Γ * Φ_S)| ≤ C(d) S^{-d}` everywhere. -/
theorem exists_coordDeriv_fundamentalPotential_radialMollifier_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (i j : Fin d) (x : Vec d),
      |euclideanCoordDeriv i (fundamentalPotential (radialMollifier S)) x| ≤
          C * S ^ (1 - (d : ℝ)) ∧
      |euclideanCoordSecondDeriv i j (fundamentalPotential (radialMollifier S)) x| ≤
          C * S ^ (-(d : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_unit_potential_bounds d hd
  refine ⟨C, hC, fun {S} hS i j x => ?_⟩
  let P : Vec d → ℝ := fundamentalPotential (radialMollifier 1)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := contDiff_potential hd one_pos
  have hscale : fundamentalPotential (radialMollifier S) =
      fun y : Vec d => S ^ (2 - (d : ℝ)) * P (S⁻¹ • y) :=
    funext (fundamentalPotential_radialMollifier_scale hS)
  have h₁ (k : Fin d) : euclideanCoordDeriv k (fundamentalPotential (radialMollifier S)) =
      fun y : Vec d => S ^ (2 - (d : ℝ)) * S⁻¹ * euclideanCoordDeriv k P (S⁻¹ • y) := by
    rw [hscale]
    exact coordDeriv_comp_const_smul (hP.differentiable (by simp)) _ _ k
  have h₂ : euclideanCoordSecondDeriv i j (fundamentalPotential (radialMollifier S)) x =
      S ^ (2 - (d : ℝ)) * S⁻¹ * S⁻¹ * euclideanCoordSecondDeriv i j P (S⁻¹ • x) := by
    change euclideanCoordDeriv j
      (euclideanCoordDeriv i (fundamentalPotential (radialMollifier S))) x = _
    rw [h₁ i, coordDeriv_comp_const_smul
      ((contDiff_euclideanCoordDeriv hP i).differentiable (by simp))]
    rfl
  have e₁ : S ^ (2 - (d : ℝ)) * S⁻¹ = S ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hS]
    congr 1
    ring
  have e₂ : S ^ (1 - (d : ℝ)) * S⁻¹ = S ^ (-(d : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hS]
    congr 1
    ring
  constructor
  · rw [h₁ i]
    change |S ^ (2 - (d : ℝ)) * S⁻¹ * euclideanCoordDeriv i P (S⁻¹ • x)| ≤ _
    rw [e₁, abs_mul, abs_of_nonneg (Real.rpow_nonneg hS.le _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (h i j _).1 (Real.rpow_nonneg hS.le _)
  · rw [h₂, e₁, e₂, abs_mul, abs_of_nonneg (Real.rpow_nonneg hS.le _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (h i j _).2 (Real.rpow_nonneg hS.le _)

end IsotropicDrift.Foundations.NewtonForms
