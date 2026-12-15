/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PoincareForms.Domains
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
public import PDEFoundation.Sobolev.Mean
import PDEFoundation.Sobolev.Inequalities.ConvexSobolevPoincareProof
import PDEFoundation.Geometry.EuclideanBall

/-! # Sobolev–Poincaré on balls and cubes

The mean-zero Sobolev–Poincaré inequality `W^{1,q} → L^{q*}`, `1 ≤ q < d`, on
convex sets, balls and cubes in underlined norms, its version with any exponent
`s ≤ q*`, the inhomogeneous form with lower-order term on cubes,
and the embedding of `W^{1,d}` into every `L^t`, `t < ∞`
(Section 6).

Wraps `PDE.ConvexSobolevPoincareProof.result` (the proof of
`PDE.exists_convexSobolevPoincare_constant`).
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set
open scoped ENNReal

/-- Sobolev–Poincaré on bounded open convex sets, for every `s ≤ q*`. -/
theorem exists_sobolevPoincare_convex (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → q < d → ∀ s : ℝ≥0∞,
      s ≤ ENNReal.ofReal (sobolevConjugate d q) →
      ∀ (U : Set (Vec d)) (D : ℝ), IsOpenBoundedConvexDomain U → U.Nonempty →
      HasEuclideanDiameterLE U D → ∀ u : W1pFunction U (ENNReal.ofReal q),
        avgLpNorm s U (fun x => u.toFun x - integralAverage U u.toFun) ≤
          ENNReal.ofReal (C * (q * ((d : ℝ) - 1) / ((d : ℝ) - q)) * D) *
            avgLpNorm (ENNReal.ofReal q) U (fun x => vecEuclideanNorm (u.grad x)) := by
  obtain ⟨C, hC, h⟩ := ConvexSobolevPoincareProof.result d hd
  refine ⟨C, hC, fun q hq hqd s hs U D hU hne hdiam u => ?_⟩
  have : IsFiniteMeasure (volumeOn U) := hU.isFiniteMeasure_volumeOn
  have htop : volume U < ∞ := by
    have h := measure_lt_top (volumeOn U) univ
    rwa [volumeOn, Measure.restrict_apply_univ] at h
  exact (avgLpNorm_mono_exponent hs (hU.isOpen.measure_pos _ hne) htop _).trans
    (h q hq hqd U D hU hne hdiam u)

/-- Sobolev–Poincaré on Euclidean balls. -/
theorem exists_sobolevPoincare_ball (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → q < d → ∀ s : ℝ≥0∞,
      s ≤ ENNReal.ofReal (sobolevConjugate d q) →
      ∀ (x : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (euclideanBall x R) (ENNReal.ofReal q),
        avgLpNorm s (euclideanBall x R)
            (fun y => u.toFun y - integralAverage (euclideanBall x R) u.toFun) ≤
          ENNReal.ofReal (C * (q * ((d : ℝ) - 1) / ((d : ℝ) - q)) * R) *
            avgLpNorm (ENNReal.ofReal q) (euclideanBall x R)
              (fun y => vecEuclideanNorm (u.grad y)) := by
  obtain ⟨C, hC, h⟩ := exists_sobolevPoincare_convex d hd
  refine ⟨C * 2, mul_pos hC two_pos, fun q hq hqd s hs x R hR u => ?_⟩
  have := h q hq hqd s hs _ _ (isOpenBoundedConvexDomain_euclideanBall x hR)
    ⟨x, center_mem_euclideanBall x hR⟩ (hasEuclideanDiameterLE_euclideanBall x hR) u
  rwa [show C * (q * ((d : ℝ) - 1) / ((d : ℝ) - q)) * (2 * R) =
    C * 2 * (q * ((d : ℝ) - 1) / ((d : ℝ) - q)) * R by ring] at this

/-- Sobolev–Poincaré on cubes. -/
theorem exists_sobolevPoincare_cube (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → q < d → ∀ s : ℝ≥0∞,
      s ≤ ENNReal.ofReal (sobolevConjugate d q) →
      ∀ (x : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (cube x R) (ENNReal.ofReal q),
        avgLpNorm s (cube x R) (fun y => u.toFun y - integralAverage (cube x R) u.toFun) ≤
          ENNReal.ofReal (C * (q * ((d : ℝ) - 1) / ((d : ℝ) - q)) * R) *
            avgLpNorm (ENNReal.ofReal q) (cube x R)
              (fun y => vecEuclideanNorm (u.grad y)) := by
  obtain ⟨C, hC, h⟩ := exists_sobolevPoincare_convex d hd
  have hs' : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  refine ⟨C * Real.sqrt d, mul_pos hC hs', fun q hq hqd s hs x R hR u => ?_⟩
  have := h q hq hqd s hs _ _ (isOpenBoundedConvexDomain_cube x R)
    ⟨x, center_mem_cube x hR⟩ (hasEuclideanDiameterLE_cube x hR) u
  rwa [show C * (q * ((d : ℝ) - 1) / ((d : ℝ) - q)) * (Real.sqrt d * R) =
    C * Real.sqrt d * (q * ((d : ℝ) - 1) / ((d : ℝ) - q)) * R by ring] at this

/-- The inhomogeneous Sobolev inequality on cubes, with the lower-order term:
`‖u‖_{L̲^s(Q)} ≤ C (R ‖∇u‖_{L̲^q(Q)} + ‖u‖_{L̲^q(Q)})` for `1 ≤ s ≤ q*`. -/
theorem exists_sobolev_inhomogeneous_cube (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → q < d → ∀ s : ℝ≥0∞, 1 ≤ s →
      s ≤ ENNReal.ofReal (sobolevConjugate d q) →
      ∀ (x : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (cube x R) (ENNReal.ofReal q),
        avgLpNorm s (cube x R) u.toFun ≤
          ENNReal.ofReal (C * (q * ((d : ℝ) - 1) / ((d : ℝ) - q)) * R) *
              avgLpNorm (ENNReal.ofReal q) (cube x R)
                (fun y => vecEuclideanNorm (u.grad y)) +
            avgLpNorm (ENNReal.ofReal q) (cube x R) u.toFun := by
  obtain ⟨C, hC, h⟩ := exists_sobolevPoincare_cube d hd
  refine ⟨C, hC, fun q hq hqd s hs1 hs x R hR u => ?_⟩
  have hpos := volume_cube_pos x hR
  have htop := volume_cube_lt_top x hR
  have : IsProbabilityMeasure ((volume (cube x R))⁻¹ • volume.restrict (cube x R)) :=
    isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hpos htop
  have : IsFiniteMeasure (volumeOn (cube x R)) := isFiniteMeasure_restrict.mpr htop.ne
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hui : Integrable u.toFun ((volume (cube x R))⁻¹ • volume.restrict (cube x R)) :=
    (u.memLp.integrable hq1).smul_measure (ENNReal.inv_ne_top.mpr hpos.ne')
  have hmean : integralAverage (cube x R) u.toFun =
      ∫ y, u.toFun y ∂((volume (cube x R))⁻¹ • volume.restrict (cube x R)) := by
    rw [integral_smul_measure, integralAverage, ENNReal.toReal_inv, smul_eq_mul]
  have hc : avgLpNorm s (cube x R) (fun _ => integralAverage (cube x R) u.toFun) ≤
      avgLpNorm (ENNReal.ofReal q) (cube x R) u.toFun := by
    unfold avgLpNorm
    rw [eLpNorm_const _ (zero_lt_one.trans_le hs1).ne' (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one, hmean]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hui.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le hq1
  have hsplit : u.toFun =
      (fun y => u.toFun y - integralAverage (cube x R) u.toFun) +
        fun _ => integralAverage (cube x R) u.toFun := by
    funext y
    simp only [Pi.add_apply, sub_add_cancel]
  refine le_trans ?_ (add_le_add (h q hq hqd s hs x R hR u) hc)
  conv_lhs => rw [hsplit]
  exact eLpNorm_add_le hs1

/-- The embedding `W^{1,d} ⊆ L^t` on bounded open convex sets, `t < ∞`, with the
mean subtracted. The constant depends only on `d` and `t`. -/
theorem exists_sobolevPoincare_critical_convex (d : ℕ) (hd : 2 ≤ d) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)) (D : ℝ), IsOpenBoundedConvexDomain U →
      U.Nonempty → 0 ≤ D → HasEuclideanDiameterLE U D →
      ∀ u : W1pFunction U (ENNReal.ofReal d),
        avgLpNorm (ENNReal.ofReal t) U (fun x => u.toFun x - integralAverage U u.toFun) ≤
          ENNReal.ofReal (C * D) *
            avgLpNorm (ENNReal.ofReal d) U (fun x => vecEuclideanNorm (u.grad x)) := by
  obtain ⟨C, hC, h⟩ := exists_sobolevPoincare_convex d hd
  let t' : ℝ := max t 2
  let q : ℝ := d * t' / (d + t')
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ht' : (2 : ℝ) ≤ t' := le_max_right _ _
  have hsum : 0 < (d : ℝ) + t' := by linarith
  have hq1 : 1 ≤ q := by
    rw [le_div_iff₀ hsum, one_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr ht'), hd', ht']
  have hqd : q < d := by
    rw [div_lt_iff₀ hsum]
    have : (0 : ℝ) < d := by linarith
    exact mul_lt_mul_of_pos_left (by linarith) this
  have hconj : sobolevConjugate d q = t' := by
    have hdq : (d : ℝ) - q = d * d / (d + t') := by
      simp only [q]
      field_simp
      ring
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    rw [sobolevConjugate, hdq]
    simp only [q]
    field_simp
  have hK : 0 < q * ((d : ℝ) - 1) / ((d : ℝ) - q) :=
    div_pos (mul_pos (by linarith) (by linarith)) (sub_pos.mpr hqd)
  refine ⟨C * (q * ((d : ℝ) - 1) / ((d : ℝ) - q)), mul_pos hC hK,
    fun U D hU hne _ hdiam u => ?_⟩
  have : IsFiniteMeasure (volumeOn U) := hU.isFiniteMeasure_volumeOn
  have hpos : 0 < volume U := hU.isOpen.measure_pos _ hne
  have htop : volume U < ∞ := by
    have h := measure_lt_top (volumeOn U) univ
    rwa [volumeOn, Measure.restrict_apply_univ] at h
  have hle : ENNReal.ofReal q ≤ ENNReal.ofReal d := ENNReal.ofReal_le_ofReal hqd.le
  let v : W1pFunction U (ENNReal.ofReal q) :=
    { toFun := u.toFun
      grad := u.grad
      memLp := u.memLp.mono_exponent hle
      gradMemLp := fun i => (u.gradMemLp i).mono_exponent hle
      hasWeakGradient := u.hasWeakGradient }
  have hts : ENNReal.ofReal t ≤ ENNReal.ofReal (sobolevConjugate d q) := by
    rw [hconj]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  exact (h q hq1 hqd _ hts U D hU hne hdiam v).trans
    (mul_le_mul_right (avgLpNorm_mono_exponent hle hpos htop _) _)

end IsotropicDrift.Foundations.PoincareForms

end
