/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Foundations.Neumann.Energy
public import PDEFoundation.Geometry.EuclideanBall
import IsotropicDrift.Foundations.Clearing.BallNormalization
import IsotropicDrift.Foundations.Clearing.CrescentFrameGain
import IsotropicDrift.Foundations.Clearing.CrescentEuclideanBounds
import IsotropicDrift.Foundations.Clearing.FixedChartRows
import IsotropicDrift.Foundations.Poincare.ParentWalls
import PDEFoundation.Measure.BallVolume

/-! # Clearing Step 1 on the physical crescent -/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Clearing

open PDE Poincare Neumann

variable {d : ℕ}

private theorem exists_crescent_neumann_bound (hd : 3 ≤ d) {s q : ℝ}
    (hs : 2 ≤ s) (hsq : s ≤ q) (hgain : 1 / s - 1 / q ≤ 1 / (d : ℝ)) :
    ∃ (C : ℝ≥0∞) (gStar : ℝ), C < ∞ ∧ 0 < gStar ∧
    ∀ (p : Vec d) (b g : ℝ) (_hb : 0 < b) (_hg : 0 ≤ g) (_hgStar : g ≤ gStar)
      (I : Finset (Fin d)) (pParent : Fin d → Vec d) (bParent : Fin d → ℝ),
      (∀ i ∈ I, 0 < bParent i ∧ b ≤ g * bParent i ∧
        vecEuclideanNorm (p - pParent i) = bParent i) →
      (Pairwise fun i j : I =>
        |vecDot ((bParent i.val)⁻¹ • (p - pParent i.val))
          ((bParent j.val)⁻¹ • (p - pParent j.val))| ≤ Real.sqrt g) →
      let B := euclideanBall p (2 * b)
      let W := B \ (euclideanClosedBall p b ∪ ⋃ i : I, euclideanClosedBall (pParent i) (bParent i))
      ∀ f : Vec d → ℝ, MemLpOn W (ENNReal.ofReal s) f → MeanZeroOn W f →
        ∃ u : H1Function W, MeanZeroOn W u ∧ IsWeakSolution u f 0 ∧
          GradMemLpOn W (ENNReal.ofReal q) u.grad ∧
          avgLpNorm (ENNReal.ofReal q) B (W.indicator (fun x => vecEuclideanNorm (u.grad x))) ≤
            C * ENNReal.ofReal b * avgLpNorm (ENNReal.ofReal s) B (W.indicator f) := by
  classical
  have hs₁ : 1 < s := (by norm_num : (1 : ℝ) < 2).trans_le hs
  have hs₀ : 0 < s := zero_lt_one.trans hs₁
  have hq := hs.trans hsq
  have hq₂ : (1 : ℝ) < 2 := by norm_num
  have hd₂ : 2 ≤ d := by omega
  let V₂ := volume (euclideanBall (0 : Vec d) 2)
  let K : ℝ := 3 * max 1 (Real.sqrt d)
  obtain ⟨C, hC, hReg⟩ :=
    exists_eventually_scalar_gradient_bound_on_scaledPhysicalCrescent_in_frame hd hs₁ hq hgain
  obtain ⟨ε, hε, hFrame⟩ := exists_fixed_chart_of_small_gram hReg
  obtain ⟨_, _, hEnergy⟩ := exists_uniform_neumann_on_scaledPhysicalCrescent hd₂ hq₂ K
  let gStar := min (ε ^ 2) (ε / ((d : ℝ) + 1))
  have hgt : 0 < gStar := lt_min (pow_pos hε 2) (div_pos hε (by positivity))
  have hgap₀ := sub_nonneg.mpr (one_div_le_one_div_of_le hs₀ hsq)
  refine ⟨C * V₂ ^ (1 / s - 1 / q), gStar,
    ENNReal.mul_lt_top hC (ENNReal.rpow_lt_top_of_nonneg hgap₀
      (volume_euclideanBall_ne_top _ (by norm_num))), hgt, ?_⟩
  intro p b g hb hg hgStar I pParent bParent hp hAngles
  let normal (i : I) : Vec d := (bParent i.val)⁻¹ • (p - pParent i.val)
  let β (i : Fin d) : ℝ := if i ∈ I then b / (2 * bParent i) else 0
  have hnormal (i : I) : vecEuclideanNorm (normal i) = 1 := by
    have hi := hp i i.property
    change vecEuclideanNorm ((bParent i.val)⁻¹ • (p - pParent i.val)) = 1
    rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hi.1), hi.2.2, inv_mul_cancel₀ hi.1.ne']
  have hAngle : Pairwise (fun i j : I => |vecDot (normal i) (normal j)| ≤ ε) := by
    intro i j hij
    refine (hAngles hij).trans ?_
    calc
      Real.sqrt g ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt (hgStar.trans (min_le_left _ _))
      _ = ε := Real.sqrt_sq hε.le
  have hβ (i : Fin d) : |β i| ≤ g := by
    by_cases hi : i ∈ I
    · obtain ⟨hri, hratio, _⟩ := hp i hi
      rw [show β i = b / (2 * bParent i) by exact ite_eq_left hi, abs_of_pos (by positivity)]
      apply (div_le_iff₀ (mul_pos (by norm_num) hri)).mpr
      have hprod : 0 ≤ g * bParent i := mul_nonneg hg hri.le
      linarith only [hratio, hprod]
    · rw [show β i = 0 by exact ite_eq_right hi, abs_zero]
      exact hg
  have hβNorm : vecEuclideanNorm β ≤ ε := by
    calc
      _ ≤ ∑ i, |β i| := vecEuclideanNorm_le_sum_abs β
      _ ≤ ∑ _i : Fin d, g := Finset.sum_le_sum fun i _ => hβ i
      _ = (d : ℝ) * g := by simp
      _ ≤ g * ((d : ℝ) + 1) := by rw [mul_comm (d : ℝ)]; linarith only [hg]
      _ ≤ ε := (le_div_iff₀ (by positivity)).mp (hgStar.trans (min_le_right _ _))
  obtain ⟨e, T, he, hnear, hrow, hT, hTi, hβ₀, hsmall⟩ :=
    hFrame I normal β hnormal hAngle hβNorm
  let B := euclideanBall p (2 * b)
  let W := B \ (euclideanClosedBall p b ∪ ⋃ i : I, euclideanClosedBall (pParent i) (bParent i))
  have hW : scaledPhysicalCrescent p b T β I 2 = W := by
    rw [scaledPhysicalCrescent_eq_roundAnnulus_sdiff_parentBalls T β I p hb pParent bParent
      (fun i hi => (hp i hi).1) (fun i hi => (hp i hi).2.2)
      (fun i hi y => hrow ⟨i, hi⟩ y) (fun i hi => ite_eq_left hi),
      IsotropicDrift.Foundations.roundAnnulus, mul_comm b,
      sdiff_sdiff]
  change ∀ f : Vec d → ℝ, MemLpOn W (ENNReal.ofReal s) f → MeanZeroOn W f →
    ∃ u : H1Function W, MeanZeroOn W u ∧ IsWeakSolution u f 0 ∧
      GradMemLpOn W (ENNReal.ofReal q) u.grad ∧
      avgLpNorm (ENNReal.ofReal q) B (W.indicator (fun x => vecEuclideanNorm (u.grad x))) ≤
        (C * V₂ ^ (1 / s - 1 / q)) * ENNReal.ofReal b *
          avgLpNorm (ENNReal.ofReal s) B (W.indicator f)
  rw [← hW]
  intro f hf hf₀
  let Ws := scaledPhysicalCrescent p b T β I 2
  have hdom := isOpen_bounded_scaledPhysicalCrescent hq₂ T β p I hb
  have hfin : volume Ws < ∞ := hdom.2.measure_lt_top
  let _ : IsFiniteMeasure (volumeOn Ws) := isFiniteMeasure_restrict.mpr hfin.ne
  have hf₂ : MemL2On Ws f := hf.mono_exponent (by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hs)
  have hzero : GradMemLpOn Ws 2 (0 : Vec d → Vec d) := fun _ => MemLp.zero
  have hsmall' : vecNormSq (T.symm β) ≤ (1 / (4 * 2 : ℝ)) ^ 2 := by norm_num at hsmall ⊢; exact hsmall
  obtain ⟨u, hu₀, hu, _⟩ := hEnergy T β
    (opNorm_le_of_vecEuclideanNorm_bound (by norm_num) hT)
    (opNorm_le_of_vecEuclideanNorm_bound (by norm_num) hTi)
    (norm_le_three_mul_max_of_vecEuclideanNorm_le hβ₀) hsmall' I p b hb hf₂ hf₀ hzero
  obtain ⟨huLp, huNorm⟩ := hnear e T β rfl he hT hTi hβ₀ hsmall I p b hb u hu hf₀ hf
  have hsub : Ws ⊆ B := by
    change scaledPhysicalCrescent p b T β I 2 ⊆ B
    rw [hW]
    exact sdiff_subset
  exact ⟨u, hu₀, hu, huLp, avgLpNorm_on_double_le_of_scaled_bound p hb hs₀ hsq
    hdom.1.measurableSet hsub huNorm⟩

/-- Section 8. Step 1 for a child ball and at most `d`
closed parents through its centre. The pair of exponents, the dimensional
constant, and the allowed angle and curvature threshold are shared across
all child centres, radii, parent configurations, and data. -/
theorem exists_neumann_crescent_clearing (hd : 3 ≤ d) :
    ∃ (C : ℝ≥0∞) (gStar : ℝ), C < ∞ ∧ 0 < gStar ∧
    ∀ (s q : ℝ), (s = 2 * d ∧ q = 8 * d) ∨ (s = 3 ∧ q = 6 * d / (2 * d - 3)) →
    ∀ (p : Vec d) (b g : ℝ), 0 < b → 0 ≤ g → g ≤ gStar →
    ∀ (I : Finset (Fin d)) (pParent : Fin d → Vec d) (bParent : Fin d → ℝ),
      (∀ i ∈ I, 0 < bParent i ∧ b ≤ g * bParent i ∧
        vecEuclideanNorm (p - pParent i) = bParent i) →
      (Pairwise fun i j : I =>
        |vecDot ((bParent i.val)⁻¹ • (p - pParent i.val))
          ((bParent j.val)⁻¹ • (p - pParent j.val))| ≤ Real.sqrt g) →
      let B := euclideanBall p (2 * b)
      let W := B \ (euclideanClosedBall p b ∪ ⋃ i : I, euclideanClosedBall (pParent i) (bParent i))
      ∀ f : Vec d → ℝ, MemLpOn W (ENNReal.ofReal s) f → MeanZeroOn W f →
        ∃ u : H1Function W, MeanZeroOn W u ∧ IsWeakSolution u f 0 ∧
          GradMemLpOn W (ENNReal.ofReal q) u.grad ∧
          avgLpNorm (ENNReal.ofReal q) B (W.indicator (fun x => vecEuclideanNorm (u.grad x))) ≤
            C * ENNReal.ofReal b * avgLpNorm (ENNReal.ofReal s) B (W.indicator f) := by
  have hd₃ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := (by norm_num : (0 : ℝ) < 3).trans_le hd₃
  have hd₂ : 0 < 2 * (d : ℝ) - 3 := by linarith only [hd₃]
  have h₁ : 1 / (2 * (d : ℝ)) - 1 / (8 * (d : ℝ)) ≤ 1 / (d : ℝ) := by
    have he : 1 / (2 * (d : ℝ)) - 1 / (8 * (d : ℝ)) = 3 / 8 / d := by
      field_simp [hd₀.ne']; ring
    rw [he]
    exact div_le_div_of_nonneg_right (by norm_num) hd₀.le
  have h₂ : 1 / (3 : ℝ) - 1 / (6 * (d : ℝ) / (2 * (d : ℝ) - 3)) ≤ 1 / d := by
    have he : 1 / (3 : ℝ) - 1 / (6 * (d : ℝ) / (2 * (d : ℝ) - 3)) = 1 / (2 * d) := by
      field_simp [hd₀.ne', hd₂.ne']; ring
    rw [he]
    exact one_div_le_one_div_of_le hd₀ (by linarith only [hd₀])
  obtain ⟨C₁, g₁, hC₁, hg₁, hcase₁⟩ :=
    exists_crescent_neumann_bound hd (by linarith only [hd₃] : 2 ≤ 2 * (d : ℝ))
      (by linarith only [hd₃] : 2 * (d : ℝ) ≤ 8 * (d : ℝ)) h₁
  obtain ⟨C₂, g₂, hC₂, hg₂, hcase₂⟩ :=
    exists_crescent_neumann_bound hd (by norm_num : (2 : ℝ) ≤ 3)
      ((le_div_iff₀ hd₂).mpr (by linarith only [hd₃])) h₂
  refine ⟨max C₁ C₂, min g₁ g₂, max_lt hC₁ hC₂, lt_min hg₁ hg₂, ?_⟩
  intro s q hex p b g hb hg hgStar I pParent bParent hp hAngles B W f hf hf₀
  rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨u, h₀, hu, hLp, hn⟩ :=
      hcase₁ p b g hb hg (hgStar.trans (min_le_left _ _)) I pParent bParent hp hAngles f hf hf₀
    exact ⟨u, h₀, hu, hLp, hn.trans (mul_le_mul_left (mul_le_mul_left (le_max_left _ _) _) _)⟩
  · obtain ⟨u, h₀, hu, hLp, hn⟩ :=
      hcase₂ p b g hb hg (hgStar.trans (min_le_right _ _)) I pParent bParent hp hAngles f hf hf₀
    exact ⟨u, h₀, hu, hLp, hn.trans (mul_le_mul_left (mul_le_mul_left (le_max_right _ _) _) _)⟩

end IsotropicDrift.Foundations.Clearing
