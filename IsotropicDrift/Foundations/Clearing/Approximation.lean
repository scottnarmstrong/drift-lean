/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.GraphReflection
import IsotropicDrift.Foundations.Extension.Density
import IsotropicDrift.Foundations.Extension.PatchExtension
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpace

/-! # Smooth testing in the two Sobolev norms needed for clearing -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Clearing

open PDE Extension

variable {n : ℕ} {U : Set (Vec (n + 1))}

private theorem intermediate_sobolev_exponent {d : ℕ} (hd : 2 ≤ d) {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (h : 1 / p - 1 / q ≤ 1 / (d : ℝ)) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ p ∧ r < d ∧ q ≤ sobolevConjugate d r := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith only [hd']
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := hp₀.trans_le hpq
  have hsum : 0 < (d : ℝ) + q := add_pos hd₀ hq₀
  let a := (d : ℝ) * q / ((d : ℝ) + q)
  let r := max 1 a
  have ha : 0 < a := div_pos (mul_pos hd₀ hq₀) hsum
  have hap : a ≤ p := by
    have he : 1 / a = 1 / q + 1 / (d : ℝ) := by
      dsimp only [a]
      field_simp
    apply (one_div_le_one_div hp₀ ha).mp
    rw [he]
    linarith only [h]
  have had : a < d := by
    dsimp only [a]
    rw [div_lt_iff₀ hsum]
    nlinarith only [sq_pos_of_pos hd₀]
  have hr := max_lt (by linarith only [hd'] : (1 : ℝ) < d) had
  refine ⟨r, le_max_left _ _, max_le hp.le hap, hr, ?_⟩
  have hb : (d : ℝ) * q ≤ r * ((d : ℝ) + q) := (div_le_iff₀ hsum).mp (le_max_right 1 a)
  rw [sobolevConjugate, le_div_iff₀ (sub_pos.mpr hr)]
  linarith only [hb]

private theorem finite_volume_lower_norm {r p : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    {f : Vec (n + 1) → ℝ} (hf : AEStronglyMeasurable f (volumeOn U)) :
    eLpNorm f (ENNReal.ofReal r) (volumeOn U) ≤
      eLpNorm f (ENNReal.ofReal p) (volumeOn U) * volume U ^ (1 / r - 1 / p) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hrp) hf
  rwa [ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (hr.le.trans hrp),
    volumeOn, Measure.restrict_apply_univ] at h

/-- Smooth approximation in Section 8 on a bounded domain
with the graph charts used in that paragraph. The bounded form applies
to the compactly supported tests in Section 8. The exponent gap
includes equality and allows p at or above the dimension. -/
theorem exists_clearing_smooth_approximation (hd : 2 ≤ n + 1)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hchart : HasLipschitzGraphBoundary U)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hgap : 1 / p - 1 / q ≤ 1 / ((n + 1 : ℕ) : ℝ))
    (u : W1pFunction U (ENNReal.ofReal p)) :
    ∃ φ : ℕ → Vec (n + 1) → ℝ, (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i)) ∧
      (∀ i, HasCompactSupport (φ i)) ∧
      Tendsto (fun i => w1pPairNorm U p (φ i - u.toFun) (classicalGradient (φ i) - u.grad)) atTop (𝓝 0) ∧
      Tendsto (fun i => eLpNorm (φ i - u.toFun) (ENNReal.ofReal q) (volumeOn U)) atTop (𝓝 0) := by
  let d := n + 1
  have hfin : volume U < ∞ := lt_of_le_of_lt (measure_mono subset_closure) hb.isCompact_closure.measure_lt_top
  let _ : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin.ne
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := hp₀.trans_le hpq
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨r, hr, hrp, hrd, hq⟩ := intermediate_sobolev_exponent hd hp hpq hgap
  let rStar := sobolevConjugate d r
  have hr₀ : 0 < r := (by norm_num : (0 : ℝ) < 1).trans_le hr
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
  obtain ⟨E₀, E, hE⟩ := exists_w1p_extension_of_lipschitz_graph_boundary hU hb hchart hr
  obtain ⟨S, _, hS⟩ := sobolev_inequality_wholeSpace_and_zeroBoundary d hd
  let L := ENNReal.ofReal (S * (r * ((d : ℝ) - 1) / ((d : ℝ) - r)))
  let Vpr := volume U ^ (1 / r - 1 / p)
  let Vqs := volume U ^ (1 / q - 1 / rStar)
  have hVpr : Vpr ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le hr₀ hrp)) hfin.ne
  have hVqs : Vqs ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le hq₀ hq)) hfin.ne
  let C := Vqs * L * (E₀ : ℝ≥0∞) * Vpr
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hVqs ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) hVpr
  have hBound (w : W1pFunction U (ENNReal.ofReal p)) :
      eLpNorm w.toFun (ENNReal.ofReal q) (volumeOn U) ≤ C * w1pNorm U p w := by
    have hle := ENNReal.ofReal_le_ofReal hrp
    let v : W1pFunction U (ENNReal.ofReal r) :=
      ⟨w.toFun, w.grad, w.memLp.mono_exponent hle, fun i => (w.gradMemLp i).mono_exponent hle,
        w.hasWeakGradient⟩
    have hLower : w1pNorm U r v ≤ Vpr * w1pNorm U p w := by
      change eLpNorm w.toFun (ENNReal.ofReal r) (volumeOn U) +
        eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal r) (volumeOn U) ≤ _
      rw [w1pNorm, w1pPairNorm, mul_add, mul_comm Vpr, mul_comm Vpr]
      exact add_le_add (finite_volume_lower_norm hr₀ hrp w.memLp.aestronglyMeasurable)
        (finite_volume_lower_norm hr₀ hrp w.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable)
    have hCon : w.toFun =ᵐ[volumeOn U] (E v).toFun := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      exact ((hE v).1 hx).symm
    have hNorm := (hS r hr hrd).1 (E v)
    change eLpNorm (E v).toFun (ENNReal.ofReal rStar) volume ≤
      L * eLpNorm (fun x => vecEuclideanNorm ((E v).grad x)) (ENNReal.ofReal r) volume at hNorm
    have hGrad : eLpNorm (fun x => vecEuclideanNorm ((E v).grad x)) (ENNReal.ofReal r) volume ≤
        (E₀ : ℝ≥0∞) * (Vpr * w1pNorm U p w) := by
      refine le_trans ?_ ((hE v).2.2.trans (mul_le_mul_right hLower _))
      rw [w1pNorm, w1pPairNorm, volumeOn, Measure.restrict_univ]
      exact le_add_of_nonneg_left bot_le
    refine (finite_volume_lower_norm hq₀ hq w.memLp.aestronglyMeasurable).trans ?_
    rw [eLpNorm_congr_ae hCon]
    have hLocal : eLpNorm (E v).toFun (ENNReal.ofReal rStar) (volumeOn U) ≤
        eLpNorm (E v).toFun (ENNReal.ofReal rStar) volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    exact (mul_le_mul_left (hLocal.trans (hNorm.trans (mul_le_mul_right hGrad _))) _).trans_eq
      (by dsimp only [C, Vqs]; ac_rfl)
  let ε (i : ℕ) := ENNReal.ofReal (1 / ((i : ℝ) + 1))
  have hε (i : ℕ) : 0 < ε i := ENNReal.ofReal_pos.mpr (by positivity)
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hD (i : ℕ) := exists_compact_smooth_approx_of_local_inward_directions hU hb
    hchart.hasLocalInwardDirections hp.le u (hε i)
  choose φ hφ hc hApprox using hD
  refine ⟨φ, hφ, hc, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun i => (hApprox i).le), ?_⟩
  have htc : Tendsto (fun i => C * ε i) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htc (fun _ => bot_le) fun i => ?_
  let w := W1pFunction.ofContDiff hU ((hφ i).of_le (by norm_num)) (hc i) (ENNReal.ofReal p) - u
  have h := hBound w
  change eLpNorm (φ i - u.toFun) (ENNReal.ofReal q) (volumeOn U) ≤
    C * w1pPairNorm U p (φ i - u.toFun) (classicalGradient (φ i) - u.grad) at h
  exact h.trans (mul_le_mul_right (hApprox i).le C)

end IsotropicDrift.Foundations.Clearing
