/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.JohnPointwise
public import IsotropicDrift.Foundations.Extension.MeanCenter
public import IsotropicDrift.Foundations.Extension.ComponentNorm
public import IsotropicDrift.Foundations.Extension.Density

/-!
# Uniform Poincaré inequality on a John component

Section 4 of an earlier version. Apply the strong ball maximal estimate
to the dyadic path bound, pass through qualitative smooth density,
and change the root average to the component average.
-/

public section

open Set Metric PDE MeasureTheory Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Extension

/-- Linear-scale Poincaré inequality for bounded John components, with a
constant fixed before the component, its radius and its chart cover. -/
theorem exists_eLpNorm_sub_average_le_of_john_paths (n : ℕ) {c p : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {V : Set (Vec (n + 1))} {a : Vec (n + 1)} {T : ℝ},
      IsOpen V → Bornology.IsBounded V → HasLocalInwardDirections V →
      a ∈ V → 0 < T → HasJohnPaths V a T c →
      ∀ u : W1pFunction V (ENNReal.ofReal p),
        eLpNorm (fun x => u.toFun x - integralAverage V u.toFun)
            (ENNReal.ofReal p) (volumeOn V) ≤
          (C * ENNReal.ofReal T) *
            eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn V) := by
  let d := n + 1
  let q := ENNReal.ofReal p
  have hd : 0 < d := Nat.succ_pos _
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp.le
  have : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨C, hC, hpt⟩ := exists_abs_sub_rootAverage_le_maximal d hd hc hc₁
  let H := ENNReal.ofReal (2 * (((3 : ℝ) ^ d * p / (p - 1)) ^ (1 / p)))
  let D := ENNReal.ofReal C * H
  have hD : D < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨2 * D, ENNReal.mul_lt_top (by norm_num) hD, ?_⟩
  intro V a T hV hb hin ha hT hJ u
  let S := ball a (c * T / 8)
  let A := D * ENNReal.ofReal T
  let ucenter := fun v : Vec d → ℝ => fun x => v x - integralAverage S v
  have hA : A < ⊤ := ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top
  have hVt : volume V ≠ ⊤ := measure_ne_top_of_subset subset_closure hb.isCompact_closure.measure_ne_top
  have hV₀ : 0 < volume V := hV.measure_pos _ ⟨a, ha⟩
  have : IsFiniteMeasure (volumeOn V) := isFiniteMeasure_restrict.mpr hVt
  have hSsub : S ⊆ V := by
    obtain ⟨γ, _, hγ, _, hdep⟩ := hJ a ha
    have hh := hdep T (right_mem_Icc.mpr hT.le)
    rw [hγ] at hh
    exact (ball_subset_ball (show c * T / 8 ≤ infDist a Vᶜ by
      linarith [mul_pos hc hT])).trans ball_infDist_compl_subset
  have hS₀ : 0 < volume S := isOpen_ball.measure_pos _ ⟨a, mem_ball_self (by positivity)⟩
  have hSt : volume S ≠ ⊤ := measure_ne_top_of_subset hSsub hVt
  let M := (volume V) ^ (1 / p) * (volume S) ^ (-(1 / p))
  have hM : M < ⊤ := by
    apply ENNReal.mul_lt_top
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hVt
    · exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg' hS₀ hSt)
  have hSmooth (v : W1pFunction V q) (hvc : Continuous v.toFun) :
      eLpNorm (ucenter v.toFun) q (volumeOn V) ≤
        A * eLpNorm (fun x => vecEuclideanNorm (v.grad x)) q (volumeOn V) := by
    let g := fun x => vecEuclideanNorm (v.grad x)
    let g₀ := V.indicator g
    let F := fun x => (uncenteredBallMaximal g₀ x).toReal
    have hMem : MemLp g₀ q volume :=
      (memLp_indicator_iff_restrict hV.measurableSet).mpr v.gradMemLp.memLp_vecEuclideanNorm
    let v₁ : W1pFunction V 1 := ⟨v.toFun, v.grad, v.memLp.mono_exponent hq,
      fun i => (v.gradMemLp i).mono_exponent hq, v.hasWeakGradient⟩
    have hosc : ∀ᵐ x ∂volumeOn V, ‖ucenter v.toFun x‖ ≤ (C * T) * F x := by
      filter_upwards [ae_restrict_mem hV.measurableSet,
        ae_restrict_of_ae (ae_uncenteredBallMaximal_ne_top hp hMem)] with x hx hfx
      rw [Real.norm_eq_abs]
      exact hpt hV hT hJ v₁ hvc x hx hfx
    refine (eLpNorm_mono_ae_real (hvc.sub continuous_const).aestronglyMeasurable hosc).trans ?_
    change eLpNorm ((C * T) • F) q (volumeOn V) ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (mul_nonneg hC hT.le)]
    have h := eLpNorm_uncenteredBallMaximal_toReal_le hp hMem V
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hV.measurableSet] at h
    change eLpNorm F q (volumeOn V) ≤ H * eLpNorm g q (volumeOn V) at h
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [ENNReal.ofReal_mul hC]
    change (ENNReal.ofReal C * ENNReal.ofReal T) * (H * eLpNorm g q (volumeOn V)) =
      ((ENNReal.ofReal C * H) * ENNReal.ofReal T) * eLpNorm g q (volumeOn V)
    ac_rfl
  have hε (k : ℕ) : 0 < ((k : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  choose φ hφ hφc herr using fun k : ℕ =>
    exists_compact_smooth_approx_of_local_inward_directions hV hb hin hp.le u (hε k)
  let N := eLpNorm (fun x => vecEuclideanNorm (u.grad x)) q (volumeOn V)
  have hApprox (k : ℕ) :
      eLpNorm (ucenter u.toFun) q (volumeOn V) ≤ A * N + (1 + M + A) * ((k : ℝ≥0∞))⁻¹ := by
    let v := W1pFunction.ofContDiff hV ((hφ k).of_le (by simp)) (hφc k) q
    let w := v - u
    have hv : eLpNorm w.toFun q (volumeOn V) ≤ ((k : ℝ≥0∞))⁻¹ :=
      le_self_add.trans (herr k).le
    have hvgerr : eLpNorm (fun x => vecEuclideanNorm (w.grad x)) q (volumeOn V) ≤
        ((k : ℝ≥0∞))⁻¹ := le_add_self.trans (herr k).le
    have hvint : IntegrableOn v.toFun V := v.memLp.integrable hq
    have huint : IntegrableOn u.toFun V := u.memLp.integrable hq
    have hwint : IntegrableOn w.toFun V := w.memLp.integrable hq
    have hmean : integralAverage S w.toFun = integralAverage S v.toFun - integralAverage S u.toFun := by
      change integralAverage S (fun x => v.toFun x - u.toFun x) = _
      rw [integralAverage, integral_sub (hvint.mono_set hSsub) (huint.mono_set hSsub), mul_sub]
      rfl
    have hMc : eLpNorm (fun _ : Vec d => integralAverage S w.toFun) q (volumeOn V) ≤
        M * ((k : ℝ≥0∞))⁻¹ := by
      have h := eLpNorm_const_sub_average_le (V := V) 0 hp.le hS₀ hSt hV₀
        (hwint.mono_set hSsub)
      simp only [sub_zero] at h
      exact h.trans (mul_le_mul_right ((eLpNorm_mono_measure _
        (Measure.restrict_mono hSsub le_rfl)).trans hv) _)
    have hvDiff : eLpNorm (ucenter u.toFun - ucenter v.toFun) q (volumeOn V) ≤
        (1 + M) * ((k : ℝ≥0∞))⁻¹ := by
      have he : ucenter u.toFun - ucenter v.toFun =
          -w.toFun + (fun _ => integralAverage S w.toFun) := by
        funext x
        change (u.toFun x - integralAverage S u.toFun) -
          (v.toFun x - integralAverage S v.toFun) = -w.toFun x + integralAverage S w.toFun
        rw [hmean]
        change _ = -(v.toFun x - u.toFun x) + _
        ring
      rw [he, add_mul, one_mul]
      refine (eLpNorm_add_le hq).trans ?_
      rw [eLpNorm_neg]
      exact add_le_add hv hMc
    have hgradv : eLpNorm (fun x => vecEuclideanNorm (v.grad x)) q (volumeOn V) ≤
        N + ((k : ℝ≥0∞))⁻¹ := by
      have hpt : ∀ x, ‖vecEuclideanNorm (v.grad x)‖ ≤
          vecEuclideanNorm (u.grad x) + vecEuclideanNorm (w.grad x) := by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
        have he : v.grad x = u.grad x + w.grad x := by
          simp only [w, W1pFunction.sub_grad]
          abel
        rw [he]
        exact vecEuclideanNorm_add_le _ _
      exact (eLpNorm_mono_real v.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable hpt).trans
        ((eLpNorm_add_le hq).trans (add_le_add le_rfl hvgerr))
    have he : ucenter u.toFun = ucenter v.toFun + (ucenter u.toFun - ucenter v.toFun) := by abel
    rw [he]
    refine (eLpNorm_add_le hq).trans ?_
    calc
      _ ≤ A * (N + ((k : ℝ≥0∞))⁻¹) + (1 + M) * ((k : ℝ≥0∞))⁻¹ :=
        add_le_add ((hSmooth v ((hφ k).continuous)).trans (mul_le_mul_right hgradv _)) hvDiff
      _ = _ := by
        rw [mul_add, add_mul (1 + M) A]
        ac_rfl
  have hRoot : eLpNorm (ucenter u.toFun) q (volumeOn V) ≤ A * N := by
    have hfin : 1 + M + A < ⊤ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hM⟩, hA⟩
    have he := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hfin.ne)
    rw [mul_zero] at he
    have hl := (tendsto_const_nhds (x := A * N)).add he
    rw [add_zero] at hl
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hl hApprox
  refine (eLpNorm_sub_average_le_two (integralAverage S u.toFun) hp.le hV₀ hVt
    (u.memLp.integrable hq)).trans ((mul_le_mul_right hRoot _).trans_eq ?_)
  change 2 * ((D * ENNReal.ofReal T) * N) = ((2 * D) * ENNReal.ofReal T) * N
  ac_rfl

end IsotropicDrift.Foundations.Extension
