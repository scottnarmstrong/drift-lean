/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Foundations.Poincare.RoundAnnulus
import IsotropicDrift.Foundations.PoincareForms.Shells
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.MeasureTheory.Integral.Average

/-!
# Oscillation about a partial mean on an annulus

The inequality `‖w - (w)_E‖_{L^p(E)} ≤ C R ‖∇w‖_{L^p(A)}` for `E ⊆ A = clearA`, `p = 2d`,
used at Section 11 with `E = A_i ∖ K`: the scaled Poincaré inequality on the annulus and the
near-optimality of the mean.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PoincareForms

variable {d : ℕ}

private theorem eLpNorm_const_average_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) (hμ : μ ≠ 0) {f : α → ℝ}
    (hf : MemLp f q μ) (m : ℝ) :
    eLpNorm (fun _ => (⨍ x, f x ∂μ) - m) q μ ≤ eLpNorm (fun x => f x - m) q μ := by
  have hfi : Integrable f μ := hf.integrable hq
  have hV : μ univ ≠ 0 := Measure.measure_univ_eq_zero.not.mpr hμ
  have hVt : μ univ ≠ ⊤ := measure_ne_top μ univ
  have hreal : μ.real univ ≠ 0 := (ENNReal.toReal_pos hV hVt).ne'
  have hsub : (⨍ x, f x ∂μ) - m = (μ.real univ)⁻¹ * ∫ x, (f x - m) ∂μ := by
    rw [average_eq, integral_sub hfi (integrable_const m), integral_const, smul_eq_mul,
      smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hreal]
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hg : AEStronglyMeasurable (fun x => f x - m) μ :=
    hf.aestronglyMeasurable.sub aestronglyMeasurable_const
  -- the `L¹` norm is bounded by the `L^q` norm
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := q) hq hg
  rw [ENNReal.toReal_one, div_one] at h1
  have hint : ‖∫ x, (f x - m) ∂μ‖ₑ ≤ eLpNorm (fun x => f x - m) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm hg]
    exact enorm_integral_le_lintegral_enorm _
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  rw [eLpNorm_const _ hq0 hμ, hsub, enorm_mul]
  have hinv : ‖(μ.real univ)⁻¹‖ₑ = (μ univ)⁻¹ := by
    rw [Real.enorm_eq_ofReal (inv_nonneg.mpr measureReal_nonneg), measureReal_def,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hV hVt)]
    exact congrArg Inv.inv (ENNReal.ofReal_toReal hVt)
  rw [hinv]
  calc (μ univ)⁻¹ * ‖∫ x, (f x - m) ∂μ‖ₑ * μ univ ^ (1 / q.toReal)
      ≤ (μ univ)⁻¹ * (eLpNorm (fun x => f x - m) q μ * μ univ ^ (1 - 1 / q.toReal)) *
          μ univ ^ (1 / q.toReal) := by
        gcongr
        exact hint.trans h1
    _ = eLpNorm (fun x => f x - m) q μ := by
        have hp : μ univ ^ (1 - 1 / q.toReal) * μ univ ^ (1 / q.toReal) = μ univ := by
          rw [← ENNReal.rpow_add _ _ hV hVt, sub_add_cancel, ENNReal.rpow_one]
        calc _ = (μ univ)⁻¹ * eLpNorm (fun x => f x - m) q μ *
              (μ univ ^ (1 - 1 / q.toReal) * μ univ ^ (1 / q.toReal)) := by ring
          _ = _ := by
            rw [hp, mul_right_comm, ENNReal.inv_mul_cancel hV hVt, one_mul]

/-- Near-optimality of the mean: `‖f - (f)‖_q ≤ 2 ‖f - m‖_q` for every constant `m`. -/
private theorem eLpNorm_sub_average_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) {f : α → ℝ}
    (hf : MemLp f q μ) (m : ℝ) :
    eLpNorm (fun x => f x - ⨍ y, f y ∂μ) q μ ≤ 2 * eLpNorm (fun x => f x - m) q μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have he : (fun x => f x - ⨍ y, f y ∂μ) =
      (fun x => f x - m) - fun _ => (⨍ y, f y ∂μ) - m := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [he, two_mul]
  refine (eLpNorm_sub_le hq).trans (add_le_add_right ?_ _)
  exact eLpNorm_const_average_sub_le hq hqt hμ hf m

/-- **Oscillation about a partial mean on `clearA`** (Section 11): for a global
`W^{1,2d}` function `w` and `E ⊆ A`, `‖w - (w)_E‖_{L^{2d}(E)} ≤ C R ‖∇w‖_{L^{2d}(A)}`. -/
theorem patch_annulus_oscillation (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (R : ℝ), 0 < R →
      ∀ w : W1pFunction (univ : Set (Vec d)) (2 * d : ℕ), ∀ E : Set (Vec d),
        E ⊆ clearA x R →
        eLpNorm (fun y => w.toFun y - ⨍ z in E, w.toFun z) (2 * d : ℕ) (volume.restrict E) ≤
          ENNReal.ofReal (C * R) * vecLpNorm (2 * d : ℕ) (clearA x R) w.grad := by
  have hd2 : (1 : ℝ) < (2 * d : ℕ) := by exact_mod_cast (show 1 < 2 * d by omega)
  obtain ⟨C, hC, hP⟩ := exists_poincare_shell (d := d) (q := 16 / 11) (t := (2 * d : ℕ))
    (by omega) (by norm_num) hd2
  rw [ENNReal.ofReal_natCast] at hP
  refine ⟨2 * (C * 1.1), by positivity, ?_⟩
  intro x R hR w E hE
  let q : ℝ≥0∞ := (2 * d : ℕ)
  have hq : 1 ≤ q := by
    dsimp only [q]; exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hqt : q ≠ ⊤ := ENNReal.natCast_ne_top _
  have hr : 0 < 1.1 * R := by positivity
  have hset : roundAnnulus x (1.1 * R) (16 / 11 * (1.1 * R)) = clearA x R := by
    ext y
    rw [Foundations.mem_roundAnnulus hr.le (by positivity)]
    change _ ↔ 1.10 * R < vecEuclideanNorm (y - x) ∧ vecEuclideanNorm (y - x) < 1.60 * R
    rw [show (16 / 11 : ℝ) * (1.1 * R) = 1.60 * R by ring, show (1.10 : ℝ) = 1.1 by norm_num]
  have hP' := hP x (1.1 * R) hr
  rw [hset] at hP'
  let A := clearA x R
  have hA : IsOpen A := by
    change IsOpen (clearA x R)
    rw [← hset]
    exact Foundations.isOpen_roundAnnulus x _ _
  have hAfin : volume A < ⊤ := by
    change volume (clearA x R) < ⊤
    rw [← hset]
    exact Foundations.volume_roundAnnulus_lt_top x _ (by positivity)
  have hApos : 0 < volume A := by
    change 0 < volume (clearA x R)
    rw [← hset]
    exact Foundations.volume_roundAnnulus_pos (by omega) x hr.le
      (lt_mul_of_one_lt_left hr (by norm_num))
  let v : W1pFunction A q :=
    ⟨w.toFun, w.grad, w.memLp.mono_measure (Measure.restrict_mono_set _ (subset_univ _)),
      fun i => (w.gradMemLp i).mono_measure (Measure.restrict_mono_set _ (subset_univ _)),
      w.hasWeakGradient.restrict hA (subset_univ _)⟩
  let m := integralAverage A w.toFun
  have h := hP' v
  change avgLpNorm q A (fun y => w.toFun y - m) ≤
    ENNReal.ofReal (C * (1.1 * R)) * avgLpNorm q A (fun y => vecEuclideanNorm (w.grad y)) at h
  rw [avgLpNorm_eq_mul_eLpNorm q hAfin.ne, avgLpNorm_eq_mul_eLpNorm q hAfin.ne] at h
  let M : ℝ≥0∞ := (volume A)⁻¹ ^ (1 / q).toReal
  have hM : M ≠ 0 := (ENNReal.rpow_pos (ENNReal.inv_pos.mpr hAfin.ne)
    (ENNReal.inv_ne_top.mpr hApos.ne')).ne'
  have hMt : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.inv_ne_top.mpr hApos.ne')
  have h' : eLpNorm (fun y => w.toFun y - m) q (volume.restrict A) ≤
      ENNReal.ofReal (C * (1.1 * R)) * vecLpNorm q A w.grad := by
    rw [mul_left_comm] at h
    exact (ENNReal.mul_le_mul_iff_right hM hMt).mp h
  have : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hE).trans_lt hAfin).ne
  have hwE : MemLp w.toFun q (volume.restrict E) :=
    w.memLp.mono_measure (Measure.restrict_mono_set _ (subset_univ _))
  calc eLpNorm (fun y => w.toFun y - ⨍ z in E, w.toFun z) q (volume.restrict E)
      ≤ 2 * eLpNorm (fun y => w.toFun y - m) q (volume.restrict E) :=
        eLpNorm_sub_average_le hq hqt hwE m
    _ ≤ 2 * eLpNorm (fun y => w.toFun y - m) q (volume.restrict A) :=
        mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hE)) _
    _ ≤ 2 * (ENNReal.ofReal (C * (1.1 * R)) * vecLpNorm q A w.grad) := mul_le_mul_right h' _
    _ = ENNReal.ofReal (2 * (C * 1.1) * R) * vecLpNorm q A w.grad := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring

end IsotropicDrift.Foundations.PatchBounds
