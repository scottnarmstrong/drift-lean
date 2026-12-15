/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.ConnectedCover
public import IsotropicDrift.Foundations.Poincare.SegmentRiesz
import PDEFoundation.Measure.FiniteCoverLp
import PDEFoundation.Measure.LpPower
import PDEFoundation.Sobolev.H1.Mean

/-!
# Critical Sobolev–Poincaré on connected finite segment covers

Anchor the local critical estimates at reference means and use the
squared Poincaré estimate to compare those means to the full-domain
mean. This provides the common analytic step for the annular Poincaré estimates.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

private theorem eLpNorm_two_le_of_sq_le {μ : Measure (Vec d)} {f g : Vec d → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {L : ℝ} (hL : 0 ≤ L)
    (h : (∫ x, f x ^ 2 ∂μ) ≤ L ^ 2 * ∫ x, g x ^ 2 ∂μ) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal L * eLpNorm g 2 μ := by
  rw [← ENNReal.toReal_le_toReal hf.eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hL]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hL ENNReal.toReal_nonneg)
  rw [mul_pow, toReal_eLpNorm_two_sq_eq_integral_sq hf, toReal_eLpNorm_two_sq_eq_integral_sq hg]
  exact h

private theorem enorm_integralAverage_le {B : Set (Vec d)} (hBpos : 0 < volume B)
    (hBfin : volume B < ∞) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict B)) :
    ‖integralAverage B f‖ₑ ≤
      (volume B)⁻¹ * (volume B) ^ (1 / (2 : ℝ)) * eLpNormOn B 2 f := by
  have hvol : 0 < (volume B).toReal := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  have hscale : ENNReal.ofReal ((volume B).toReal⁻¹) = (volume B)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hvol, ENNReal.ofReal_toReal hBfin.ne]
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hf
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    show 1 / (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hh
  unfold integralAverage
  rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hvol.le), hscale]
  calc
    _ ≤ (volume B)⁻¹ * eLpNorm f 1 (volume.restrict B) := by
      rw [eLpNorm_one_eq_lintegral_enorm hf]
      exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
    _ ≤ (volume B)⁻¹ * (eLpNorm f 2 (volume.restrict B) * (volume B) ^ (1 / (2 : ℝ))) :=
      mul_le_mul_right hh _
    _ = _ := by unfold eLpNormOn volumeOn; ring

/-- Critical Sobolev–Poincaré on a connected finite segment cover.
The geometric data determine the constant before the Sobolev function is chosen. -/
theorem exists_critical_sobolev_of_segment_cover (hd : 3 ≤ d) {W : Set (Vec d)}
    (hW : IsOpen W) (hconn : IsPreconnected W) (hWpos : 0 < volume W) (hWfin : volume W < ∞)
    {ι : Type} [Fintype ι] (A B : ι → Set (Vec d)) (hcover : (⋃ i, A i) = W)
    (hA : ∀ i, IsOpen (A i)) (hAne : ∀ i, (A i).Nonempty)
    (hB : ∀ i, MeasurableSet (B i)) (hBpos : ∀ i, 0 < volume (B i)) (hBW : ∀ i, B i ⊆ W)
    (hseg : ∀ i x, x ∈ A i → ∀ b, b ∈ B i → ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • x + t • b ∈ W)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ W, ∀ b ∈ W, vecEuclideanNorm (b - x) ≤ D) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : H1Function W,
      eLpNormOn W (ENNReal.ofReal (sobolevConjugate d 2))
        (fun x => u x - integralAverage W u) ≤ C * euclideanFieldELpNormOn W 2 u.grad := by
  classical
  let p := ENNReal.ofReal (sobolevConjugate d 2)
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hp : 1 ≤ p := by
    apply ENNReal.one_le_ofReal.mpr
    unfold sobolevConjugate
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hpfin : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hAW (i : ι) : A i ⊆ W := hcover ▸ subset_iUnion A i
  have hAfin (i : ι) := (measure_mono (μ := volume) (hAW i)).trans_lt hWfin
  have hBfin (i : ι) := (measure_mono (μ := volume) (hBW i)).trans_lt hWfin
  have hpatch (i : ι) :
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : H1Function W,
        eLpNormOn (A i) p (fun x => u x - integralAverage (B i) u) ≤
          C * euclideanFieldELpNormOn W 2 u.grad :=
    eLpNorm_sub_average_le_of_segments hd hW (hA i).measurableSet
      (hB i) (hAW i) (hBW i) hWfin (hBpos i) (hseg i) hD
      (fun x hx b hb => by rw [vecEuclideanNorm_sub_comm]; exact hdiam x (hAW i hx) b (hBW i hb))
  choose C hC hCbound using hpatch
  obtain ⟨L, hL, hP⟩ := exists_poincare_sq_of_segment_cover hW hconn hWpos hWfin
    A B hcover hA hAne hB hBpos hBW hseg hdiam
  let J (i : ι) := (volume (B i))⁻¹ * (volume (B i)) ^ (1 / (2 : ℝ))
  let T (i : ι) := (volume (A i)) ^ (1 / p.toReal)
  let K (i : ι) := C i + J i * ENNReal.ofReal (Real.sqrt L) * T i
  have hK (i : ι) : K i ≠ ∞ := by
    refine ENNReal.add_ne_top.mpr ⟨hC i, ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_
      ENNReal.ofReal_ne_top) ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hBpos i).ne')
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hBfin i).ne)
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (hAfin i).ne
  refine ⟨∑ i, K i, ENNReal.sum_ne_top.mpr fun i _ => hK i, fun f => ?_⟩
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hWfin.ne
  let u := f.subAverage
  have hu : MeanZeroOn W u := f.meanZeroOn_subAverage hWpos hWfin
  have hvalues : u.toFun = fun x => f x - integralAverage W f :=
    funext (H1Function.subAverage_apply f)
  have hgradient : u.grad = f.grad := funext (H1Function.grad_subAverage f)
  rw [← hvalues, ← hgradient]
  let E := euclideanFieldELpNormOn W 2 u.grad
  have hEfin : E ≠ ∞ := u.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_ne_top
  have hL2 : eLpNormOn W 2 u ≤ ENNReal.ofReal (Real.sqrt L) * E := by
    apply eLpNorm_two_le_of_sq_le u.memL2 u.gradMemL2.memLp_vecEuclideanNorm (Real.sqrt_nonneg L)
    simpa only [vecEuclideanNorm_sq, Real.sq_sqrt hL,
      integralAverage_eq_zero_of_meanZeroOn hu, sub_zero] using hP u
  have hloc (i : ι) : eLpNormOn (A i) p u ≤ K i * E := by
    let c := integralAverage (B i) u
    have hc : ‖c‖ₑ ≤ J i * (ENNReal.ofReal (Real.sqrt L) * E) := by
      refine (enorm_integralAverage_le (hBpos i) (hBfin i)
        (memLpOn_mono (hBW i) u.memL2).aestronglyMeasurable).trans ?_
      refine mul_le_mul_right ?_ _
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono (hBW i) le_rfl)).trans hL2
    have heq : u.toFun = (fun x => u x - c) + (fun _ => c) := by
      funext x
      simp only [Pi.add_apply, sub_add_cancel]
    calc
      _ ≤ eLpNormOn (A i) p (fun x => u x - c) + eLpNormOn (A i) p (fun _ => c) := by
        rw [show eLpNormOn (A i) p u = eLpNormOn (A i) p
          ((fun x => u x - c) + (fun _ => c)) from congrArg (eLpNormOn (A i) p) heq]
        exact eLpNorm_add_le hp
      _ ≤ C i * E + (J i * (ENNReal.ofReal (Real.sqrt L) * E)) * T i := by
        apply add_le_add (hCbound i u)
        unfold eLpNormOn volumeOn T
        rw [eLpNorm_const' c hp0 hpfin, Measure.restrict_apply_univ]
        exact mul_le_mul_left hc _
      _ = _ := by dsimp [K]; ring
  have hM (i : ι) : MemLp u.toFun p (volumeOn (A i)) :=
    (hloc i).trans_lt (ENNReal.mul_lt_top (hK i).lt_top hEfin.lt_top)
  have hcov : W ⊆ ⋃ i ∈ (Finset.univ : Finset ι), A i := by
    simpa only [Finset.mem_univ, iUnion_true, hcover] using (subset_rfl : W ⊆ W)
  calc
    _ ≤ ∑ i, eLpNormOn (A i) p u :=
      (memLp_and_eLpNorm_le_sum_of_finset_cover hp u.toFun A Finset.univ W
        (fun i _ => (hA i).measurableSet) hW.measurableSet hcov (fun i _ => hM i)).2
    _ ≤ ∑ i, K i * E := Finset.sum_le_sum fun i _ => hloc i
    _ = _ := (Finset.sum_mul ..).symm

end IsotropicDrift.Foundations.Poincare
