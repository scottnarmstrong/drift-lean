/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.BallMaximalStrongNorm

/-!
# Maximal functions of a positive power

Section 4 of an earlier version. The exterior gradient estimate uses the
uncentered maximal function at exponent (p/s), where (s=3/2).
The quadratic case in EllipticRegularityLean's `QuadraticBallMaximalStrong` uses the same
power transport.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Extension

/-- The (s)-mean maximal function on round balls. -/
@[expose] noncomputable def powerBallMaximal {d : ℕ} (s : ℝ) (f : Vec d → ℝ)
    (x : Vec d) : ℝ≥0∞ :=
  uncenteredBallMaximal (fun y => |f y| ^ s) x ^ (1 / s)

private theorem memLp_abs_rpow {d : ℕ} {f : Vec d → ℝ} {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (fun x => |f x| ^ s) (ENNReal.ofReal (p / s)) volume := by
  have he : ENNReal.ofReal (p / s) * ENNReal.ofReal s = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (div_nonneg hp.le hs.le), div_mul_cancel₀ _ hs.ne']
  have hn : eLpNorm (fun x => |f x| ^ s) (ENNReal.ofReal (p / s)) volume =
      eLpNorm f (ENNReal.ofReal p) volume ^ s := by
    simp_rw [← Real.norm_eq_abs]
    rw [eLpNorm_norm_rpow _ hf.aestronglyMeasurable hs, he]
  exact memLp_iff.mpr (hn.trans_lt (ENNReal.rpow_lt_top_of_nonneg hs.le hf.eLpNorm_lt_top.ne))

/-- Strong (L^p) bound for the (s)-mean maximal function at (p>s>0). -/
theorem eLpNorm_powerBallMaximal_le {d : ℕ} {f : Vec d → ℝ} {p s : ℝ}
    (hs : 0 < s) (hp : s < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (powerBallMaximal s f) (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (2 * (((3 : ℝ) ^ d * (p / s) / (p / s - 1)) ^ (1 / (p / s))))) ^
        (1 / s) * eLpNorm f (ENNReal.ofReal p) volume := by
  let q := p / s
  let g := fun x => |f x| ^ s
  have hp₀ : 0 < p := hs.trans hp
  have hq : 1 < q := (lt_div_iff₀ hs).mpr (by simpa only [one_mul] using hp)
  have he₁ : ENNReal.ofReal p * ENNReal.ofReal (1 / s) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul hp₀.le]
    congr 1
    dsimp [q]
    ring
  have he₂ : ENNReal.ofReal q * ENNReal.ofReal s = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (div_nonneg hp₀.le hs.le), div_mul_cancel₀ _ hs.ne']
  have hnorm : eLpNorm g (ENNReal.ofReal q) volume = eLpNorm f (ENNReal.ofReal p) volume ^ s := by
    change eLpNorm (fun x => |f x| ^ s) (ENNReal.ofReal q) volume = _
    simp_rw [← Real.norm_eq_abs]
    rw [eLpNorm_norm_rpow _ hf.aestronglyMeasurable hs, he₂]
  have hb := eLpNorm_uncenteredBallMaximal_le g hq (memLp_abs_rpow hp₀ hs hf)
  have hroot : 0 < 1 / s := one_div_pos.mpr hs
  have hm := eLpNorm_enorm_rpow (uncenteredBallMaximal g)
    (measurable_uncenteredBallMaximal _).aestronglyMeasurable hroot
    (p := ENNReal.ofReal p) (μ := volume)
  simp only [enorm_eq_self] at hm
  change eLpNorm (fun x => uncenteredBallMaximal g x ^ (1 / s)) (ENNReal.ofReal p) volume ≤ _
  rw [hm, he₁]
  refine (ENNReal.rpow_le_rpow hb hroot.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hroot.le, hnorm, ← ENNReal.rpow_mul,
    mul_one_div_cancel hs.ne', ENNReal.rpow_one]

/-- A local (L^s) norm is bounded by the full ball volume to the power
(1/s) and the power maximal function of the observed data. -/
theorem eLpNorm_restrict_le_powerBallMaximal {d : ℕ} {x c : Vec d} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hx : x ∈ euclideanBall c r)
    {f : Vec d → ℝ} {S T : Set (Vec d)} (hS : MeasurableSet S)
    (hsub : S ⊆ euclideanBall c r) (hST : S ⊆ T)
    (hf : AEStronglyMeasurable f (volume.restrict S)) :
    eLpNorm f (ENNReal.ofReal s) (volume.restrict S) ≤
      volume (euclideanBall c r) ^ (1 / s) * powerBallMaximal s (T.indicator f) x := by
  let B := euclideanBall c r
  let V := volume B
  let g := fun y => |T.indicator f y| ^ s
  have hV₀ : V ≠ 0 := (volume_euclideanBall_pos _ hr).ne'
  have hVt : V ≠ ⊤ := volume_euclideanBall_ne_top _ hr.le
  have hn : eLpNorm f (ENNReal.ofReal s) (volume.restrict S) =
      (∫⁻ y in S, ENNReal.ofReal |f y| ^ s) ^ (1 / s) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; exact hs.not_ge) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hs.le]
    simp only [Real.enorm_eq_ofReal_abs]
  have hpoint (y : Vec d) (hy : y ∈ S) :
      ENNReal.ofReal |f y| ^ s = ENNReal.ofReal |g y| := by
    change _ = ENNReal.ofReal (abs (|T.indicator f y| ^ s))
    rw [indicator_of_mem (hST hy), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le]
  have hI : (∫⁻ y in S, ENNReal.ofReal |f y| ^ s) ≤ ∫⁻ y in B, ENNReal.ofReal |g y| := by
    rw [setLIntegral_congr_fun hS hpoint]
    exact lintegral_mono_set hsub
  rw [hn]
  apply (ENNReal.rpow_le_rpow hI (one_div_nonneg.mpr hs.le)).trans
  have huv := lintegralAverage_le_uncenteredBallMaximal g hr hx
  change _ ≤ V ^ (1 / s) * (uncenteredBallMaximal g x) ^ (1 / s)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hs.le)]
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hs.le)
  calc
    _ = V * (V⁻¹ * ∫⁻ y in B, ENNReal.ofReal |g y|) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hV₀ hVt, one_mul]
    _ ≤ _ := mul_le_mul_right huv _

end IsotropicDrift.Foundations.Extension
