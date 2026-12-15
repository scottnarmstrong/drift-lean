/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.MorreySobolev
public import IsotropicDrift.Foundations.Extension.Domains
public import PDEFoundation.Sobolev.Inequalities.ConvexPoincare
public import PDEFoundation.Sobolev.W1p.LinearChangeAffine

/-! # Morrey up to the boundary of a ball

Use the library round extension at unit scale after subtracting the mean.
This controls the extension gradient by the original gradient alone.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

private theorem exists_holder_on_unitBall_of_w1p (hd : 2 ≤ d) {p : ℝ}
    (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1pFunction (euclideanBall (0 : Vec d) 1) (ENNReal.ofReal p),
      ∃ v : Vec d → ℝ, v =ᵐ[volumeOn (euclideanBall (0 : Vec d) 1)] u.toFun ∧
        EuclideanHolderSeminormLE (euclideanBall (0 : Vec d) 1) v (1 - d / p)
          (C * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
            (volumeOn (euclideanBall (0 : Vec d) 1))).toReal) := by
  have hd' : 1 ≤ d := by omega
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let B := euclideanBall (0 : Vec (n + 1)) 1
  let P := ENNReal.ofReal p
  have hp₁ : 1 ≤ p := by
    have hd1 : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd'
    exact hd1.trans hp.le
  let : Fact (1 ≤ P) := ⟨ENNReal.one_le_ofReal.mpr hp₁⟩
  let : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_volumeOn_euclideanBall 0 (by norm_num)
  have hpD : ((n + 1 : ℕ) : ℝ≥0∞) < P :=
    (ENNReal.lt_ofReal_iff_toReal_lt (by finiteness)).mpr
      (by simpa only [ENNReal.toReal_natCast] using hp)
  obtain ⟨C, hC, hmorrey⟩ := exists_holder_on_halfBall_of_w1p hd hpD
  obtain ⟨A, E, hE⟩ := Extension.exists_w1p_extension_euclideanBall (0 : Vec (n + 1))
    (by norm_num : 0 < (1 : ℝ)) hp₁
  let K : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * 2) + 1
  let L : ℝ≥0∞ := (A : ℝ≥0∞) * K
  have hL : L ≠ ∞ := by dsimp [L, K]; finiteness
  refine ⟨C * (L.toReal + 1), mul_pos hC (by positivity), ?_⟩
  intro u
  let w := u.subAverage
  let wE := E w
  have hpow : eLpNorm w.toFun P (volumeOn B) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * 2) *
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) P (volumeOn B) := by
    have h := meanZeroPoincare_on_euclideanBall_unnormalized hp₁ 0 (by norm_num : 0 < (1 : ℝ))
      w (u.meanZeroOn_subAverage (volume_euclideanBall_pos 0 (by norm_num))
        (volume_euclideanBall_ne_top 0 (by norm_num)).lt_top)
    simpa only [eLpNormOn, euclideanFieldELpNormOn, w, W1pFunction.subAverage_grad, mul_one] using h
  have hW : w1pNorm B p w ≤ K *
      eLpNorm (fun x => vecEuclideanNorm (u.grad x)) P (volumeOn B) := by
    unfold w1pNorm w1pPairNorm
    simp only [w, W1pFunction.subAverage_grad, K, add_mul, one_mul]
    gcongr
  let e := wE.restrict (isOpen_euclideanBall 0 2) (Set.subset_univ _)
  have hnorm :
      eLpNorm (fun x => vecEuclideanNorm (e.grad x)) P (volumeOn (euclideanBall 0 2)) ≤
        L * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) P (volumeOn B) := calc
    _ ≤ eLpNorm (fun x => vecEuclideanNorm (wE.grad x)) P (volumeOn Set.univ) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono (Set.subset_univ _) le_rfl)
    _ ≤ w1pNorm Set.univ p wE := le_add_left (le_refl _)
    _ ≤ (A : ℝ≥0∞) * w1pNorm B p w := (hE w).2.2
    _ ≤ (A : ℝ≥0∞) * (K *
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) P (volumeOn B)) :=
      mul_le_mul_right hW _
    _ = _ := by dsimp only [L]; rw [mul_assoc]
  obtain ⟨v, hv, hvH⟩ := hmorrey 0 2 (by norm_num) e
  rw [show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.toReal_ofReal (zero_le_one.trans hp₁)] at hvH
  have heq : v =ᵐ[volumeOn B] e.toFun := by simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hv
  refine ⟨fun x => v x + integralAverage B u.toFun, ?_, ?_⟩
  · filter_upwards [heq, ae_restrict_mem (isOpen_euclideanBall (0 : Vec (n + 1)) 1).measurableSet]
      with x hx hxB
    have hwx : e.toFun x = w.toFun x := (hE w).1 hxB
    rw [hx, hwx]
    change w x + integralAverage B u.toFun = u.toFun x
    exact (congrArg (· + integralAverage B u.toFun)
      (W1pFunction.subAverage_apply u x)).trans (sub_add_cancel _ _)
  · have hg := u.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_ne_top
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hL hg) hnorm
    rw [ENNReal.toReal_mul] at ht
    intro x hx y hy
    rw [add_sub_add_right_eq_sub]
    refine (hvH x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
      (vecEuclideanNorm_nonneg _) _))
    exact (mul_le_mul_of_nonneg_left ht hC.le).trans (by
      rw [mul_assoc]
      gcongr
      linarith)

private theorem morrey_jacobian_toReal {r p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    (ENNReal.ofReal (r ^ d) ^ (1 / ENNReal.ofReal p).toReal).toReal =
      r ^ ((d : ℝ) / p) := by
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
    one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hr.le, div_eq_mul_inv]

/-- Sobolev–Morrey on the full round ball, with the scale-independent
unnormalized gradient coefficient and exponent `1 - d / p`. -/
theorem exists_holder_on_ball_of_w1p (hd : 2 ≤ d) {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (euclideanBall c R) (ENNReal.ofReal p),
        ∃ v : Vec d → ℝ, v =ᵐ[volumeOn (euclideanBall c R)] u.toFun ∧
          EuclideanHolderSeminormLE (euclideanBall c R) v (1 - d / p)
            (C * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
              (volumeOn (euclideanBall c R))).toReal) := by
  obtain ⟨C, hC, hunit⟩ := exists_holder_on_unitBall_of_w1p hd hp
  refine ⟨C, hC, ?_⟩
  intro c R hR u
  let q := R⁻¹
  let b := -(q • c)
  let B₀ := euclideanBall (0 : Vec d) 1
  let B := euclideanBall c R
  have hq : 0 < q := inv_pos.mpr hR
  have hp' : 0 < p := (by positivity : 0 < (d : ℝ)).trans hp
  have hB : affineDomain c R B₀ = B := translateSet_smul_unitBall c hR
  have hD : affineDomain b q B = B₀ := hB ▸ affineDomain_inverse B₀ c hR
  let w := W1pFunction.congrSet hD (affineW1p u b hq)
  have hT (x : Vec d) : q⁻¹ • (x - b) = R • x + c := by
    dsimp only [b, q]
    rw [inv_inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ hR.ne']
  obtain ⟨v, hv, hh⟩ := hunit w
  have haff := measurePreserving_affineInv c hR B₀
  have hback := haff.quasiMeasurePreserving.ae_eq_comp
    (Measure.ae_smul_measure hv (ENNReal.ofReal (R ^ d)))
  rw [hB] at hback
  have hnorm := eLpNormOn_affineW1p_grad u b hq
  have hnorm' : eLpNormOn B₀ (ENNReal.ofReal p) (fun x => vecEuclideanNorm (w.grad x)) =
      ENNReal.ofReal (q ^ d) ^ (1 / ENNReal.ofReal p).toReal *
        eLpNormOn B (ENNReal.ofReal p) (fun x => vecEuclideanNorm (u.grad x)) := by
    simp only [w, W1pFunction.congrSet_grad]
    rw [← hD]
    exact hnorm
  have hrNorm := congrArg ENNReal.toReal hnorm'
  rw [ENNReal.toReal_mul, morrey_jacobian_toReal hq hp'] at hrNorm
  refine ⟨fun x => R * v (q • (x - c)), ?_, ?_⟩
  · filter_upwards [hback] with x hx
    change v (q • (x - c)) = w.toFun (q • (x - c)) at hx
    rw [hx]
    simp only [w, W1pFunction.congrSet_toFun, affineW1p_toFun, hT]
    rw [show R • (q • (x - c)) = x - c by exact smul_inv_smul₀ hR.ne' _,
      sub_add_cancel, ← mul_assoc, show R * q = 1 by exact mul_inv_cancel₀ hR.ne', one_mul]
  · intro x hx y hy
    change x ∈ B at hx
    change y ∈ B at hy
    rw [← hB, mem_affineDomain_iff hR.ne'] at hx hy
    have hxy := hh _ hx _ hy
    have hs : q • (x - c) - q • (y - c) = q • (x - y) := by
      rw [← smul_sub]
      congr 1
      abel
    rw [hs, vecEuclideanNorm_smul, abs_of_pos hq,
      Real.mul_rpow hq.le (vecEuclideanNorm_nonneg _)] at hxy
    change |R * v (q • (x - c)) - R * v (q • (y - c))| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hR]
    have hscale : R * (q ^ ((d : ℝ) / p) * q ^ (1 - d / p)) = 1 := by
      rw [← Real.rpow_add hq, show (d : ℝ) / p + (1 - d / p) = 1 by ring, Real.rpow_one]
      exact mul_inv_cancel₀ hR.ne'
    calc
      _ ≤ R * (C * (eLpNormOn B₀ (ENNReal.ofReal p)
          (fun x => vecEuclideanNorm (w.grad x))).toReal *
          (q ^ (1 - d / p) * vecEuclideanNorm (x - y) ^ (1 - d / p))) :=
        mul_le_mul_of_nonneg_left hxy hR.le
      _ = (R * (q ^ ((d : ℝ) / p) * q ^ (1 - d / p))) *
            (C * (eLpNormOn B (ENNReal.ofReal p) (fun x => vecEuclideanNorm (u.grad x))).toReal *
              vecEuclideanNorm (x - y) ^ (1 - d / p)) := by
        rw [hrNorm]
        ring
      _ = _ := by rw [hscale, one_mul]; rfl

end IsotropicDrift.Foundations.Scaling
