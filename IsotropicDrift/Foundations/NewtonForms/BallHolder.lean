/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Geometry.EuclideanBall.Basic
public import PDEFoundation.Regularity.Holder
import IsotropicDrift.Foundations.NewtonForms.BallGlobal
import IsotropicDrift.Foundations.Scaling.MorreyBall
import SobolevStatements.ConvexSobolevPoincare

/-! # `C^{1,1/2}` for the Dirichlet problem on a ball

For `f ∈ L^{2d}(B_R)` and `w ∈ H¹₀(B_R)` with `-Δ w = f`, every component of
`∇w` has a representative which is `1/2`-Hölder on the whole ball, with
seminorm at most `C(d) ‖f‖_{2d}`. This is Morrey's inequality applied to the
global `W^{2,2d}` estimate of `BallGlobal`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE

variable {d : ℕ}

/-- On a ball, an `L²` function whose weak gradient is in `L^{2d}` belongs to
`L^{2d}`; this is a finite iteration of the Sobolev--Poincaré inequality. -/
private theorem memLp_two_dim_of_gradient (hd : 3 ≤ d) (c : Vec d) {R : ℝ} (hR : 0 < R)
    {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hu : MemLp u 2 (volumeOn (euclideanBall c R)))
    (hG : GradMemLpOn (euclideanBall c R) (ENNReal.ofReal (2 * (d : ℝ))) G)
    (hw : HasWeakGradientOn (euclideanBall c R) u G) :
    MemLp u (ENNReal.ofReal (2 * (d : ℝ))) (volumeOn (euclideanBall c R)) := by
  let B := euclideanBall c R
  let μ := volumeOn B
  have : IsFiniteMeasure μ := ⟨by
    rw [show μ univ = volume B from Measure.restrict_apply_univ B]
    exact (volume_euclideanBall_ne_top c hR.le).lt_top⟩
  obtain ⟨C, -, hS⟩ := exists_convexSobolevPoincare_constant d (by omega)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  let κ : ℝ := (d : ℝ) / ((d : ℝ) - 1)
  have hκ : 1 < κ := (one_lt_div hd1).mpr (by linarith)
  let s : ℕ → ℝ := fun n => min (2 * (d : ℝ)) (2 * κ ^ n)
  have hs2 (n : ℕ) : 2 ≤ s n :=
    le_min (by linarith) (le_mul_of_one_le_right zero_le_two (one_le_pow₀ hκ.le))
  have hstep (n : ℕ) : MemLp u (ENNReal.ofReal (s n)) μ := by
    induction n with
    | zero =>
      have h0 : s 0 = 2 := by
        change min (2 * (d : ℝ)) (2 * κ ^ 0) = 2
        rw [pow_zero, mul_one, min_eq_right (by linarith)]
      rw [h0, ENNReal.ofReal_ofNat]
      exact hu
    | succ n ih =>
      let r : ℝ := min (s n) ((d : ℝ) - 1 / 2)
      have hr2 : 2 ≤ r := le_min (hs2 n) (by linarith)
      have hr1 : 1 ≤ r := by linarith
      have hrd : r < d := (min_le_right _ _).trans_lt (by linarith)
      have hr2d : r ≤ 2 * (d : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
      have hur : MemLp u (ENNReal.ofReal r) μ :=
        ih.mono_exponent (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      have hGr : GradMemLpOn B (ENNReal.ofReal r) G := fun i =>
        (hG i).mono_exponent (ENNReal.ofReal_le_ofReal hr2d)
      let v : W1pFunction B (ENNReal.ofReal r) :=
        { toFun := u, grad := G, memLp := hur, gradMemLp := hGr, hasWeakGradient := hw }
      have hball : IsOpenBoundedConvexDomain B :=
        isOpenBoundedConvexDomain_euclideanBall c hR
      have hne : B.Nonempty := ⟨c, by
        rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_self]
        simpa [vecEuclideanNorm, vecNormSq, vecDot] using hR⟩
      have hD : HasEuclideanDiameterLE B (2 * R) := by
        intro x hx y hy
        have h₁ := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
        have h₂ := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
        have h := vecEuclideanNorm_add_le (x - c) (-(y - c))
        rw [vecEuclideanNorm_neg, show x - c + -(y - c) = x - y by abel] at h
        linarith
      have h := hS r hr1 hrd B (2 * R) hball hne hD v
      have hv0 : volume B ≠ 0 := (volume_euclideanBall_pos c hR).ne'
      have hvt : volume B ≠ ⊤ := volume_euclideanBall_ne_top c hR.le
      let t : ℝ := sobolevConjugate d r
      have ht : 0 < t := sobolevConjugate_pos (by linarith) hrd
      have hgm : MemLp (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal r) μ := by
        have h' := (gradMemLpOn_iff_memLp_toHilbertVecField.mp hGr).norm
        refine h'.congr_norm (h'.aestronglyMeasurable.congr (Filter.Eventually.of_forall
          fun x => ?_)) (Filter.Eventually.of_forall fun x => ?_)
        · exact norm_toHilbertVecField_apply _ x
        · rw [norm_toHilbertVecField_apply]
      have hrhs : ENNReal.ofReal (C * (r * ((d : ℝ) - 1) / ((d : ℝ) - r)) * (2 * R)) *
          euclideanFieldELpMeanNormOn B (ENNReal.ofReal r) G < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        change eLpMeanNormOn B (ENNReal.ofReal r) (fun x => vecEuclideanNorm (G x)) < ⊤
        rw [eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hvt.lt_top]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
          (ENNReal.inv_ne_top.mpr hv0)) hgm.eLpNorm_lt_top
      have hosc : MemLp (fun x => u x - integralAverage B u) (ENNReal.ofReal t) μ := by
        have h' := lt_of_le_of_lt h hrhs
        change eLpMeanNormOn B (ENNReal.ofReal t) (fun x => u x - integralAverage B u) < ⊤
          at h'
        rw [eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hvt.lt_top] at h'
        have hfac : (volume B)⁻¹ ^ (1 / ENNReal.ofReal t).toReal ≠ 0 :=
          (ENNReal.rpow_pos (ENNReal.inv_pos.mpr hvt)
            (ENNReal.inv_ne_top.mpr hv0)).ne'
        change eLpNorm _ _ μ < ⊤
        by_contra hc
        rw [not_lt, top_le_iff] at hc
        change _ * eLpNorm (fun x => u x - integralAverage B u) (ENNReal.ofReal t) μ < ⊤ at h'
        rw [hc, ENNReal.mul_top hfac] at h'
        exact lt_irrefl _ h'
      have hut : MemLp u (ENNReal.ofReal t) μ := by
        have h' := hosc.add (memLp_const (μ := μ) (p := ENNReal.ofReal t)
          (integralAverage B u))
        refine h'.ae_eq (Filter.Eventually.of_forall fun x => ?_)
        exact sub_add_cancel _ _
      refine hut.mono_exponent (ENNReal.ofReal_le_ofReal ?_)
      change s (n + 1) ≤ (d : ℝ) * r / ((d : ℝ) - r)
      have hdr : 0 < (d : ℝ) - r := by linarith
      rw [le_div_iff₀ hdr]
      by_cases hcase : s n ≤ (d : ℝ) - 1 / 2
      · have hr : r = s n := min_eq_left hcase
        have hnext : s (n + 1) ≤ s n * κ := by
          change min (2 * (d : ℝ)) (2 * κ ^ (n + 1)) ≤ min (2 * (d : ℝ)) (2 * κ ^ n) * κ
          rw [min_mul_of_nonneg _ _ (zero_le_one.trans hκ.le), pow_succ, ← mul_assoc]
          exact le_min ((min_le_left _ _).trans
            (le_mul_of_one_le_right (by positivity) hκ.le)) (min_le_right _ _)
        rw [hr] at hdr ⊢
        have h1 : s n * κ * ((d : ℝ) - s n) ≤ (d : ℝ) * s n := by
          have h2 : κ * ((d : ℝ) - s n) ≤ d := by
            change (d : ℝ) / ((d : ℝ) - 1) * ((d : ℝ) - s n) ≤ d
            rw [div_mul_eq_mul_div, div_le_iff₀ hd1]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
            linarith [hs2 n]
          rw [mul_assoc, mul_comm (d : ℝ)]
          exact mul_le_mul_of_nonneg_left h2 (by linarith [hs2 n])
        exact (mul_le_mul_of_nonneg_right hnext hdr.le).trans h1
      · have hr : r = (d : ℝ) - 1 / 2 := min_eq_right (le_of_lt (not_le.mp hcase))
        rw [hr]
        have hnext : s (n + 1) ≤ 2 * (d : ℝ) := min_le_left _ _
        rw [show (d : ℝ) - ((d : ℝ) - 1 / 2) = 1 / 2 by ring]
        have h1 : 2 * (d : ℝ) * (1 / 2) ≤ (d : ℝ) * ((d : ℝ) - 1 / 2) := by
          rw [show 2 * (d : ℝ) * (1 / 2) = (d : ℝ) * 1 by ring]
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
        exact (mul_le_mul_of_nonneg_right hnext (by norm_num)).trans h1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d : ℝ) hκ
  have hsn : s n = 2 * (d : ℝ) :=
    min_eq_left (mul_le_mul_of_nonneg_left hn.le zero_le_two)
  have h := hstep n
  rwa [hsn] at h

/-- `C^{1,1/2}` on the closed domain: for `f ∈ L^{2d}(B_R)` and `w ∈ H¹₀(B_R)` with
`-Δ w = f`, the gradient of `w` has a representative `V` with
`|V_i(x) - V_i(y)| ≤ C(d) ‖f‖_{2d} |x - y|^{1/2}` on the ball. -/
theorem exists_ball_dirichlet_global_gradient_holder (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal (2 * (d : ℝ))) (volumeOn (euclideanBall c R)) →
      ∀ w : H10Function (euclideanBall c R),
      IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
        w.toH1Function f 0 →
      ∃ V : Vec d → Vec d,
        w.toH1Function.grad =ᵐ[volumeOn (euclideanBall c R)] V ∧
        ∀ i, EuclideanHolderSeminormLE (euclideanBall c R) (fun x => V x i) (1 / 2)
          (C * (eLpNorm f (ENNReal.ofReal (2 * (d : ℝ)))
            (volumeOn (euclideanBall c R))).toReal) := by
  obtain ⟨CH, hCH, hH⟩ := exists_ball_dirichlet_global_secondDeriv_bound d hd
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d : (d : ℝ) < 2 * (d : ℝ) := by linarith
  obtain ⟨CM, hCM, hM⟩ := Scaling.exists_holder_on_ball_of_w1p (d := d) (by omega)
    (p := 2 * (d : ℝ)) h2d
  refine ⟨CM * (CH * (2 * (d : ℝ))), mul_nonneg hCM.le (mul_nonneg hCH (by positivity)),
    fun c {R} hR {f} hf w hw => ?_⟩
  obtain ⟨H, hHw, hHm, hHn⟩ := hH c hR (p := 2 * (d : ℝ)) (by linarith) hf w hw
  have hrow (i : Fin d) : ∃ v : Vec d → ℝ,
      v =ᵐ[volumeOn (euclideanBall c R)] (fun x => w.toH1Function.grad x i) ∧
      EuclideanHolderSeminormLE (euclideanBall c R) v (1 / 2)
        (CM * (CH * (2 * (d : ℝ))) * (eLpNorm f (ENNReal.ofReal (2 * (d : ℝ)))
          (volumeOn (euclideanBall c R))).toReal) := by
    have hmem := memLp_two_dim_of_gradient hd c hR (w.toH1Function.gradMemL2 i)
      (G := fun x => H x i) (fun j => hHm i j) (fun j => hHw i j)
    let u : W1pFunction (euclideanBall c R) (ENNReal.ofReal (2 * (d : ℝ))) :=
      { toFun := fun x => w.toH1Function.grad x i
        grad := fun x => H x i
        memLp := hmem
        gradMemLp := fun j => hHm i j
        hasWeakGradient := fun j => hHw i j }
    obtain ⟨v, hv, hhol⟩ := hM c R hR u
    refine ⟨v, hv, fun x hx y hy => (hhol x hx y hy).trans ?_⟩
    have hexp : 1 - (d : ℝ) / (2 * (d : ℝ)) = 1 / 2 := by
      have : (d : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hexp]
    refine mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) (hHn i)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hCH (by positivity))] at h
    exact (mul_le_mul_of_nonneg_left h hCM.le).trans_eq (by ring)
  choose v hv hhol using hrow
  refine ⟨fun x i => v i x, ?_, hhol⟩
  filter_upwards [ae_all_iff.mpr hv] with x hx
  exact funext fun i => (hx i).symm

end IsotropicDrift.Foundations.NewtonForms
