/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.MorreySobolev
public import IsotropicDrift.Foundations.Extension.CubeFiniteP
public import PDEFoundation.Measure.AxisBoxVolume

/-! # Morrey on the open cube

Even reflection supplies an extension to a cube large enough to apply the
interior ball theorem to every pair of points in the original cube. The
number of reflections depends only on dimension.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE MeasureTheory Set
open scoped ENNReal BigOperators

variable {n : ℕ}

local notation "D" => (n + 2 : ℕ)

private theorem centeredAxisCube_mono_radius (c : Vec D) {r s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) : centeredAxisCube c r ⊆ centeredAxisCube c s := by
  rw [centeredAxisCube_eq_metric_ball c hr,
    centeredAxisCube_eq_metric_ball c (hr.trans_le hrs)]
  exact Metric.ball_subset_ball hrs

private theorem eLpNorm_euclidean_le_coordinate_sum {U : Set (Vec D)} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (g : Vec D → Vec D) (hg : GradMemLpOn U p g) :
    eLpNorm (fun x => vecEuclideanNorm (g x)) p (volumeOn U) ≤
      ENNReal.ofReal (Real.sqrt D) *
        ∑ i : Fin D, eLpNorm (fun x => g x i) p (volumeOn U) := by
  let f : Fin D → Vec D → ℝ := fun i x => ‖g x i‖
  have hsum : ∀ x : Vec D, ‖g x‖ ≤ ∑ i, f i x := fun x => by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (g x i))]
    intro i
    exact Finset.single_le_sum (fun j _ => norm_nonneg (g x j)) (Finset.mem_univ i)
  have hpoint : ∀ x : Vec D, ‖vecEuclideanNorm (g x)‖ ≤
      ‖(Real.sqrt D • ∑ i, f i) x‖ := fun x => by
    simp only [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun i _ => norm_nonneg (g x i)))]
    exact (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
      (mul_le_mul_of_nonneg_left (hsum x) (Real.sqrt_nonneg _))
  have h := eLpNorm_mono (p := p) hg.memLp_vecEuclideanNorm.aestronglyMeasurable hpoint
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  refine h.trans ?_
  gcongr
  have hcoord (i : Fin D) :
      eLpNorm (f i) p (volumeOn U) = eLpNorm (fun x => g x i) p (volumeOn U) :=
    eLpNorm_norm _ (hg i).aestronglyMeasurable
  simpa only [hcoord] using
    (eLpNorm_sum_le (f := f) (s := Finset.univ) (μ := volumeOn U) hp)

private theorem exists_reflect_enlargedCube {p : ℝ} (hp : 1 ≤ p) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ∞ ∧ ∀ (c : Vec D) (k : ℕ) {r : ℝ}, 0 < r →
      ∀ u : W1pFunction (centeredAxisCube c r) (ENNReal.ofReal p),
        ∃ w : W1pFunction (centeredAxisCube c ((2 : ℝ) ^ k * r)) (ENNReal.ofReal p),
          EqOn w.toFun u.toFun (centeredAxisCube c r) ∧
          eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p)
            (volumeOn (centeredAxisCube c ((2 : ℝ) ^ k * r))) ≤
            A ^ k * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
              (volumeOn (centeredAxisCube c r)) := by
  let s := ENNReal.ofReal (Real.sqrt D)
  let m := ((3 : ℝ≥0∞) ^ D) ^ (1 / ENNReal.ofReal p).toReal
  let A := s * (D : ℝ≥0∞) * (s * m)
  have hs : 0 < s := ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hm_top : m ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (by finiteness)
  have hm_pos : 0 < m := ENNReal.rpow_pos (by positivity) (by finiteness)
  have hA_pos : 0 < A := by
    dsimp only [A]
    positivity
  have hA_top : A ≠ ∞ := by
    dsimp only [A, s]
    finiteness
  refine ⟨A, hA_pos, hA_top, ?_⟩
  intro c k
  induction k with
  | zero =>
    intro r hr u
    rw [pow_zero, one_mul, pow_zero, one_mul]
    exact ⟨u, fun _ _ => rfl, le_rfl⟩
  | succ k ih =>
    intro r hr u
    let b := (2 : ℝ) ^ k * r
    have hb : 0 < b := mul_pos (by positivity) hr
    obtain ⟨v, hv, hvGrad⟩ := ih hr u
    obtain ⟨w, -, hw, -, -, hGrad⟩ := Extension.exists_w1p_reflectCube c hb hp v
    have hsize : (2 : ℝ) ^ (k + 1) * r = 2 * b := by
      rw [pow_succ]
      dsimp only [b]
      ring
    rw [hsize]
    refine ⟨w, (hw.mono (centeredAxisCube_mono_radius c hr ?_)).trans hv, ?_⟩
    · exact le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
    · have hsum := eLpNorm_euclidean_le_coordinate_sum (ENNReal.one_le_ofReal.mpr hp) w.grad
        (U := centeredAxisCube c (2 * b)) w.gradMemLp
      refine hsum.trans ?_
      calc
        _ ≤ s * (∑ _i : Fin D, (s * m) *
            eLpNorm (fun x => vecEuclideanNorm (v.grad x)) (ENNReal.ofReal p)
              (volumeOn (centeredAxisCube c b))) := by
          apply mul_le_mul_right
          exact Finset.sum_le_sum fun i _ => hGrad i
        _ = A * eLpNorm (fun x => vecEuclideanNorm (v.grad x)) (ENNReal.ofReal p)
              (volumeOn (centeredAxisCube c b)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A]
          ac_rfl
        _ ≤ A ^ (k + 1) * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
              (volumeOn (centeredAxisCube c r)) := by
          rw [pow_succ', mul_assoc A (A ^ k)]
          exact mul_le_mul_right hvGrad A

/-- A W¹ᵖ function on an arbitrary open cube has a Euclidean Hölder
representative with the unnormalized gradient norm and exponent `1 - d / p`. -/
theorem exists_holder_on_cube_of_w1p {p : ℝ} (hp : (D : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec D) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (cube c R) (ENNReal.ofReal p),
        ∃ v : Vec D → ℝ, v =ᵐ[volumeOn (cube c R)] u.toFun ∧
          EuclideanHolderSeminormLE (cube c R) v (1 - D / p)
            (C * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
              (volumeOn (cube c R))).toReal) := by
  have hp₁ : 1 ≤ p := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast at hp
    linarith only [hp, hn]
  have hrange : (D : ℝ≥0∞) < ENNReal.ofReal p := by
    exact ENNReal.lt_ofReal_iff_toReal_lt (by finiteness) |>.mpr (by simpa only
      [ENNReal.toReal_natCast] using hp)
  obtain ⟨C, hC, hball⟩ := exists_holder_on_halfBall_of_w1p (d := D) (by omega) hrange
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * Real.sqrt D) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨A, hA, hAt, hreflect⟩ := exists_reflect_enlargedCube (n := n) hp₁
  refine ⟨C * (A ^ k).toReal, mul_pos hC (ENNReal.toReal_pos
    (pow_ne_zero _ hA.ne') (ENNReal.pow_ne_top hAt)), ?_⟩
  intro c R hR u
  let r := R / 2
  let L := 2 * Real.sqrt D * r
  have hr : 0 < r := half_pos hR
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨w, hw, hwGrad⟩ := hreflect c k hr u
  have hsub : euclideanBall c L ⊆ centeredAxisCube c ((2 : ℝ) ^ k * r) := by
    have hsize : L ≤ (2 : ℝ) ^ k * r :=
      mul_le_mul_of_nonneg_right hk.le hr.le
    rw [centeredAxisCube_eq_metric_ball c (hL.trans_le hsize)]
    exact (euclideanBall_subset_supBall hL).trans (Metric.ball_subset_ball hsize)
  have hsmall : cube c R ⊆ euclideanBall c (L / 2) := by
    have hL' : L / 2 = Real.sqrt D * (R / 2) := by dsimp [L, r]; ring
    rw [hL']
    exact cube_subset_euclideanBall (by omega) c hR
  let z := w.restrict (isOpen_euclideanBall c L) hsub
  obtain ⟨v, hv, hvH⟩ := hball c L hL z
  refine ⟨v, ?_, ?_⟩
  · have hae := ae_mono (Measure.restrict_mono hsmall le_rfl) hv
    filter_upwards [hae, ae_restrict_mem (isOpen_centeredAxisCube c r).measurableSet]
      with x hx hx'
    exact hx.trans (hw hx')
  · rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] at hvH
    refine (hvH.mono_set hsmall).mono_const ?_
    have hnorm := (eLpNorm_mono_measure
      (fun x => vecEuclideanNorm (w.grad x)) (p := ENNReal.ofReal p)
      (Measure.restrict_mono hsub le_rfl)).trans hwGrad
    have htop := u.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_ne_top
    have hcompare := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top hAt) htop) hnorm
    rw [ENNReal.toReal_mul] at hcompare
    calc
      _ ≤ C * ((A ^ k).toReal *
          (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
            (volumeOn (cube c R))).toReal) := mul_le_mul_of_nonneg_left hcompare hC.le
      _ = _ := by ring

/-- The manuscript's normalized cube estimate. The Hölder seminorm is
bounded by `R^(d/p)` times the normalized Euclidean gradient norm. -/
theorem exists_holder_on_cube_of_w1p_normalized {p : ℝ} (hp : (D : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec D) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (cube c R) (ENNReal.ofReal p),
        ∃ v : Vec D → ℝ, v =ᵐ[volumeOn (cube c R)] u.toFun ∧
          EuclideanHolderSeminormLE (cube c R) v (1 - D / p)
            (C * R ^ (D / p) * (eLpMeanNormOn (cube c R) (ENNReal.ofReal p)
              (fun x => vecEuclideanNorm (u.grad x))).toReal) := by
  obtain ⟨C, hC, h⟩ := exists_holder_on_cube_of_w1p hp
  refine ⟨C, hC, ?_⟩
  intro c R hR u
  obtain ⟨v, hvae, hv⟩ := h c R hR u
  refine ⟨v, hvae, hv.mono_const (le_of_eq ?_)⟩
  have hvol : volume (cube c R) = ENNReal.ofReal (R ^ D) := by
    rw [cube, volume_centeredAxisCube c (half_pos hR).le, mul_div_cancel₀ _ (by norm_num)]
  have hpos : 0 < volume (cube c R) := by rw [hvol]; positivity
  have htop : volume (cube c R) < ∞ := by rw [hvol]; exact ENNReal.ofReal_lt_top
  have hp' : 0 < p := (by positivity : 0 < (D : ℝ)).trans hp
  have hnorm := eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hpos htop
    (ENNReal.ofReal p) (fun x => vecEuclideanNorm (u.grad x))
  change eLpNorm _ _ _ = _ at hnorm
  rw [hnorm, ENNReal.toReal_mul, hvol, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _), one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp'.le, ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
    div_eq_mul_inv, mul_assoc]

end IsotropicDrift.Foundations.Scaling
