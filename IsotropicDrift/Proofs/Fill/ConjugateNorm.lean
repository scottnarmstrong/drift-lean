/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
import PDEFoundation.Analysis.HilbertLpDualPower
import PDEFoundation.Sobolev.H1.GraphPairing
import PDEFoundation.Measure.LpPower

/-!
# Conjugate bounds for the field fills

A square-integrable transpose pairing and a high-exponent bound
give the conjugate bound on the same representatives. The explicit
Hilbert-valued dual-power test gives the Euclidean vector norm.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)}

private theorem fill_aestronglyMeasurable {q : ℝ≥0∞} {F : Vec d → Vec d}
    (hF : VecMemLp q U F) : AEStronglyMeasurable F (volumeOn U) :=
  (AEMeasurable.of_eval fun i => (hF i).aemeasurable).aestronglyMeasurable

private theorem toReal_eLpNorm_mul_eq {q : ℝ} (hq : 0 < q)
    {f : Vec d → ℝ} (hf : MemLp f (ENNReal.ofReal q) (volumeOn U)) :
    (∫ x in U, ‖f x‖ ^ q) ^ (1 / q) = (eLpNorm f (ENNReal.ofReal q) (volumeOn U)).toReal := by
  rw [← toReal_eLpNorm_ofReal_rpow_eq_integral_rpow_norm hq hf, one_div,
    Real.rpow_rpow_inv ENNReal.toReal_nonneg hq.ne']

/-- The Hölder estimate for a native-vector pairing on a restricted
domain, with the exact Euclidean norms. -/
theorem fill_vecDot_holder {p q : ℝ} (hpq : p.HolderConjugate q)
    {Y Z : Vec d → Vec d} (hY : VecMemLp (ENNReal.ofReal p) U Y)
    (hZ : VecMemLp (ENNReal.ofReal q) U Z) :
    IntegrableOn (fun x => vecDot (Y x) (Z x)) U ∧
      |∫ x in U, vecDot (Y x) (Z x)| ≤
        (vecLpNorm (ENNReal.ofReal p) U Y).toReal * (vecLpNorm (ENNReal.ofReal q) U Z).toReal := by
  let f := fun x => vecEuclideanNorm (Y x)
  let g := fun x => vecEuclideanNorm (Z x)
  have hf : MemLp f (ENNReal.ofReal p) (volumeOn U) := GradMemLpOn.memLp_vecEuclideanNorm hY
  have hg : MemLp g (ENNReal.ofReal q) (volumeOn U) := GradMemLpOn.memLp_vecEuclideanNorm hZ
  let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  have hm : IntegrableOn (f * g) U := hf.integrable_mul hg
  have hpt (x : Vec d) : ‖vecDot (Y x) (Z x)‖ ≤ (f * g) x := by
    rw [Real.norm_eq_abs]
    exact abs_vecDot_le_vecEuclideanNorm_mul _ _
  have hM : AEMeasurable (fun x => vecDot (Y x) (Z x)) (volumeOn U) := by
    have hh := Finset.aemeasurable_sum Finset.univ fun (i : Fin d) _ =>
      (hY i).aemeasurable.mul (hZ i).aemeasurable
    convert hh using 1
    funext x
    simp only [Finset.sum_apply, Pi.mul_apply, vecDot]
  refine ⟨hm.mono' hM.aestronglyMeasurable (Eventually.of_forall hpt), ?_⟩
  have h := integral_mul_norm_le_Lp_mul_Lq hpq hf hg
  simp only [toReal_eLpNorm_mul_eq hpq.pos hf, toReal_eLpNorm_mul_eq hpq.symm.pos hg] at h
  have he : (fun x => ‖f x‖ * ‖g x‖) = f * g := by
    funext x
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    rfl
  rw [he] at h
  have hi := (hm.mono' hM.aestronglyMeasurable (Eventually.of_forall hpt)).norm
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi hm (Eventually.of_forall hpt)).trans h)

private theorem fill_hilbert_norm {q : ℝ≥0∞} {Y : Vec d → Vec d}
    (hY : VecMemLp q U Y) :
    eLpNorm (toHilbertVecField Y) q (volumeOn U) = vecLpNorm q U Y :=
  eLpNorm_toHilbertVecField_eq _ q _ (fill_aestronglyMeasurable hY)

/-- On a finite-volume set, an upper bound on the high-exponent
transpose acting on square-integrable fields implies the conjugate
estimate on the square-integrable domain of the original map. -/
theorem fill_vecLpNorm_conjugate_on_l2 (hfin : volume U ≠ ⊤)
    {p q : ℝ} (hpq : q.HolderConjugate p) (hq2 : q ≤ 2) (hp2 : 2 ≤ p)
    {L R : (Vec d → Vec d) → Vec d → Vec d}
    (hPair : ∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z →
      (∫ x in U, vecDot (L Y x) (Z x)) = ∫ x in U, vecDot (Y x) (R Z x))
    (hL : ∀ Y, VecMemLp 2 U Y → VecMemLp 2 U (L Y))
    {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ Z, VecMemLp (ENNReal.ofReal p) U Z →
      VecMemLp (ENNReal.ofReal p) U (R Z) ∧
        vecLpNorm (ENNReal.ofReal p) U (R Z) ≤ ENNReal.ofReal C * vecLpNorm (ENNReal.ofReal p) U Z)
    {Y : Vec d → Vec d} (hY : VecMemLp 2 U Y) :
    vecLpNorm (ENNReal.ofReal q) U (L Y) ≤ ENNReal.ofReal C * vecLpNorm (ENNReal.ofReal q) U Y := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  have hq : 1 < q := hpq.lt
  have hq2' : ENNReal.ofReal q ≤ 2 := by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq2
  have hp2' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2
  have hYq : VecMemLp (ENNReal.ofReal q) U Y := fun i => (hY i).mono_exponent hq2'
  have hLq : VecMemLp (ENNReal.ofReal q) U (L Y) := fun i => (hL Y hY i).mono_exponent hq2'
  let H := toHilbertVecField (L Y)
  let P := fun x => hilbertDualPower q (H x)
  let Z := fun x => (P x).toVec
  have hH : MemLp H (ENNReal.ofReal q) (volumeOn U) :=
    gradMemLpOn_iff_memLp_toHilbertVecField.mp hLq
  have hZident : toHilbertVecField Z = P := funext fun _ => Vec.toHilbertVec_toVec _
  obtain ⟨hPm, hPn⟩ := memLp_hilbertDualPower hq hH
  change MemLp P (ENNReal.ofReal (Real.conjExponent q)) (volumeOn U) at hPm
  change eLpNorm P (ENNReal.ofReal (Real.conjExponent q)) (volumeOn U) = _ at hPn
  rw [hpq.conjExponent_eq] at hPm hPn
  have hZp : VecMemLp (ENNReal.ofReal p) U Z := by
    apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
    rwa [hZident]
  have hZ2 : VecMemLp 2 U Z := fun i => (hZp i).mono_exponent hp2'
  have hZn := (fill_hilbert_norm hZp).symm.trans ((congrArg (fun F => eLpNorm F (ENNReal.ofReal p) (volumeOn U))
    hZident).trans (hPn.trans (congrArg (fun v : ℝ≥0∞ => v ^ (q - 1)) (fill_hilbert_norm hLq))))
  let N := (vecLpNorm (ENNReal.ofReal q) U (L Y)).toReal
  have hP : (∫ x in U, vecDot (L Y x) (Z x)) = N ^ q := by
    have h := integral_real_inner_hilbertDualPower hq hH
    rw [fill_hilbert_norm hLq] at h
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans h
    rw [← inner_toHilbertVec_eq_vecDot]
    exact congrArg (inner ℝ (H x)) (congrFun hZident x)
  obtain ⟨hRZ, hRZn⟩ := hR Z hZp
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (GradMemLpOn.memLp_vecEuclideanNorm hZp).ne) hRZn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hr
  change (vecLpNorm (ENNReal.ofReal p) U (R Z)).toReal ≤
    C * (vecLpNorm (ENNReal.ofReal p) U Z).toReal at hr
  rw [hZn, ← ENNReal.toReal_rpow] at hr
  have hKey := (fill_vecDot_holder hpq hYq hRZ).2
  rw [← hPair Y Z hY hZ2, hP, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at hKey
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hYnorm : vecLpNorm (ENNReal.ofReal q) U Y ≠ ⊤ := (GradMemLpOn.memLp_vecEuclideanNorm hYq).ne
  apply (ENNReal.toReal_le_toReal (GradMemLpOn.memLp_vecEuclideanNorm hLq).ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYnorm)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  change N ≤ C * (vecLpNorm (ENNReal.ofReal q) U Y).toReal
  by_cases hn : N = 0
  · rw [hn]
    positivity
  have hn' : 0 < N := lt_of_le_of_ne hN (Ne.symm hn)
  have hc : N ^ q ≤ C * (vecLpNorm (ENNReal.ofReal q) U Y).toReal * N ^ (q - 1) := by
    refine (hKey.trans (mul_le_mul_of_nonneg_left hr ENNReal.toReal_nonneg)).trans_eq ?_
    ring
  have hp : N ^ q = N * N ^ (q - 1) := calc
    _ = N ^ (1 + (q - 1)) := congrArg (fun t : ℝ => N ^ t) (by ring)
    _ = _ := by rw [Real.rpow_add hn', Real.rpow_one]
  rw [hp] at hc
  exact le_of_mul_le_mul_right hc (Real.rpow_pos_of_pos hn' _)

end IsotropicDrift.Construction

end
