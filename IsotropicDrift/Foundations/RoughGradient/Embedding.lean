/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Sobolev.W1p.Basic
public import PDEFoundation.Ambient.EuclideanNorm
import PDEFoundation.Geometry.ConvexDomain
import PDEFoundation.Measure.BallVolume
import SobolevStatements.ConvexSobolevPoincare

/-! # Two integrability facts on Euclidean balls

The Euclidean norm of an `L^p` vector field is in `L^p`, and the Sobolev--Poincaré
embedding `W^{1,q}(B_s) ⊆ L^{q*}(B_s)`, used in the "Bootstrap" step of the proof of
Lemma `l.rough`(ii) (Section 6).
-/

public section

namespace IsotropicDrift.Foundations.RoughGradient

open MeasureTheory PDE
open scoped ENNReal

variable {d : ℕ}

/-- A native vector field with `L^p` components has `L^p` Euclidean norm. -/
theorem memLp_vecEuclideanNorm {μ : Measure (Vec d)} {p : ℝ≥0∞} {G : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) p μ) :
    MemLp (fun x => vecEuclideanNorm (G x)) p μ := by
  have hsum : MemLp (fun x => ∑ i, ‖G x i‖) p μ :=
    memLp_finsetSum Finset.univ fun i _ => (hG i).norm
  refine hsum.mono ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (measurable_vecEuclideanNorm.comp_aemeasurable (aemeasurable_pi_iff.2 fun i =>
      (hG i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _), vecEuclideanNorm,
      Real.sqrt_le_left (Finset.sum_nonneg fun i _ => norm_nonneg _), vecNormSq_eq_sum_sq]
    calc ∑ i, G x i ^ 2 = ∑ i, ‖G x i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ (∑ i, ‖G x i‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

/-- The Sobolev--Poincaré embedding on a ball, qualitatively. -/
theorem memLp_of_memLp_grad_ball (hd : 3 ≤ d) {s q P : ℝ} (hs : 0 < s) (hq : 1 ≤ q)
    (hqd : q < d) (hP : q⁻¹ = P⁻¹ + (d : ℝ)⁻¹)
    (u : W1pFunction (euclideanBall (0 : Vec d) s) (ENNReal.ofReal q)) :
    MemLp u.toFun (ENNReal.ofReal P) (volumeOn (euclideanBall (0 : Vec d) s)) := by
  revert u
  set V := euclideanBall (0 : Vec d) s with hV
  intro u
  have : IsFiniteMeasure (volumeOn V) := isFiniteMeasure_volumeOn_euclideanBall _ hs.le
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hconj : sobolevConjugate d q = P := by
    apply inv_injective
    have hne : (d : ℝ) - q ≠ 0 := (sub_pos.mpr hqd).ne'
    have : (sobolevConjugate d q)⁻¹ = q⁻¹ - (d : ℝ)⁻¹ := by
      rw [sobolevConjugate, inv_div]
      field_simp
    rw [this, hP, add_sub_cancel_right]
  obtain ⟨C, -, hS⟩ := exists_convexSobolevPoincare_constant d (by omega)
  have h0V : V.Nonempty := ⟨0, by
    change euclideanSqDist (0 : Vec d) 0 < s ^ 2
    rw [euclideanSqDist_self]
    positivity⟩
  have h := hS q hq hqd V (2 * s) (isOpenBoundedConvexDomain_euclideanBall _ hs) h0V
    (hasEuclideanDiameterLE_euclideanBall _ hs) u
  rw [hconj] at h
  have hvol0 : volume V ≠ 0 := (volume_euclideanBall_pos (0 : Vec d) hs).ne'
  have hvoltop : volume V ≠ ∞ := volume_euclideanBall_ne_top (0 : Vec d) hs.le
  have hgrad : MemLp (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal q)
      (normalizedVolumeOn V) :=
    memLp_normalizedVolumeOn_of_memLpOn (memLp_vecEuclideanNorm u.gradMemLp)
      (volume_euclideanBall_pos (0 : Vec d) hs)
  have hmeas : AEStronglyMeasurable (fun x => u.toFun x - integralAverage V u.toFun)
      (normalizedVolumeOn V) := by
    rw [normalizedVolumeOn]
    exact (u.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const).smul_measure _
  have hsub : MemLp (fun x => u.toFun x - integralAverage V u.toFun) (ENNReal.ofReal P)
      (normalizedVolumeOn V) := by
    rw [memLp_iff]
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgrad.eLpNorm_lt_top)
  have hback : MemLp (fun x => u.toFun x - integralAverage V u.toFun) (ENNReal.ofReal P)
      (volumeOn V) := by
    have hid : volumeOn V = volume V • normalizedVolumeOn V := by
      rw [normalizedVolumeOn, smul_smul, ENNReal.mul_inv_cancel hvol0 hvoltop, one_smul]
    rw [hid]
    exact hsub.smul_measure hvoltop
  refine (hback.add (memLp_const (integralAverage V u.toFun))).ae_eq
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, sub_add_cancel]

end IsotropicDrift.Foundations.RoughGradient
