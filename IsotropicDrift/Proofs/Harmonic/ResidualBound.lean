/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Harmonic.ResidualIdentity
import IsotropicDrift.Proofs.Harmonic.Pairing
import IsotropicDrift.Proofs.Harmonic.LocalizedTests
import IsotropicDrift.Foundations.HarnackCore.BallTools
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-! # The bound for the harmonic projection residual -/

public section

open PDE Filter Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Flattening Foundations.NeumannForms Foundations.HarnackCore

variable {d : ℕ}

theorem vec_norm_two_sub_le {U : Set (Vec d)} {f g : Vec d → Vec d}
    (hf : GradMemL2On U f) (hg : GradMemL2On U g) :
    (vecLpNorm 2 U (fun y => f y - g y)).toReal ≤
      (vecLpNorm 2 U f).toReal + (vecLpNorm 2 U g).toReal := by
  let f' := fun y => vecEuclideanNorm (f y)
  let g' := fun y => vecEuclideanNorm (g y)
  have hfm : MemLp f' 2 (volumeOn U) := hf.memLp_vecEuclideanNorm
  have hgm : MemLp g' 2 (volumeOn U) := hg.memLp_vecEuclideanNorm
  have hm : GradMemL2On U (fun y => f y - g y) := fun i => (hf i).sub (hg i)
  have h : vecLpNorm 2 U (fun y => f y - g y) ≤ vecLpNorm 2 U f + vecLpNorm 2 U g := by
    refine (eLpNorm_mono_ae hm.memLp_vecEuclideanNorm.aestronglyMeasurable
      (g := fun y => f' y + g' y) (Eventually.of_forall fun y => ?_)).trans ?_
    · change ‖vecEuclideanNorm (f y - g y)‖ ≤ ‖f' y + g' y‖
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_of_nonneg
        (add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _)), sub_eq_add_neg]
      exact (vecEuclideanNorm_add_le _ _).trans_eq (by rw [vecEuclideanNorm_neg])
    · exact eLpNorm_add_le (by norm_num)
  have hb := ENNReal.add_ne_top.mpr ⟨hfm.eLpNorm_ne_top, hgm.eLpNorm_ne_top⟩
  exact (ENNReal.toReal_mono hb h).trans_eq
    (ENNReal.toReal_add hfm.eLpNorm_ne_top hgm.eLpNorm_ne_top)

theorem vec_norm_two_mono {U V : Set (Vec d)} {f : Vec d → Vec d}
    (hVU : V ⊆ U) (hf : GradMemL2On U f) :
    (vecLpNorm 2 V f).toReal ≤ (vecLpNorm 2 U f).toReal :=
  ENNReal.toReal_mono hf.memLp_vecEuclideanNorm.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hVU le_rfl))

/-- The Hölder estimate on sampling balls at Section 8. The flux and
exterior gradient are represented by zero on the obstacle. -/
theorem exists_harmonic_residual_bound (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) {s : ℝ}, 0 < s →
    ∀ {K : Set (Vec d)}, IsClosed K →
    IsOpen (eBall x (1.6 * s)) →
    ∀ (A : SamplingFamily d ι (eBall x (1.6 * s)) 4.5),
      K ∩ eBall x (1.58 * s) ⊆ A.coreUnion →
      (∀ i, A.radius i ≤ 0.0015 * s) →
      ∀ (H : H1Function (eBall x (1.6 * s))) (p J Jall : Vec d → Vec d),
        GradMemL2On (eBall x (1.6 * s)) p → GradMemL2On (eBall x (1.6 * s)) J →
        H.grad =ᵐ[volumeOn (eBall x (1.6 * s) \ K)] p →
        EqOn J Jall Kᶜ →
        (∀ ψ : H10Function (eBall x (1.6 * s)),
          ∫ y in eBall x (1.6 * s), vecDot (Jall y) (ψ.grad y) = 0) →
        ∀ φ : testSpace x (155 / 100 * s), ‖lapLp x (155 / 100 * s) φ‖ ≤ 1 →
        let Ω := eBall x (1.6 * s)
        let V := ⋃ i, A.ball i
        |∫ y in euclideanBall x (155 / 100 * s), H y * lap φ.1 y| ≤
          C * ((vecLpNorm 2 Ω (fun y => p y - J y)).toReal *
            (volume Ω).toReal ^ (1 / (d : ℝ)) +
            (2 * (vecLpNorm 2 Ω J).toReal + (vecLpNorm 2 Ω H.grad).toReal +
              (vecLpNorm 2 Ω p).toReal) * (volume V).toReal ^ (1 / (d : ℝ))) := by
  obtain ⟨C, hC, hbounds⟩ := exists_localized_laplacian_test_bounds hd
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro ι _ x s hs K hK hΩ A hcore hdiam H p J Jall hp hJ hpH hJe hweak φ hφ
  let Ω := eBall x (1.6 * s)
  let V := ⋃ i, A.ball i
  have hsub : euclideanBall x (155 / 100 * s) ⊆ Ω := by
    rw [← eBall_eq_euclideanBall x (by positivity)]
    exact eBall_mono_radius x (by linarith only [hs])
  let v := (H10Function.ofContDiff hΩ φ.2.1.smooth φ.2.1.compact (φ.2.2.trans hsub)).toH1Function
  let D := classicalGradient φ.1
  let F := (A.flatH1 hΩ v).grad
  have hD : GradMemL2On Ω D := v.gradMemL2
  have hF : GradMemL2On Ω F := (A.flatH1 hΩ v).gradMemL2
  have hV : MeasurableSet V := MeasurableSet.iUnion fun _ => measurableSet_euclideanBall _ _
  have hVΩ : V ⊆ Ω := iUnion_subset fun i => A.ball_subset i
  have hΩfin : volume Ω ≠ ∞ := volume_eBall_ne_top x (by positivity)
  have hD' : GradMemL2On V D := fun i => (hD i).mono_measure (Measure.restrict_mono hVΩ le_rfl)
  have hF' : GradMemL2On V F := fun i => (hF i).mono_measure (Measure.restrict_mono hVΩ le_rfl)
  have hJ' : GradMemL2On V J := fun i => (hJ i).mono_measure (Measure.restrict_mono hVΩ le_rfl)
  have hH' : GradMemL2On V H.grad :=
    fun i => (H.gradMemL2 i).mono_measure (Measure.restrict_mono hVΩ le_rfl)
  have hp' : GradMemL2On V p := fun i => (hp i).mono_measure (Measure.restrict_mono hVΩ le_rfl)
  have hnorm (S : Set (Vec d)) (hS : MeasurableSet S) (hSΩ : S ⊆ Ω) :
      (vecLpNorm 2 S D).toReal ≤ C.toReal * (volume S).toReal ^ (1 / (d : ℝ)) ∧
      (vecLpNorm 2 S F).toReal ≤ C.toReal * (volume S).toReal ^ (1 / (d : ℝ)) := by
    have h := hbounds hΩ A x (155 / 100 * s) φ hsub S hS hSΩ
    have ht : (volume S) ^ (1 / (d : ℝ)) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_top_of_le_ne_top hΩfin (measure_mono hSΩ))).ne
    have hb : C * ENNReal.ofReal ‖lapLp x (155 / 100 * s) φ‖ * (volume S) ^ (1 / (d : ℝ)) ≤
        C * (volume S) ^ (1 / (d : ℝ)) := by
      have hh := ENNReal.ofReal_le_ofReal hφ
      rw [ENNReal.ofReal_one] at hh
      simpa only [mul_one] using mul_le_mul' (mul_le_mul' (le_refl C) hh)
        (le_refl ((volume S) ^ (1 / (d : ℝ))))
    have convert_bound {a : ℝ≥0∞}
        (ha : a ≤ C * ENNReal.ofReal ‖lapLp x (155 / 100 * s) φ‖ * (volume S) ^ (1 / (d : ℝ))) :
        a.toReal ≤ C.toReal * (volume S).toReal ^ (1 / (d : ℝ)) := by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top hC ht) (ha.trans hb)
    exact ⟨convert_bound h.1, convert_bound h.2⟩
  have h1 := abs_integral_dot_le_norms (fun i => (hp i).sub (hJ i)) hD
  have h2 := abs_integral_dot_le_norms hJ' (fun i => (hD' i).sub (hF' i))
  have h3 := abs_integral_dot_le_norms (fun i => (hH' i).sub (hp' i)) hD'
  have e1 := (hnorm Ω hΩ.measurableSet Subset.rfl).1
  have ⟨e2, e3⟩ := hnorm V hV hVΩ
  have hx1 := h1.trans (mul_le_mul_of_nonneg_left e1 ENNReal.toReal_nonneg)
  have hx2 := h2.trans (mul_le_mul (vec_norm_two_mono hVΩ hJ)
    ((vec_norm_two_sub_le hD' hF').trans (add_le_add e2 e3))
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hx3 := h3.trans (mul_le_mul ((vec_norm_two_sub_le hH' hp').trans
    (add_le_add (vec_norm_two_mono hVΩ H.gradMemL2) (vec_norm_two_mono hVΩ hp)))
    e2 ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  dsimp only
  rw [harmonic_laplacian_residual_identity (by omega) x hs hK hΩ A hcore hdiam φ hsub
    H p J Jall hp hJ hpH hJe hweak]
  have hx1' : |-(∫ y in Ω, vecDot (p y - J y) (D y))| ≤
      (vecLpNorm 2 Ω (fun y => p y - J y)).toReal *
        (C.toReal * (volume Ω).toReal ^ (1 / (d : ℝ))) := by
    rw [abs_neg]
    exact hx1
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add hx1' hx2)) hx3).trans_eq ?_)
  change (vecLpNorm 2 Ω (fun y => p y - J y)).toReal *
      (C.toReal * (volume Ω).toReal ^ (1 / (d : ℝ))) + _ + _ =
    C.toReal * (_ + _)
  generalize (volume Ω).toReal ^ (1 / (d : ℝ)) = a
  generalize (volume V).toReal ^ (1 / (d : ℝ)) = b
  ring

end IsotropicDrift.Construction

end
