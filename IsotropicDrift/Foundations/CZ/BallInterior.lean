/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import EllipticRegularity.CalderonZygmund.IdentityBall
public import PDEFoundation.PDE.PerturbativeDirichletEnergy

/-! # Calderón–Zygmund bounds on round balls

Section 5 of an earlier version uses full-ball normalization in the local
gradient bounds underlying (4.8). Here the coefficients may be
nonsymmetric, and the estimates are uniform in the center and radius.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.CZ

open PDE

/-- The Euclidean vector-field norm with the domain volume normalized to one. -/
@[expose] noncomputable def fieldMeanNorm {d : ℕ} (U : Set (Vec d)) (p : ℝ)
    (F : Vec d → Vec d) : ℝ :=
  (eLpNorm (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p) (normalizedVolumeOn U)).toReal

/-- Evaluate the normalized Euclidean norm using EllipticRegularityLean's finite-norm interface. -/
theorem fieldMeanNorm_eq {d : ℕ} {U : Set (Vec d)} {p : ℝ} {F : Vec d → Vec d}
    (hF : MemLp (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p) (normalizedVolumeOn U)) :
    fieldMeanNorm U p F = euclideanFieldLpMeanNormOn U (ENNReal.ofReal p) F hF := rfl

/-- Arbitrary-ball perturbative interior bound for every finite (p\ge2).
The coefficient distance is measured in Euclidean operator norm. -/
theorem exists_ball_interior_gradient_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {p R : ℝ}, 2 ≤ p → 0 < R → ∀ (z : Vec d) (a : CoeffField d),
      (∀ i j : Fin d, AEMeasurable (fun x => a x i j) (volumeOn (euclideanBall z R))) →
      (∀ᵐ x ∂volumeOn (euclideanBall z R),
        IsMatrixPerturbationLE (1 / (C * p)) (a x) (1 : Mat d)) →
      ∀ (u : H1Function (euclideanBall z R)) (F : Vec d → Vec d),
      (∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) (volumeOn (euclideanBall z R))) →
      MemLp (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p)
        (volumeOn (euclideanBall z R)) →
      IsWeakDivergenceFormSolutionOn a (euclideanBall z R) u 0 F →
      MemW1p (euclideanBall z (R / 2)) (ENNReal.ofReal p) u.toFun ∧
      MemLp (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
        (volumeOn (euclideanBall z (R / 2))) ∧
      fieldMeanNorm (euclideanBall z (R / 2)) p u.grad ≤
        C * (Real.sqrt (integralAverage (euclideanBall z R) (fun x => vecNormSq (u.grad x))) +
          p * fieldMeanNorm (euclideanBall z R) p F) := by
  obtain ⟨C, hC, hbound⟩ := exists_calderonZygmund_identity_ball_constants d hd
  refine ⟨C, hC, fun {p R} hp hR z a ha hc u F hFm hF hu => ?_⟩
  obtain ⟨hw, hg, hb⟩ := hbound p hp R hR z a ha hc u F hFm hF hu
  exact ⟨hw, hg, by
    rw [fieldMeanNorm_eq (memLp_normalizedVolumeOn_of_memLpOn hg
      (volume_euclideanBall_pos z (by positivity))),
      fieldMeanNorm_eq (memLp_normalizedVolumeOn_of_memLpOn hF (volume_euclideanBall_pos z hR))]
    exact hb⟩

private theorem sqrt_integralAverage_grad_le {d : ℕ} {p R δ : ℝ}
    (hp : 2 ≤ p) {z : Vec d} (hR : 0 < R) (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    {a : CoeffField d}
    (ha : ∀ i j : Fin d, AEMeasurable (fun x => a x i j) (volumeOn (euclideanBall z R)))
    (hc : ∀ᵐ x ∂volumeOn (euclideanBall z R), IsMatrixPerturbationLE δ (a x) (1 : Mat d))
    (w : H10Function (euclideanBall z R)) (F : Vec d → Vec d)
    (hFm : ∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) (volumeOn (euclideanBall z R)))
    (hFp : MemLp (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p)
      (volumeOn (euclideanBall z R)))
    (hw : IsWeakDivergenceFormSolutionOn a (euclideanBall z R) w.toH1Function 0 F) :
    Real.sqrt (integralAverage (euclideanBall z R) (fun x => vecNormSq (w.toH1Function.grad x))) ≤
      2 * fieldMeanNorm (euclideanBall z R) p F := by
  let U := euclideanBall z R
  have hF : MemVectorL2On U F :=
    memVectorL2On_euclideanBall_of_memLp_vecEuclideanNorm hp z hR
      (V := U) Set.Subset.rfl hFp hFm
  have henergy := norm_gradient_h10_le_inv_one_sub_mul_forcing hδ (by linarith)
    a ha hc F hF w hw
  have hinv : (1 - δ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - δ) (by norm_num : 0 < (2 : ℝ))]
    norm_num
    linarith
  have hraw : ‖w.toH1Function.gradMemL2.toHilbertVectorLp‖ ≤
      2 * ‖hF.toHilbertVectorLp‖ :=
    henergy.trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
  have hUpos : 0 < volume U := volume_euclideanBall_pos z hR
  have hUtop : volume U < ⊤ := lt_top_iff_ne_top.mpr (volume_euclideanBall_ne_top z hR.le)
  have hgrad := w.toH1Function.gradMemL2.memLp_vecEuclideanNorm
  have hFTwo := hF.memLp_vecEuclideanNorm
  have hgmean := memLp_normalizedVolumeOn_of_memLpOn hgrad hUpos
  have hfmean := memLp_normalizedVolumeOn_of_memLpOn hFTwo hUpos
  have hfmeanP := memLp_normalizedVolumeOn_of_memLpOn hFp hUpos
  have hmean : euclideanFieldLpMeanNormOn U 2 w.toH1Function.grad hgmean ≤
      2 * euclideanFieldLpMeanNormOn U 2 F hfmean := by
    change lpMeanNormOn U 2 _ hgmean ≤ 2 * lpMeanNormOn U 2 _ hfmean
    rw [lpMeanNormOn_eq_volume_toReal_neg_rpow_mul_eLpNorm hUpos hUtop _ _ hgrad,
      lpMeanNormOn_eq_volume_toReal_neg_rpow_mul_eLpNorm hUpos hUtop _ _ hFTwo]
    rw [mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    simpa only [GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm] using hraw
  let : IsProbabilityMeasure (normalizedVolumeOn U) :=
    isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hUpos hUtop
  have hExp : (2 : ENNReal) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp
  have hmono : euclideanFieldLpMeanNormOn U 2 F hfmean ≤ fieldMeanNorm U p F := by
    change (eLpNorm (fun x => vecEuclideanNorm (F x)) 2 (normalizedVolumeOn U)).toReal ≤
      (eLpNorm (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p) (normalizedVolumeOn U)).toReal
    exact ENNReal.toReal_mono hfmeanP.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hExp)
  rw [sqrt_integralAverage_vecNormSq_eq_euclideanFieldLpMeanNormOn_two hgmean]
  exact hmean.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))

/-- For a zero-trace solution on the full ball, energy bounds the quadratic
term in the interior estimate by the (L^p) forcing norm. -/
theorem exists_ball_dirichlet_interior_gradient_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {p R : ℝ}, 2 ≤ p → 0 < R → ∀ (z : Vec d) (a : CoeffField d),
      (∀ i j : Fin d, AEMeasurable (fun x => a x i j) (volumeOn (euclideanBall z R))) →
      (∀ᵐ x ∂volumeOn (euclideanBall z R),
        IsMatrixPerturbationLE (1 / (C * p)) (a x) (1 : Mat d)) →
      ∀ (w : H10Function (euclideanBall z R)) (F : Vec d → Vec d),
      (∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) (volumeOn (euclideanBall z R))) →
      MemLp (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p)
        (volumeOn (euclideanBall z R)) →
      IsWeakDivergenceFormSolutionOn a (euclideanBall z R) w.toH1Function 0 F →
      MemW1p (euclideanBall z (R / 2)) (ENNReal.ofReal p) w.toH1Function.toFun ∧
      MemLp (fun x => vecEuclideanNorm (w.toH1Function.grad x)) (ENNReal.ofReal p)
        (volumeOn (euclideanBall z (R / 2))) ∧
      fieldMeanNorm (euclideanBall z (R / 2)) p w.toH1Function.grad ≤
        C * (p + 2) * fieldMeanNorm (euclideanBall z R) p F := by
  obtain ⟨C, hC, hb⟩ := exists_ball_interior_gradient_bound d hd
  refine ⟨C, hC, fun {p R} hp hR z a ha hc w F hFm hF hw => ?_⟩
  obtain ⟨hW, hg, hest⟩ := hb hp hR z a ha hc w.toH1Function F hFm hF hw
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hCp : 2 ≤ C * p := by
    calc
      2 ≤ p := hp
      _ = 1 * p := (one_mul p).symm
      _ ≤ C * p := mul_le_mul_of_nonneg_right hC (zero_le_two.trans hp)
  have hδ : 1 / (C * p) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hCp
  have he := sqrt_integralAverage_grad_le hp hR (by positivity : 0 ≤ 1 / (C * p))
    hδ ha hc w F hFm hF hw
  refine ⟨hW, hg, hest.trans ?_⟩
  calc
    _ ≤ C * (2 * fieldMeanNorm (euclideanBall z R) p F +
        p * fieldMeanNorm (euclideanBall z R) p F) :=
      mul_le_mul_of_nonneg_left (add_le_add_left he _) hCpos.le
    _ = _ := by ring

end IsotropicDrift.Foundations.CZ
