/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Foundations.Clearing.CrescentEuclideanBounds

public import IsotropicDrift.Foundations.Clearing.CrescentFieldNorm
public import IsotropicDrift.Foundations.Clearing.OrthantPerturbation
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Uniform gradient projection on the physical crescent

Section 4 of an earlier version, proof step `e.annular.8`. Straightening,
reflection, contraction in the higher Lebesgue space, and transport
back to the actual clipped domain give a dimension- and
exponent-dependent gradient estimate.
-/

public section

open Set MeasureTheory PDE Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann

variable {d : ℕ}

private theorem exists_derivative_neighborhood :
    ∃ ε > 0, ∀ L : Vec d →L[ℝ] Vec d,
      ‖L - ContinuousLinearMap.id ℝ (Vec d)‖ < ε → ‖L‖ ≤ 2 ∧ 1 / 2 ≤ |L.det| := by
  let M := ContinuousLinearMap.id ℝ (Vec d)
  have h : Continuous (fun L : Vec d →L[ℝ] Vec d => |L.det|) := ContinuousLinearMap.continuous_det.abs
  have hM : |M.det| = 1 := by
    change |LinearMap.det (LinearMap.id : Vec d →ₗ[ℝ] Vec d)| = _
    rw [LinearMap.det_id, abs_one]
  have hpos : |M.det| ∈ Ioi (1 / 2 : ℝ) := by rw [hM]; norm_num
  obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp
    (h.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos))
  refine ⟨min 1 a, lt_min zero_lt_one ha, fun L hL => ⟨?_, ?_⟩⟩
  · calc
      ‖L‖ = ‖(L - M) + M‖ := by rw [sub_add_cancel]
      _ ≤ ‖L - M‖ + ‖M‖ := norm_add_le _ _
      _ ≤ (1 : ℝ) + 1 := add_le_add ((hL.trans_le (min_le_left _ _)).le) ContinuousLinearMap.norm_id_le
      _ = _ := by norm_num
  · have hi : L ∈ Metric.ball M a := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hL.trans_le (min_le_right _ _)
    exact le_of_lt (show 1 / 2 < |L.det| from hsub hi)

private theorem vecDot_add_left (F G W : Vec d) : vecDot (F + G) W = vecDot F W + vecDot G W := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem perturbative_pairing {U : Set (Vec d)} (u : H1Function U) {F : Vec d → Vec d}
    (hF : GradMemLpOn U 2 F) (A : Vec d → Vec d →L[ℝ] Vec d)
    (hA : GradMemLpOn U 2 (fun x => A x (u.grad x)))
    (C : Vec d → Vec d →L[ℝ] Vec d)
    (hAC : ∀ x, A x = ContinuousLinearMap.id ℝ (Vec d) - C x)
    (h : ∀ w : H1Function U, (∫ x in U, vecDot (C x (u.grad x)) (w.grad x)) =
      ∫ x in U, vecDot (F x) (w.grad x)) :
    ∀ w : H1Function U, (∫ x in U, vecDot (u.grad x) (w.grad x)) =
      ∫ x in U, vecDot (F x + A x (u.grad x)) (w.grad x) := by
  intro w
  have he (x : Vec d) : C x (u.grad x) = u.grad x - A x (u.grad x) := by
    rw [hAC, sub_apply, ContinuousLinearMap.id_apply, sub_sub_cancel]
  have hC : GradMemLpOn U 2 (fun x => C x (u.grad x)) := by
    simp only [he]
    exact fun i => (u.gradMemL2 i).sub (hA i)
  have hI (G : Vec d → Vec d) (hG : GradMemLpOn U 2 G) :
      IntegrableOn (fun x => vecDot (G x) (w.grad x)) U volume :=
    integrableOn_vecDot_of_memVectorL2On hG w.gradMemL2
  rw [show (fun x => vecDot (u.grad x) (w.grad x)) =
      (fun x => vecDot (C x (u.grad x)) (w.grad x) + vecDot (A x (u.grad x)) (w.grad x)) from by
        funext x
        rw [← vecDot_add_left, he x, sub_add_cancel],
    show (fun x => vecDot (F x + A x (u.grad x)) (w.grad x)) =
      (fun x => vecDot (F x) (w.grad x) + vecDot (A x (u.grad x)) (w.grad x)) from
        funext fun x => vecDot_add_left _ _ _,
    integral_add (hI _ hC) (hI _ hA), integral_add (hI _ hF) (hI _ hA), h w]

/-- For every finite exponent at least two the all-test Neumann gradient
projection is uniformly bounded on the actual normalized physical
crescent, for the near-orthogonal parent geometry used in Section 4 of an earlier version. -/
theorem exists_eventually_gradient_projection_bound_on_unitPhysicalCrescent
    (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (ContinuousLinearMap.id ℝ (Vec d), 0),
        ∀ (T : CoordEquiv d) (β : Vec d), a = (T.toContinuousLinearMap, β) →
          (∀ x, vecEuclideanNorm (T x) ≤ 3 * vecEuclideanNorm x) → (∀ x, vecEuclideanNorm (T.symm x) ≤ 3 * vecEuclideanNorm x) →
          vecEuclideanNorm β ≤ 3 → vecNormSq (T.symm β) ≤ (1 / 8 : ℝ) ^ 2 →
          ∀ I : Finset (Fin d), let U := physicalCrescent T β I 2
            ∀ (u : H1Function U) {F : Vec d → Vec d}, IsWeakSolution u 0 F →
              GradMemLpOn U (ENNReal.ofReal p) F →
              GradMemLpOn U (ENNReal.ofReal p) u.grad ∧
              eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn U) ≤
                C * eLpNorm (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p) (volumeOn U) := by
  have hq : (1 : ℝ) < 2 := by norm_num
  let r := ENNReal.ofReal p
  have hp₂ : (2 : ℝ≥0∞) ≤ r := by
    simpa only [r, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨δ, hδ, C, hC, hPerturb⟩ := exists_perturbed_gradient_bound_on_orthantShell hd hp
  obtain ⟨ε, hε, hderiv⟩ := exists_derivative_neighborhood (d := d)
  obtain ⟨L₁, L₂, hLip⟩ := exists_uniform_crescentChart_bounds (d := d) 2 (3 * max 1 (Real.sqrt d)) hq
  let K₁ := ENNReal.ofReal (4 * Real.sqrt (d : ℝ)) * (((L₁ : ℝ≥0∞) ^ d) ^ (1 / r.toReal))
  let K₂ := ENNReal.ofReal ((d : ℝ) * (Real.sqrt (d : ℝ) * 2)) * (((L₂ : ℝ≥0∞) ^ d) ^ (1 / r.toReal))
  have hK (L : ℝ≥0) : ((L : ℝ≥0∞) ^ d) ^ (1 / r.toReal) < ∞ :=
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness)).lt_top
  have hK₁ : K₁ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK L₁)
  have hK₂ : K₂ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK L₂)
  refine ⟨K₂ * C * K₁, ENNReal.mul_lt_top (ENNReal.mul_lt_top hK₂ hC) hK₁, ?_⟩
  filter_upwards [eventually_norm_fderiv_crescentChart_sub_id_lt 2 hq hε,
    eventually_straightenedCoefficient_sub_id_bound 2 hq hδ] with a ha hδa
    T β hpar hT hTi hβ hb I U u F hu hF
  have hsmall : vecNormSq (T.symm β) ≤ (1 / (4 * 2 : ℝ)) ^ 2 := by norm_num at hb ⊢; exact hb
  let A := orthantShell I 2
  let B := physicalCrescent T β I 2
  let φ := crescentChart T β
  let ψ := crescentChartInv T β
  have hA := isOpen_orthantShell I 2
  have hB := isOpen_physicalCrescent T β I 2
  have hsh := roundAnnulus_subset_paddedClosedShell (d := d) hq
  have henc (x : Vec d) (hx : x ∈ IsotropicDrift.Foundations.roundAnnulus (0 : Vec d) 1 2) :=
    crescent_enclosure_of_small T β hq hsmall (hsh hx)
  have hφmap := mapsTo_crescentChart hq T β I henc
  have hψmap := mapsTo_crescentChartInv hq T β I henc
  have hφleft := crescentChart_leftInvOn T β I hq hsmall
  have hψleft := crescentChartInv_leftInvOn T β I hq hsmall
  obtain ⟨hL₁, hL₂, _⟩ := hLip T β (opNorm_le_of_vecEuclideanNorm_bound (by norm_num) hT)
    (opNorm_le_of_vecEuclideanNorm_bound (by norm_num) hTi)
    (norm_le_three_mul_max_of_vecEuclideanNorm_le hβ) hsmall
  have hD (x : Vec d) (hx : x ∈ B) : ‖fderiv ℝ φ x‖ ≤ 2 ∧ 1 / 2 ≤ |(fderiv ℝ φ x).det| :=
    hderiv _ (ha T β hpar x (hsh hx.1))
  have hφ := contDiffOn_forward_crescentChart T β hq hsmall I
  have hψ := (contDiffOn_crescentChartInv T β hq hsmall).mono (inter_subset_left : A ⊆ _)
  obtain ⟨v, _, _, hBack, hWeak⟩ := exists_straightened_weakForm T β I hq hsmall
    (by norm_num) (fun x hx => (hD x hx).1) u hu
  let D := fun y => fderiv ℝ φ (ψ y)
  let J := fun y => |(D y).det|⁻¹
  have hDcont : ContinuousOn D A := (hφ.continuousOn_fderiv_of_isOpen hB le_rfl).comp hψ.continuousOn hψmap
  have hJ : ContinuousOn J A := (ContinuousLinearMap.continuous_det.comp_continuousOn hDcont).abs.inv₀
    (fun y hy => ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hD _ (hψmap hy)).2))
  have hJle (y : Vec d) (hy : y ∈ A) : J y ≤ 2 := by
    have h := (inv_le_inv₀
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hD _ (hψmap hy)).2)
      (by norm_num : (0 : ℝ) < 1 / 2)).mpr (hD _ (hψmap hy)).2
    norm_num at h
    exact h
  let F' := straightenedFlux T β F
  have hPush (y : Vec d) (hy : y ∈ A) (z : Vec d) :
      vecEuclideanNorm ((J y • D y) z) ≤ (4 * Real.sqrt (d : ℝ)) * vecEuclideanNorm z := by
    rw [smul_apply, vecEuclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
    refine (mul_le_mul (hJle y hy) (norm_linear_apply_euclidean (D y) z)
      (vecEuclideanNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    calc
      _ ≤ 2 * (Real.sqrt (d : ℝ) * 2 * vecEuclideanNorm z) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD _ (hψmap hy)).1
            (Real.sqrt_nonneg _)) (vecEuclideanNorm_nonneg _)) (by norm_num)
      _ = _ := by ring
  obtain ⟨hF', hFn⟩ := gradMemLpOn_and_norm_of_field_transport hA.measurableSet
    (measurable_crescentChartInv T β) hψmap hψleft (hL₁.mono (inter_subset_left.trans hsh))
    ((hJ.smul hDcont).aestronglyMeasurable hA.measurableSet) hPush hF
  let E := fun y => ContinuousLinearMap.id ℝ (Vec d) - straightenedCoefficient T β y
  have hEc : ContinuousOn E A := continuousOn_const.sub
    (hJ.smul ((ContinuousLinearMap.compL ℝ (Vec d) (Vec d) (Vec d)).continuous₂.comp_continuousOn
      (hDcont.prodMk (continuous_euclideanTranspose.comp_continuousOn hDcont))))
  have hEm : AEStronglyMeasurable E (volumeOn A) := hEc.aestronglyMeasurable hA.measurableSet
  have hEb : ∀ᵐ y ∂volumeOn A, ∀ z, vecEuclideanNorm (E y z) ≤ δ * vecEuclideanNorm z :=
    (ae_restrict_mem hA.measurableSet).mono fun y hy z => by
      have he : E y z = -(straightenedCoefficient T β y z - z) := by
        simp only [E, sub_apply, ContinuousLinearMap.id_apply, neg_sub]
      rw [he, vecEuclideanNorm_neg]
      exact hδa T β hpar hsmall I y hy z
  obtain ⟨hEg, _⟩ := multiplier_toLp_eq (p := 2) hEm hδ.le hEb v.gradMemL2
  have hF₂ : GradMemLpOn A 2 F' := fun i => (hF' i).mono_exponent hp₂
  have hWp := perturbative_pairing v hF₂ E hEg (straightenedCoefficient T β) (fun _ => rfl) hWeak
  obtain ⟨hV, hVn⟩ := hPerturb I hEm hEb v hF' hWp
  obtain ⟨hU, hUn⟩ := pullbackGradient_memLp_and_norm hB hφ (measurable_crescentChart T β)
    hφmap hφleft (hL₂.mono (inter_subset_left.trans hsh))
    (fun x hx => (hD x hx).1) hV
  have he : (Poincare.pullbackGradient φ v.grad) =ᵐ[volumeOn B] u.grad :=
    (ae_restrict_mem hB.measurableSet).mono fun _ hx => (hBack hx).symm
  refine ⟨fun i => (hU i).ae_eq (he.mono fun _ hx => congrFun hx i), ?_⟩
  rw [← eLpNorm_congr_ae (he.mono fun _ hx => congrArg vecEuclideanNorm hx)]
  calc
    _ ≤ K₂ * eLpNorm (fun y => vecEuclideanNorm (v.grad y)) r (volumeOn A) := hUn
    _ ≤ K₂ * (C * eLpNorm (fun y => vecEuclideanNorm (F' y)) r (volumeOn A)) :=
      mul_le_mul_right hVn _
    _ ≤ K₂ * (C * (K₁ * eLpNorm (fun x => vecEuclideanNorm (F x)) r (volumeOn B))) := by
      exact mul_le_mul_right (mul_le_mul_right hFn _) _
    _ = _ := by ac_rfl

end IsotropicDrift.Foundations.Clearing
