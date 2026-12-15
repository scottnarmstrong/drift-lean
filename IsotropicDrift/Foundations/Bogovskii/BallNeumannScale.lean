/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.BallNeumannLp
import PDEFoundation.PDE.DGNM.Scaling

/-!
# Neumann bounds on all round balls

Scaling the potential by the radius preserves gradient
amplitude. The two (L^q) norms scale by the same volume factor.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem vecDot_smul_right_scale {d : ℕ} (a : ℝ) (F G : Vec d) :
    vecDot F (a • G) = a * vecDot F G := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- For every finite (qge2), the ball Neumann gradient and its
solenoidal complement have uniform bounds under translation and dilation. -/
theorem exists_ball_neumann_gradient_Lp {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 2 ≤ q) :
    let p := ENNReal.ofReal q
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      let U := euclideanBall c R
      ∀ {F : Vec d → Vec d}, MemLp (fun x => vecEuclideanNorm (F x)) p (volumeOn U) →
        (∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) (volumeOn U)) →
        ∃ u : H1Function U, MeanZeroOn U u ∧
          (∀ ψ : H1Function U, (∫ x in U, vecDot (u.grad x) (ψ.grad x)) =
            ∫ x in U, vecDot (F x) (ψ.grad x)) ∧
          MemLp (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn U) ∧
          eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn U) ≤
            C * eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn U) := by
  let p := ENNReal.ofReal q
  let B := euclideanBall (0 : Vec d) 1
  obtain ⟨C, hC, hB⟩ := exists_ballGradientProjection_unitLp_bound hd hq
  refine ⟨C, hC, ?_⟩
  intro c R hR U F hF hFm
  let T : Vec d → Vec d := fun y => R • y + c
  let G := F ∘ T
  let W := translateSet c (R • B)
  have hW : W = U := by
    dsimp only [W, U, B]
    rw [DGNM.translateSet_smul_euclideanBall c hR, mul_one]
  have hmap := DGNM.map_affineScale_volumeOn c hR B
  have hmem : MemLp (fun x => vecEuclideanNorm (F x)) p (Measure.map T (volumeOn B)) := by
    change MemLp _ p (Measure.map (fun y => R • y + c) (volumeOn B))
    rw [hmap, show translateSet c (R • B) = U from hW]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have hG : MemLp (fun x => vecEuclideanNorm (G x)) p (volumeOn B) :=
    hmem.comp_of_map (DGNM.affineScale c hR.ne').measurable.aemeasurable
  have hGm (i : Fin d) : AEStronglyMeasurable (fun x => G x i) (volumeOn B) := by
    have h : AEMeasurable (fun x => F x i) (volumeOn W) := hW.symm ▸ (hFm i).aemeasurable
    exact (DGNM.aemeasurable_comp_affineScale c hR h).aestronglyMeasurable
  obtain ⟨u, humean, hN, hu, hub⟩ := hB hG hGm
  let v := DGNM.H1copy ((u.dilate hR).translate c) hW
    (fun x => R * u (R⁻¹ • (x - c))) (fun _ => rfl)
    (fun x => u.grad (R⁻¹ • (x - c))) (fun _ => rfl)
  have hV (y : Vec d) : v (T y) = R * u y := by
    change R * u (R⁻¹ • (R • y + c - c)) = _
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hDv (y : Vec d) : v.grad (T y) = u.grad y := by
    change u.grad (R⁻¹ • (R • y + c - c)) = _
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  let A := ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / p).toReal
  have hA₀ : A ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR d)))
    ENNReal.ofReal_ne_top).ne'
  have hAt : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hS (g : Vec d → ℝ) :
      eLpNorm (fun y => g (T y)) p (volumeOn B) = A * eLpNorm g p (volumeOn U) := by
    have h := DGNM.eLpNorm_comp_affineScale c hR B g p
    rw [show translateSet c (R • B) = U from hW] at h
    exact h
  have hSU (g : Vec d → ℝ) : (∫ y in B, g (T y)) = (R ^ d)⁻¹ * ∫ x in U, g x := by
    have h := DGNM.setIntegral_comp_affineScale c hR B g
    rw [show translateSet c (R • B) = U from hW] at h
    exact h
  have hvLp := hS (fun x => vecEuclideanNorm (v.grad x))
  have he : (fun y => vecEuclideanNorm (v.grad (T y))) = fun y => vecEuclideanNorm (u.grad y) :=
    funext (fun y => congrArg vecEuclideanNorm (hDv y))
  rw [he] at hvLp
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · change (∫ x in U, v x) = 0
    have h := hSU (⇑v)
    simp_rw [hV, integral_const_mul, show ∫ y in B, u y = 0 from humean, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (pow_ne_zero _ hR.ne'))
  · intro ψ
    let ψ₀ := DGNM.blowUp ψ c hR (show euclideanBall c R ⊆ U from Subset.rfl)
    have h := hN ψ₀
    have hψ (y : Vec d) : ψ₀.grad y = R • ψ.grad (T y) := rfl
    simp_rw [hψ, vecDot_smul_right_scale, integral_const_mul] at h
    have heq : (∫ y in B, vecDot (u.grad y) (ψ.grad (T y))) =
        ∫ y in B, vecDot (G y) (ψ.grad (T y)) :=
      mul_left_cancel₀ hR.ne' h
    have hL := hSU (fun x => vecDot (v.grad x) (ψ.grad x))
    have hR' := hSU (fun x => vecDot (F x) (ψ.grad x))
    simp_rw [hDv] at hL
    apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero d hR.ne'))
    exact hL.symm.trans (heq.trans hR')
  · apply lt_top_iff_ne_top.mpr
    intro H
    rw [H, ENNReal.mul_top hA₀] at hvLp
    exact hu.eLpNorm_ne_top hvLp
  · have H := hub
    rw [hvLp] at H
    change A * _ ≤ C * eLpNorm (fun y => vecEuclideanNorm (F (T y))) p (volumeOn B) at H
    rw [hS (fun x => vecEuclideanNorm (F x)), mul_left_comm C A] at H
    have H' := mul_le_mul_right H A⁻¹
    simpa only [ENNReal.inv_mul_cancel_left hA₀ hAt] using H'

end IsotropicDrift.Foundations.Bogovskii
