/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularProjection
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.Neumann.ScaledSecondOrder
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Sobolev.Mean
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Scalar Neumann solve for the adjoint correction

On an annulus, the transpose of the map from flux to mean-zero
potential is the gradient of the corresponding scalar Neumann solve.
The latter has a high-exponent gradient bound by scaled regularity.
-/

public section

open MeasureTheory PDE IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {A : Set (Vec d)}

/-- The adjoint-potential gradient is available on all annular placements
and dilations, with an exact scalar source and no boundary flux. -/
theorem exists_annularAdjointPotential (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (c : Vec d) {r : ℝ} (hr : 0 < r)
    {f : Vec d → ℝ} (hf : MemL2On (roundAnnulus c (r * a) (r * b)) f)
    (hf₀ : MeanZeroOn (roundAnnulus c (r * a) (r * b)) f) :
    ∃ v : H1Function (roundAnnulus c (r * a) (r * b)), IsWeakSolution v f 0 := by
  obtain ⟨_, _, h⟩ := exists_weakSolution_on_scaled_roundAnnulus hd ha hab
  have hz : GradMemLpOn (roundAnnulus c (r * a) (r * b)) 2 (fun _ => 0) := fun i => by
    change MemLp (fun _ => (0 : ℝ)) 2 _
    exact MemLp.zero
  obtain ⟨v, _, hv, _⟩ := h c r hr hf hf₀ hz
  exact ⟨v, hv⟩

/-- The transpose identity for the two annular Neumann equations. -/
theorem annularAdjointPotential_pair {u v : H1Function A} {Y : Vec d → Vec d} {f g : Vec d → ℝ}
    (hfin : volume A ≠ ∞) (hU : IsWeakSolution u 0 Y) (hu : MeanZeroOn A u)
    (hV : IsWeakSolution v f 0) (hg : MemL2On A g)
    (hCenter : f = fun x => g x - integralAverage A g) :
    (∫ x in A, g x * u x) = ∫ x in A, vecDot (Y x) (v.grad x) := by
  let : IsFiniteMeasure (volumeOn A) := isFiniteMeasure_restrict.mpr hfin
  have he : (∫ x in A, f x * u x) = ∫ x in A, g x * u x := by
    rw [hCenter]
    simp only [sub_mul]
    rw [integral_sub (integrableOn_mul_of_memL2On hg u.memL2)
      ((u.memL2.integrable (by norm_num)).const_mul _), integral_const_mul, MeanZeroOn] at *
    rw [hu, mul_zero, sub_zero]
  have h₁ := hV.2.2 u
  have h₂ := hU.2.2 v
  rw [he] at h₁
  simp only [Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, integral_zero, add_zero, zero_add] at h₁ h₂
  calc
    _ = ∫ x in A, vecDot (v.grad x) (u.grad x) := h₁.symm
    _ = ∫ x in A, vecDot (u.grad x) (v.grad x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => vecDot_comm _ _)
    _ = _ := h₂

/-- A scalar Neumann source in (L^p), (pge2), gives one factor of
the radius in the (L^p) bound for its gradient. -/
theorem annularAdjointPotential_high_bound (hd : 2 ≤ d) {a b p : ℝ}
    (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {r : ℝ}, 0 < r →
      let A := roundAnnulus z (r * a) (r * b)
      let t := ENNReal.ofReal p
      ∀ (u : H1Function A) {f : Vec d → ℝ}, IsWeakSolution u f 0 → MemLp f t (volumeOn A) →
        VecMemLp t A u.grad ∧ vecLpNorm t A u.grad ≤ ENNReal.ofReal (C * r) * eLpNorm f t (volumeOn A) := by
  obtain ⟨K, hK, hEst⟩ := exists_coordinate_w1p_bound_on_scaled_roundAnnulus hd ha hab hp
  refine ⟨(d : ℝ) * K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro z r hr A t u f hu hf
  have ht : 1 ≤ t := ENNReal.one_le_ofReal.mpr ((by norm_num : (1 : ℝ) ≤ 2).trans hp)
  have hcoord (i : Fin d) : MemLp (fun x => u.grad x i) t (volumeOn A) ∧
      eLpNorm (fun x => u.grad x i) t (volumeOn A) ≤
        ENNReal.ofReal (K * r) * eLpNorm f t (volumeOn A) := by
    obtain ⟨v, hv, he, _⟩ := hEst z hr u hu hf i
    rw [← hv, ENNReal.ofReal_mul hK]
    exact ⟨v.memLp, by simpa only [mul_assoc] using he⟩
  refine ⟨fun i => (hcoord i).1, ?_⟩
  let F := fun (i : Fin d) x => |u.grad x i|
  have hnorm : vecLpNorm t A u.grad ≤ eLpNorm (∑ i, F i) t (volumeOn A) := by
    apply eLpNorm_mono (GradMemLpOn.memLp_vecEuclideanNorm (fun i => (hcoord i).1)).aestronglyMeasurable
    intro x
    rw [Finset.sum_apply, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (u.grad x i)))]
    exact vecEuclideanNorm_le_sum_abs _
  refine hnorm.trans ((eLpNorm_sum_le ht).trans ?_)
  have hF (i : Fin d) : eLpNorm (F i) t (volumeOn A) =
      eLpNorm (fun x => u.grad x i) t (volumeOn A) :=
    eLpNorm_congr_norm_ae ((hcoord i).1.norm.aestronglyMeasurable)
      ((hcoord i).1.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
        dsimp only [F]
        rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_eq_abs])
  calc
    _ ≤ ∑ _ : Fin d, ENNReal.ofReal (K * r) * eLpNorm f t (volumeOn A) :=
      Finset.sum_le_sum fun i _ => (hF i).trans_le (hcoord i).2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        show (d : ℝ) * K * r = d * (K * r) by ring,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]

end IsotropicDrift.Construction

end
