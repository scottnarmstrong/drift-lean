/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.EnergyGap
public import IsotropicDrift.Foundations.Deficit.ChildLaw
public import IsotropicDrift.Foundations.Deficit.SignedField
public import PDEFoundation.Sobolev.H1.VectorMeanOscillation
import IsotropicDrift.Foundations.ContractionClaim.WeightedMeanLaw
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.AffineCovariance
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.AffineVolume

/-! # The centered child weighted mean

The paper, Section 10.
Translate the minimizing fields to the reference cube and use the same
measurable weighted-mean functional for every child.
-/

public section

open MeasureTheory PDE Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Pointwise

namespace IsotropicDrift.Foundations.ContractionClaim

open Scaling PoincareForms

variable {d : ℕ}

private theorem affineDomain_cube_one (z w : Vec d) (R : ℝ) :
    affineDomain z 1 (cube w R) = cube (w + z) R := by
  ext x
  rw [mem_affineDomain_iff one_ne_zero, inv_one, one_smul]
  constructor <;> intro h i hi <;> specialize h i hi <;>
    simp only [Pi.add_apply, Pi.sub_apply] at h ⊢ <;>
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem cast_h10_grad {U V : Set (Vec d)} (h : U = V) (φ : H10Function U) :
    (h ▸ φ : H10Function V).grad = φ.grad := by
  subst V
  rfl

private theorem solenoidal_comp_add {R : ℝ} (z : Vec d)
    {g : Vec d → Vec d} (hg : IsSolenoidalZero (cube z R) g) :
    IsSolenoidalZero (cube 0 R) (fun x => g (x + z)) := by
  have he := affineDomain_cube_one z (0 : Vec d) R
  rw [zero_add] at he
  have ht : translateSet z (cube (0 : Vec d) R) = cube z R := by
    simpa only [affineDomain, one_smul] using he
  have hmp := measurePreserving_addRight_restrict_translateSet z (cube 0 R)
  rw [ht] at hmp
  refine ⟨fun i => (hg.1 i).comp_measurePreserving hmp, fun ψ => ?_⟩
  let ψ' := castH1 he (affineH1 ψ z one_pos)
  have hgrad (x : Vec d) : ψ'.grad (x + z) = ψ.grad x := by
    simp only [ψ', castH1_grad, affineH1_grad, inv_one, one_smul, add_sub_cancel_right]
  have hi := setIntegral_comp_affine (U := cube (0 : Vec d) R) z one_pos
    (fun x => vecDot (g x) (ψ'.grad x))
  rw [he, one_pow, inv_one, one_mul, hg.2 ψ'] at hi
  simpa only [one_smul, hgrad] using hi

private theorem exists_centered_trial {R : ℝ} (z : Vec d) (c : Vec d → Mat d)
    (p q : Vec d) (φ : H10Function (cube z R)) {g : Vec d → Vec d}
    (hmin : IsLeast (cgEnergies (cube z R) c p q)
      (cgEnergy (cube z R) c (fun x => p + φ.grad x) (fun x => q + g x))) :
    ∃ Φ : H10Function (cube (0 : Vec d) R),
      (∀ x, Φ.grad x = φ.grad (x + z)) ∧
      IsLeast (cgEnergies (cube 0 R) (fun x => c (x + z)) p q)
        (cgEnergy (cube 0 R) (fun x => c (x + z))
          (fun x => p + Φ.grad x) (fun x => q + g (x + z))) := by
  have hd := affineDomain_cube_one (-z) z R
  rw [add_neg_cancel] at hd
  let Φ : H10Function (cube (0 : Vec d) R) := hd ▸ affineH10 φ (-z) one_pos
  have hΦ (x : Vec d) : Φ.grad x = φ.grad (x + z) := by
    dsimp only [Φ]
    rw [cast_h10_grad]
    exact (affineH1_grad φ.toH1Function (-z) one_pos x).trans (by simp)
  refine ⟨Φ, hΦ, ?_⟩
  have he := cgEnergies_affine (-z) one_pos c p q (U := cube z R)
  rw [hd] at he
  simp only [inv_one, one_smul, sub_neg_eq_add] at he
  rw [he]
  have hE : cgEnergy (cube 0 R) (fun x => c (x + z))
          (fun x => p + Φ.grad x) (fun x => q + g (x + z)) =
      cgEnergy (cube z R) c (fun x => p + φ.grad x) (fun x => q + g x) := by
    simp only [cgEnergy_eq_setAverage_blockMatrix, hΦ, setAverage_eq, smul_eq_mul,
      Measure.real]
    have h := integralAverage_comp_affineInv (-z) one_pos (cube z R) (fun x =>
      (1 / 2 : ℝ) * (Sum.elim (p + φ.grad x) (q + g x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p + φ.grad x) (q + g x))))
    rw [hd] at h
    simpa only [inv_one, one_smul, sub_neg_eq_add, integralAverage] using h
  exact hE.symm ▸ hmin

/-- A single measurable function of the centered coefficient datum computes
the spatial weighted mean in every physical child, also for the transposed
coefficient in the negative orientation. -/
theorem exists_measurable_centered_child_mean {R : ℝ} (hR : 0 < R)
    (p q : Vec d) (transposed : Bool) :
    ∃ F : (BoundedBorel (cube (0 : Vec d) R) → Mat d × (ℕ → Vec d)) → Vec d,
      Measurable F ∧ ∀ (z : Vec d) (c : Vec d → Mat d), IsCGData (cube z R) c →
      ∀ (φ : H10Function (cube z R)) (g : Vec d → Vec d), IsSolenoidalZero (cube z R) g →
      let a := deficitCoefficient transposed c
      IsLeast (cgEnergies (cube z R) a p q)
        (cgEnergy (cube z R) a (fun x => p + φ.grad x) (fun x => q + g x)) →
      F (centeredCoefficientDatum z R c) =
        vectorIntegralAverage (cube z R) (fun x =>
          weightedAdjointGradient (a x) (p + φ.grad x) (q + g x)) := by
  let U := cube (0 : Vec d) R
  obtain ⟨F, hF, hFe⟩ := exists_measurable_weighted_mean (isOpen_cube (0 : Vec d) R)
    (isOpenBoundedConvexDomain_cube (0 : Vec d) R).isBoundedDomain.isBounded
    ⟨0, center_mem_cube (0 : Vec d) hR⟩ p q
  let S := BoundedBorel U → Mat d × (ℕ → Vec d)
  let orient (s : S) : S := fun E => (if transposed then (s E).1ᵀ else (s E).1, (s E).2)
  have horient : Measurable orient := by
    apply Measurable.of_eval
    intro E
    have hM : Measurable (fun s : S => (s E).1) := measurable_fst.comp (measurable_pi_apply _)
    have hV : Measurable (fun s : S => (s E).2) := measurable_snd.comp (measurable_pi_apply _)
    cases transposed
    · exact hM.prodMk hV
    · exact (continuous_id.matrix_transpose.measurable.comp hM).prodMk hV
  refine ⟨F ∘ orient, hF.comp horient, ?_⟩
  intro z c hc φ g hg a hmin
  obtain ⟨Φ, hΦ, hmin'⟩ := exists_centered_trial z a p q φ hmin
  obtain ⟨_, _, μ, M, h⟩ := isCGData_iff_exists_ellipticOn.mp (isCGData_centered_child z hR hc)
  obtain ⟨M', h'⟩ := h.deficitCoefficient transposed
  have heq (x : Vec d) : deficitCoefficient transposed (fun y => c (z + y)) x = a (x + z) := by
    cases transposed <;> simp only [a, deficitCoefficient, Bool.false_eq_true, ite_false,
      ite_true, add_comm]
  have h'' : EllipticOn U (fun x => a (x + z)) μ M' := by
    rw [funext heq] at h'
    exact h'
  have hdatum : orient (centeredCoefficientDatum z R c) =
      restrictField U (fun x => a (x + z)) (fun _ _ => 0) := by
    funext E
    apply Prod.ext
    · ext i j
      cases transposed <;>
        simp only [orient, centeredCoefficientDatum, restrictField, a, deficitCoefficient,
          Bool.false_eq_true, ite_false, ite_true, Matrix.transpose_apply, of_apply, add_comm]
    · rfl
  change F (orient (centeredCoefficientDatum z R c)) = _
  rw [hdatum, hFe _ h'' _ Φ _ (solenoidal_comp_add z hg) hmin']
  ext i
  rw [vectorIntegralAverage_apply, vectorIntegralAverage_apply]
  have hd := affineDomain_cube_one (-z) z R
  rw [add_neg_cancel] at hd
  have hshift := integralAverage_comp_affineInv (-z) one_pos (cube z R)
    (fun x => weightedAdjointGradient (a x) (p + φ.grad x) (q + g x) i)
  rw [hd] at hshift
  simpa only [hΦ, inv_one, one_smul, sub_neg_eq_add] using hshift

end IsotropicDrift.Foundations.ContractionClaim

end
