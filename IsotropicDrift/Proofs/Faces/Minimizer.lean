/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import PDEFoundation.Geometry.ConvexDomain
public import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.Potentials
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! # Uniqueness and integrability of the face minimizer's potential gradients -/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ} {Q K : Set (Vec d)} {a : Vec d → Mat d}

private theorem potentials_eq_of_fields {m : Mat d} (hm : IsUnit (symmPart m).det)
    {u v u' v' : Vec d} (h₁ : u + v = u' + v')
    (h₂ : m *ᵥ u - mᵀ *ᵥ v = m *ᵥ u' - mᵀ *ᵥ v') :
    u = u' ∧ v = v' := by
  have he := sub_cgTheta_eq m hm u v
  rw [h₁, h₂, sub_cgTheta_eq m hm u' v'] at he
  have hv : v = v' := by
    funext i
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (congrFun he.symm i)
  exact ⟨add_right_cancel (hv ▸ h₁), hv⟩

/-- Two minimizing admissible pairs determine the same two potential gradients a.e. -/
theorem face_minimizer_gradients_ae_eq (hQ : IsOpenBoundedConvexDomain Q) (hne : Q.Nonempty)
    {μ M : ℝ} (hell : EllipticOn Q a μ M) {A : Mat2 d} (hA : IsCoarseGrainedMatrix Q a A)
    (p q : Vec d) (φ φ' : H10Function Q) {g g' : Vec d → Vec d}
    (hg : IsSolZero Q g) (hg' : IsSolZero Q g')
    (he : cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) =
      1 / 2 * dotProduct (vec2 p q) (A *ᵥ vec2 p q))
    (he' : cgEnergy Q a (fun x => p + φ'.grad x) (fun x => q + g' x) =
      1 / 2 * dotProduct (vec2 p q) (A *ᵥ vec2 p q))
    (u v u' v' : H1Function Q)
    (h₁ : ∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x)
    (h₂ : ∀ᵐ x ∂volume.restrict Q, q + g x = a x *ᵥ u.grad x - (a x)ᵀ *ᵥ v.grad x)
    (h₁' : ∀ᵐ x ∂volume.restrict Q, p + φ'.grad x = u'.grad x + v'.grad x)
    (h₂' : ∀ᵐ x ∂volume.restrict Q, q + g' x = a x *ᵥ u'.grad x - (a x)ᵀ *ᵥ v'.grad x) :
    ∀ᵐ x ∂volume.restrict Q, u.grad x = u'.grad x ∧ v.grad x = v'.grad x := by
  have hleast := ((isCoarseGrainedMatrix_iff_isCoarseGrained A).mp hA).2 p q
  have hmin (e) (hme : e ∈ cgEnergies Q a p q) :
      cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) ≤ e := he.trans_le (hleast.2 hme)
  have hmin' (e) (hme : e ∈ cgEnergies Q a p q) :
      cgEnergy Q a (fun x => p + φ'.grad x) (fun x => q + g' x) ≤ e := he'.trans_le (hleast.2 hme)
  obtain ⟨hφ, hg_eq⟩ := minimizer_unique_ae hQ.isOpen hQ.isBoundedDomain.isBounded hQ.convex hne hell p q φ φ'
    ((isSolZero_iff_isSolenoidalZero g).mp hg) ((isSolZero_iff_isSolenoidalZero g').mp hg') hmin hmin'
  filter_upwards [h₁, h₂, h₁', h₂', hφ, hg_eq, hell.elliptic] with x e₁ e₂ e₁' e₂' hφ hg_eq hx
  apply potentials_eq_of_fields (isUnit_det_symmPart hell.pos hx)
  · rw [← e₁, ← e₁', hφ]
  · rw [← e₂, ← e₂', hg_eq]

private theorem coordinate_le_pair_size (u v : Vec d) (i : Fin d) :
    |u i| ≤ Real.sqrt (vecNormSq u + vecNormSq v) :=
  (abs_apply_le_vecEuclideanNorm u i).trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (vecNormSq_nonneg v)))

/-- A finite normalized bound for both gradients implies ordinary coordinatewise
Lebesgue membership on the exterior. -/
theorem face_gradient_memLp {r : ℝ≥0∞} (hQ : MeasurableSet Q) (hK : MeasurableSet K)
    (hvol : volume Q ≠ ∞) {u v : H1Function Q}
    (hbound : avgLpNorm r Q ((Q \ K).indicator fun x =>
      Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x))) < ∞) :
    VecMemLp r (Q \ K) u.grad ∧ VecMemLp r (Q \ K) v.grad := by
  let f (x : Vec d) := Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x))
  have hQK := hQ.diff hK
  have hμ : (volume.restrict Q).restrict (Q \ K) = volume.restrict (Q \ K) := by
    rw [Measure.restrict_restrict hQK, inter_eq_left.mpr sdiff_subset]
  have hmem : MemLp ((Q \ K).indicator f) r (volume.restrict Q) := by
    apply memLp_iff.mpr
    apply lt_top_iff_ne_top.mpr
    intro htop
    have hc : 0 < (volume Q)⁻¹ ^ (1 / r).toReal := ENNReal.rpow_pos_of_nonneg
      (pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr hvol)) ENNReal.toReal_nonneg
    rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm r hvol, htop, ENNReal.mul_top hc.ne'] at hbound
    exact lt_irrefl _ hbound
  have hf : MemLp f r (volume.restrict (Q \ K)) := by
    rw [← hμ]
    exact (memLp_indicator_iff_restrict hQK).mp hmem
  have hcoord (w : H1Function Q) (i : Fin d) (hw : ∀ x, |w.grad x i| ≤ f x) :
      MemLp (fun x => w.grad x i) r (volume.restrict (Q \ K)) :=
    hf.of_le ((w.gradMemL2 i).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono sdiff_subset le_rfl))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hw x)
  exact ⟨fun i => hcoord u i (fun x => coordinate_le_pair_size (u.grad x) (v.grad x) i),
    fun i => hcoord v i (fun x => by
      simpa only [add_comm (vecNormSq (v.grad x))] using coordinate_le_pair_size (v.grad x) (u.grad x) i)⟩

end IsotropicDrift.Construction

end
