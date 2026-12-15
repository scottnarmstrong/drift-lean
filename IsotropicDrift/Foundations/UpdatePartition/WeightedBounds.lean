/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.LatticeCurrent
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Foundations.UpdatePartition.TrialNorm
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Weighted bounds for the current and its divergence

The current and the differentiated partition sum share the weighted
estimate in Section 11, with one factor of the scale for
the derivative of the weights.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- The normalized partition sum estimate at Section 11. -/
theorem normalized_weighted_update_sum_le (hd : 3 ≤ d) {S : ℝ} (hS : 1 ≤ S)
    (x : Vec d) {A b : ℝ} (hA : 0 ≤ A)
    (w : (Fin d → ℤ) → Vec d → ℝ) (Q : (Fin d → ℤ) → Vec d → Vec d)
    (f : Vec d → ℝ)
    (hw : ∀ᵐ y ∂volume, ∀ z, |w z y| ≤ A / S ^ d ∧
      (y ∉ eBall (latticePoint z) (1.02 * S) → w z y = 0))
    (hQ : ∀ z, ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (2 * S)) (Q z) ≤
      ENNReal.ofReal b)
    (hf : AEStronglyMeasurable f (volume.restrict (eBall x S)))
    (hdom : ∀ᵐ y ∂volume.restrict (eBall x S),
      |f y| ≤ ∑ᶠ z, |w z y| * vecEuclideanNorm (Q z y)) :
    ENNReal.ofReal S * avgLpNorm (2 * d : ℕ) (eBall x S) f ≤
      ENNReal.ofReal (11 ^ d * A * (2 : ℝ) ^ (d * (1 / (↑(2 * d) : ℝ≥0∞)).toReal) * b) := by
  let e : ℝ≥0∞ := (2 * d : ℕ)
  let a := (1 / e).toReal
  let D := volume (eBall x S) ^ a
  let X := ENNReal.ofReal ((2 : ℝ) ^ d) ^ a
  let P := ENNReal.ofReal S
  let B := ENNReal.ofReal b
  let W := ENNReal.ofReal (11 ^ d * A)
  have hs : 0 < S := zero_lt_one.trans_le hS
  have hp0 : P ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hpT : P ≠ ∞ := ENNReal.ofReal_ne_top
  have he : 1 ≤ e := by
    change (1 : ℝ≥0∞) ≤ ↑(2 * d)
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hQ' (z : Fin d → ℤ) : vecLpNorm e (eBall (latticePoint z) (2 * S)) (Q z) ≤
      (X * D) * (P⁻¹ * B) := by
    rw [to_normed_update_ball (by positivity : 0 < 2 * S),
      volume_eBall_scale x (latticePoint z) hs (by positivity),
      mul_div_cancel_right₀ _ hs.ne', ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
    apply mul_le_mul_right
    have hh := mul_le_mul_right (hQ z) P⁻¹
    change P⁻¹ * (P * _) ≤ _ at hh
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hp0 hpT, one_mul] at hh
  have hraw := eLpNorm_weighted_update_sum_le he hS x hA _ w Q f hw hQ' hf hdom
  change eLpNorm f e (volume.restrict (eBall x S)) ≤ W * ((X * D) * (P⁻¹ * B)) at hraw
  have hd0 := volume_eBall_pos x hs
  have hdT := volume_eBall_ne_top x S
  have hD₁ : (volume (eBall x S))⁻¹ ^ a * D = 1 := by
    unfold D
    rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
      ENNReal.inv_mul_cancel hd0 hdT, ENNReal.one_rpow]
  have hP₁ : P * P⁻¹ = 1 := ENNReal.mul_inv_cancel hp0 hpT
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hdT]
  calc
    _ ≤ P * ((volume (eBall x S))⁻¹ ^ a * (W * ((X * D) * (P⁻¹ * B)))) :=
      mul_le_mul_right (mul_le_mul_right hraw _) _
    _ = (P * P⁻¹) * ((volume (eBall x S))⁻¹ ^ a * D) * (W * X * B) := by ac_rfl
    _ = _ := by
      rw [hP₁, hD₁, one_mul, one_mul]
      have heq : ((2 : ℝ) ^ d) ^ a = (2 : ℝ) ^ ((d : ℝ) * a) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      change ENNReal.ofReal (11 ^ d * A) * X * ENNReal.ofReal b = _
      rw [show X = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * a)) by
        dsimp only [X]
        rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (by norm_num) _) ENNReal.toReal_nonneg, heq],
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- The locally flattened trial bounds imply the scale-ball bounds on the
full current and its weak divergence at Section 11. -/
theorem partition_scaled_current_div_bounds (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
        (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
        (ν : Fin (nSub d)) (b : ℝ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν.val + 1)
      let Q := jQ p kit dat n σ Pm st ω ν
      let J := jNu p kit dat n σ Pm st ω ν
      IsAdmissibleHierarchy T n st.labels →
      (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta ν z) ∧
        HasWeakGradientOn univ (etaPart st S z) (dat.deta ν z)) →
      (∀ z, ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ)
        (eBall (latticePoint z) (2 * S)) (Q z) ≤ ENNReal.ofReal b) →
      IsWeakDivergence J (dat.divJ ν) →
      (dat.divJ ν =ᵐ[volume] fun x => ∑ᶠ z : Fin d → ℤ, vecDot (dat.deta ν z x) (Q z x)) →
      ∀ x, ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall x S) J ≤ ENNReal.ofReal (C * b) ∧
        ENNReal.ofReal S ^ (2 : ℕ) * avgLpNorm (2 * d : ℕ) (eBall x S) (dat.divJ ν) ≤
          ENNReal.ofReal (C * b) := by
  classical
  obtain ⟨A, hA, hweights⟩ := etaPart_weak_gradient_bounds hd
  let e : ℝ≥0∞ := (2 * d : ℕ)
  let C := (11 : ℝ) ^ d * A * (2 : ℝ) ^ (d * (1 / e).toReal)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨C, hC, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (etaPart_tsupport_subset hd) hweights))
  intro K α T ⟨hscale, hSupp, hweights⟩ E η Λ kit dat n σ Pm st ω ν b
  dsimp only
  intro hH hD hQ hWeak hDiv x
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν.val + 1)
  let J := jNu p kit dat n σ Pm st ω ν
  let Q := jQ p kit dat n σ Pm st ω ν
  let ηz := etaPart st S
  let D := dat.deta ν
  let f := dat.divJ ν
  let B := eBall x S
  obtain ⟨hs, hr, hR, _⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hWs := hweights n st S hH hr hR D hD
  have hsupp (z : Fin d → ℤ) : tsupport (ηz z) ⊆ eBall (latticePoint z) (1.02 * S) :=
    hSupp n st S hH hr hR z
  let t := latticeBall (fun i => ⌊x i⌋) ⌈4 * S⌉₊
  have hB : IsOpen B := isOpen_lt (continuous_vecEuclideanNorm.comp
    (continuous_id.sub continuous_const)) continuous_const
  have hvol : ∀ᵐ y ∂volume.restrict B, y ∈ B := ae_restrict_mem hB.measurableSet
  have hJm : AEStronglyMeasurable (fun x => vecEuclideanNorm (J x)) (volume.restrict B) :=
    continuous_vecEuclideanNorm.comp_aestronglyMeasurable hWeak.1.aestronglyMeasurable.restrict
  have hfm : AEStronglyMeasurable (fun y => S * f y) (volume.restrict B) :=
    hWeak.2.1.aestronglyMeasurable.restrict.const_mul S
  constructor
  · have hw : ∀ᵐ y ∂volume, ∀ z, |ηz z y| ≤ A / S ^ d ∧
        (y ∉ eBall (latticePoint z) (1.02 * S) → ηz z y = 0) := by
      filter_upwards [hWs] with y hy z
      refine ⟨?_, fun hn => image_eq_zero_of_notMem_tsupport (fun hm => hn (hsupp z hm))⟩
      rw [abs_of_nonneg (etaPart_nonneg st S z y)]
      exact (le_add_of_nonneg_right (mul_nonneg hS.le (vecEuclideanNorm_nonneg _))).trans (hy.1 z)
    refine normalized_weighted_update_sum_le hd hs x hA.le ηz Q _ hw hQ hJm ?_
    refine Eventually.of_forall fun y => ?_
    rw [abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact (vecEuclideanNorm_finsum_le (fun z => ηz z y • Q z y)).trans_eq (by
      congr 1
      funext z
      exact vecEuclideanNorm_smul _ _)
  · let w (z : Fin d → ℤ) (y : Vec d) := S * vecEuclideanNorm (D z y)
    have hw : ∀ᵐ y ∂volume, ∀ z, |w z y| ≤ A / S ^ d ∧
        (y ∉ eBall (latticePoint z) (1.02 * S) → w z y = 0) := by
      filter_upwards [hWs] with y hy z
      refine ⟨?_, fun hn => by
        dsimp only [w]
        rw [hy.2.2.1 z hn, vecEuclideanNorm_eq_zero_iff.mpr rfl, mul_zero]⟩
      rw [abs_of_nonneg (mul_nonneg hS.le (vecEuclideanNorm_nonneg _))]
      exact (le_add_of_nonneg_left (etaPart_nonneg st S z y)).trans (hy.1 z)
    have hdom : ∀ᵐ y ∂volume.restrict B, |S * f y| ≤
        ∑ᶠ z, |w z y| * vecEuclideanNorm (Q z y) := by
      filter_upwards [hvol, hDiv.filter_mono (ae_mono Measure.restrict_le_self),
        hWs.filter_mono (ae_mono Measure.restrict_le_self)] with y hy hfy hwy
      have hz0 (z : Fin d → ℤ) (hz : z ∉ t) : D z y = 0 :=
        hwy.2.2.1 z (fun h => hz (lattice_mem_box_of_overlap hs hy h))
      have hs₁ : Function.support (fun z => vecDot (D z y) (Q z y)) ⊆ ↑t := by
        intro z hz
        by_contra hn
        exact hz (by change vecDot (D z y) (Q z y) = 0; rw [hz0 z hn]; simp [vecDot])
      have hs₂ : Function.support (fun z => |w z y| * vecEuclideanNorm (Q z y)) ⊆ ↑t := by
        intro z hz
        by_contra hn
        exact hz (by dsimp only [w]; rw [hz0 z hn, vecEuclideanNorm_eq_zero_iff.mpr rfl,
          mul_zero, abs_zero, zero_mul])
      change |S * f y| ≤ _
      change f y = _ at hfy
      rw [hfy, finsum_eq_sum_of_support_subset _ hs₁, finsum_eq_sum_of_support_subset _ hs₂,
        abs_mul, abs_of_pos hS]
      calc
        _ ≤ S * ∑ z ∈ t, |vecDot (D z y) (Q z y)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hS.le
        _ ≤ _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro z _
          rw [abs_of_nonneg (mul_nonneg hS.le (vecEuclideanNorm_nonneg _)), mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_vecDot_le_vecEuclideanNorm_mul _ _) hS.le
    have h := normalized_weighted_update_sum_le hd hs x hA.le w Q (fun y => S * f y) hw hQ hfm hdom
    change _ * avgLpNorm e B (S • f) ≤ _ at h
    rw [avgLpNorm, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hS,
      ← mul_assoc, ← pow_two] at h
    exact h

end IsotropicDrift.Construction

end
