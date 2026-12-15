/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.LatticeCurrent
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.TrialCap
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The coefficient term of the update gradient

The cap controls the trial values on the support of the partition
derivatives (Section 11). The coefficient bound there
(Section 11) then bounds the first term in the definition of
the update gradient (Section 11).
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

private theorem cap_nonneg (p : ConstructionParams d) (n : ℕ) :
    0 ≤ capThreshold p n := by
  have hr (k : ℕ) : 0 < p.S.r k := by unfold ScaleParameters.r; positivity
  have hL : 0 < p.S.bigL n := div_pos (hr _) (hr _)
  have he : 0 < p.S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
  unfold capThreshold
  exact (mul_pos (mul_pos (mul_pos p.E.cCap_pos (Real.rpow_pos_of_pos hL _)) he)
    (Real.rpow_pos_of_pos hL _)).le

/-- The first term of the formula for the update gradient satisfies the
pointwise cap bound a.e. (Section 11). -/
theorem partition_coefficient_term_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (dat : UpdateData d) (n : ℕ)
        (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
        (ν : Fin (nSub d)),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν.val + 1)
      IsAdmissibleHierarchy T n st.labels →
      (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta ν z) ∧
        HasWeakGradientOn univ (etaPart st S z) (dat.deta ν z)) →
      (∀ z : Fin d → ℤ, ContinuousOn (dat.phi ν z) (eBall (latticePoint z) (6 * S))) →
      (∀ᵐ x ∂volume, (∃ z, dat.deta ν z x ≠ 0) → OpNormLe (trialCoeff σ Pm st ω x) 2) →
      ∀ᵐ x ∂volume, S * vecEuclideanNorm
        (matTVec (trialCoeff σ Pm st ω x)
          (∑ᶠ z : Fin d → ℤ, trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x)) ≤
        C * capThreshold p n := by
  classical
  obtain ⟨A, hA, hweights⟩ := etaPart_weak_gradient_bounds hd
  refine ⟨2 * A, by positivity, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (etaPart_tsupport_subset hd) hweights))
  intro K α T ⟨hscale, hSupp, hweights⟩ E η Λ dat n σ Pm st ω ν
  dsimp only
  intro hH hD hcont hCoeff
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν.val + 1)
  let c := capThreshold p n
  let ηz := etaPart st S
  let D := dat.deta ν
  let ϕ := trialPhi p dat n σ Pm st ω ν
  obtain ⟨hs, hr, hR, _⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hc : 0 ≤ c := cap_nonneg p n
  have hϕ (z : Fin d → ℤ) := (trial_cap_bounds p dat n σ Pm st ω ν z (hcont z)).1
  filter_upwards [hweights n st S hH hr hR D hD, hCoeff] with x hx hcoeff
  let t := latticeBall (fun i => ⌊x i⌋) ⌈4 * S⌉₊
  have hxx : x ∈ eBall x S := by
    change vecEuclideanNorm (x - x) < S
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hS
  have hballOut (z : Fin d → ℤ) (hz : z ∉ t) :
      x ∉ eBall (latticePoint z) (1.02 * S) :=
    fun hb => hz (lattice_mem_box_of_overlap hs hxx hb)
  have hDOut (z : Fin d → ℤ) (hz : z ∉ t) : D z x = 0 := hx.2.2.1 z (hballOut z hz)
  have hηOut (z : Fin d → ℤ) (hz : z ∉ t) : ηz z x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hballOut z hz (hSupp n st S hH hr hR z hm))
  have hsuppD : Function.support (fun z => ϕ z x • D z x) ⊆ (↑t : Set (Fin d → ℤ)) := by
    intro z hz
    by_contra ht
    exact hz (by
      change ϕ z x • D z x = 0
      rw [hDOut z ht, smul_zero])
  have hsuppW : Function.support (fun z => ηz z x + S * vecEuclideanNorm (D z x)) ⊆
      (↑t : Set (Fin d → ℤ)) := by
    intro z hz
    by_contra ht
    exact hz (by
      change ηz z x + S * vecEuclideanNorm (D z x) = 0
      rw [hDOut z ht, hηOut z ht, vecEuclideanNorm_eq_zero_iff.mpr rfl, mul_zero, add_zero])
  have hsumD : ∑ z ∈ t, S * vecEuclideanNorm (D z x) ≤ A := calc
    _ ≤ ∑ z ∈ t, (ηz z x + S * vecEuclideanNorm (D z x)) :=
      Finset.sum_le_sum fun z _ => le_add_of_nonneg_left (etaPart_nonneg st S z x)
    _ = ∑ᶠ z, (ηz z x + S * vecEuclideanNorm (D z x)) :=
      (finsum_eq_sum_of_support_subset _ hsuppW).symm
    _ ≤ A := hx.2.1
  have hsumNorm (u : Finset (Fin d → ℤ)) :
      vecEuclideanNorm (∑ z ∈ u, ϕ z x • D z x) ≤
        ∑ z ∈ u, vecEuclideanNorm (ϕ z x • D z x) := by
    induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    | insert z u hz ih =>
      rw [Finset.sum_insert hz, Finset.sum_insert hz]
      exact (vecEuclideanNorm_add_le _ _).trans (add_le_add_right ih _)
  have hprod (z : Fin d → ℤ) :
      vecEuclideanNorm (ϕ z x • D z x) ≤ c * vecEuclideanNorm (D z x) := by
    rw [vecEuclideanNorm_smul]
    by_cases hz : x ∈ eBall (latticePoint z) (1.02 * S)
    · apply mul_le_mul_of_nonneg_right (hϕ z x ?_) (vecEuclideanNorm_nonneg _)
      change vecEuclideanNorm (x - latticePoint z) < 2 * S
      exact hz.trans (by linarith only [hS])
    · rw [hx.2.2.1 z hz, vecEuclideanNorm_eq_zero_iff.mpr rfl, mul_zero, mul_zero]
  let v : Vec d := ∑ᶠ z : Fin d → ℤ, ϕ z x • D z x
  have hscaled : S * vecEuclideanNorm v ≤ c * A := by
    have hu : vecEuclideanNorm v ≤ ∑ z ∈ t, c * vecEuclideanNorm (D z x) := by
      unfold v
      rw [finsum_eq_sum_of_support_subset _ hsuppD]
      exact (hsumNorm t).trans (Finset.sum_le_sum fun z _ => hprod z)
    calc
      _ ≤ S * ∑ z ∈ t, c * vecEuclideanNorm (D z x) :=
        mul_le_mul_of_nonneg_left hu hS.le
      _ = c * ∑ z ∈ t, S * vecEuclideanNorm (D z x) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumD hc
  change S * vecEuclideanNorm (matTVec (trialCoeff σ Pm st ω x) v) ≤ 2 * A * c
  by_cases hv : ∃ z, D z x ≠ 0
  · have hb := RoughGradient.vecEuclideanNorm_matVecMul_transpose_le (by norm_num)
      (hcoeff hv) v
    exact (mul_le_mul_of_nonneg_left hb hS.le).trans (by
      calc
        S * (2 * vecEuclideanNorm v) = 2 * (S * vecEuclideanNorm v) := by ring
        _ ≤ 2 * (c * A) := mul_le_mul_of_nonneg_left hscaled (by norm_num)
        _ = _ := by ring)
  · push Not at hv
    have hv' : v = 0 := by
      unfold v
      simp only [hv, smul_zero, finsum_zero]
    rw [hv']
    change S * vecEuclideanNorm (matVecMul (trialCoeff σ Pm st ω x).transpose 0) ≤ _
    rw [show matVecMul (trialCoeff σ Pm st ω x).transpose 0 = 0 from Matrix.mulVec_zero _,
      vecEuclideanNorm_eq_zero_iff.mpr rfl, mul_zero]
    positivity

end IsotropicDrift.Construction

end
