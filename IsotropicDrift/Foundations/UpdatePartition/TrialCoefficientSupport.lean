/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Ambient.CoefficientField

/-!
# The trial coefficient on the partition gradients

The H3 bounds in Section 3 and the contrast regime of the paper
give the coefficient estimate off the removed set in Section 11.
The removed set lies in the holes (Section 7). Their root-ball
descriptions (Section 7) put them within the regions on which the
partition weights are constant (Section 11).
-/

public section

open Set Filter MeasureTheory
open scoped Matrix

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem gauged_opNorm_le_two (hd : 0 < d) {K : DimensionalConstants d} {Λ ρ : ℝ}
    {a h : Mat d} {n : ℕ}
    (hΛ : Λ ≤ 1 + K.c0) (ha : IsEllipticMatrix 1 Λ a) (hρ : 0 < ρ)
    (hh : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul h ξ) ≤
      (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |ρ - 1|) * vecEuclideanNorm ξ) :
    OpNormLe (ρ • a - h) 2 := by
  let c := K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |ρ - 1|
  let i : Fin d := ⟨0, hd⟩
  have hc : 0 ≤ c := by
    have H := (vecEuclideanNorm_nonneg _).trans (hh (basisVec i))
    rwa [vecEuclideanNorm_basisVec, mul_one] at H
  have hsize : K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) ≤ K.cEff / 2 :=
    mul_le_of_le_one_right (by positivity [K.cEff_pos]) (sub_le_self _ (by positivity))
  have hρ' : ρ ≤ 17 / 16 := by
    have H := le_abs_self (ρ - 1)
    dsimp only [c] at hc
    linarith only [H, hc, hsize, K.cEff_le]
  have hc' : c ≤ 1 / 16 := by
    dsimp only [c]
    linarith only [hsize, K.cEff_le, abs_nonneg (ρ - 1)]
  have hΛ' : Λ ≤ 17 / 16 := by linarith only [hΛ, K.c0_le]
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans ha.2.1
  intro ξ
  have hnorm := vecEuclideanNorm_nonneg ξ
  have haξ : vecEuclideanNorm (matVecMul a ξ) ≤ Λ * vecEuclideanNorm ξ := by
    have hh := vecNormSq_matVecMul_le_of_isEllipticMatrix ha ξ
    rw [← vecEuclideanNorm_sq, ← vecEuclideanNorm_sq, ← mul_pow] at hh
    exact le_of_sq_le_sq hh (mul_nonneg hΛ0 hnorm)
  have he : matVecMul (ρ • a - h) ξ = ρ • matVecMul a ξ + -matVecMul h ξ := by
    change (ρ • a - h) *ᵥ ξ = _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_add_neg]
    rfl
  rw [he]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_smul, abs_of_pos hρ, vecEuclideanNorm_neg]
  calc
    _ ≤ ρ * (Λ * vecEuclideanNorm ξ) + c * vecEuclideanNorm ξ :=
      add_le_add (mul_le_mul_of_nonneg_left haξ hρ.le) (hh ξ)
    _ = (ρ * Λ + c) * vecEuclideanNorm ξ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((add_le_add (mul_le_mul hρ' hΛ' hΛ0 (by norm_num)) hc').trans (by norm_num)) hnorm

/-- On the nonzero set of an arbitrary representative of a weak partition
gradient, the trial coefficient obeys the bound of Section 11 a.e.
The H3 hypotheses are those at Section 3. The removed-set
inclusion is from Section 7. -/
theorem trialCoeff_opNorm_le_on_partition_gradients (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T =>
    ∀ (E : ExtraConstants d) (η Λ : ℝ) (dat : UpdateData d) (n : ℕ)
      (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
      (ν : Fin (nSub d)),
    let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
    let S := substepScale p n (ν.val + 1)
    IsAdmissibleHierarchy T n st.labels →
    removedSet p n st.labels ⊆ holeUnion p st →
    1 ≤ Λ → Λ ≤ 1 + K.c0 → InRealizationSpace Λ ω →
    |σ - 1| ≤ 2 * K.cEff →
    (∀ x, 0 < st.fields.rho x) →
    (∀ᵐ x ∂volume, x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) * vecEuclideanNorm ξ) →
    (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta ν z) ∧
      HasWeakGradientOn univ (etaPart st S z) (dat.deta ν z)) →
    ∀ᵐ x ∂volume, (∃ z, dat.deta ν z x ≠ 0) → OpNormLe (trialCoeff σ Pm st ω x) 2 := by
  obtain ⟨_, _, hweights⟩ := etaPart_weak_gradient_bounds hd
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (hole_roots hd) hweights))
  intro K α T ⟨hscale, hRoots, hweights⟩ E η Λ dat n σ Pm st ω ν
  dsimp only
  intro hH hRemoved hΛ₁ hΛ hω hσ hρ hh hdeta
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν.val + 1)
  obtain ⟨_, hr, hR, _⟩ := hscale E η Λ n st hH ν
  filter_upwards [hω.2.1, hh, hweights n st S hH hr hR (dat.deta ν) hdeta] with x ha hhx hx
  rintro ⟨z, hz⟩
  have hxU : x ∉ removedSet p n st.labels := by
    intro hxU
    obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp (hRemoved hxU)
    obtain ⟨⟨β, hβ, hc, hrad, _⟩, _, _, hcarrier⟩ := hRoots n st.labels hH D hD
    have hball := hcarrier hxD
    rw [hc, hrad] at hball
    have hpos : 0 < cRad d * β.radius := mul_pos (by unfold cRad; positivity) (hH.1.1 β hβ).1
    have hmem : x ∈ eBall β.center (4 * (cRad d * β.radius)) :=
      hball.trans (show (1.01 : ℝ) * (3 * (cRad d * β.radius)) < 4 * (cRad d * β.radius) by
        linarith only [hpos])
    exact hz (hx.2.2.2 β hβ hmem z)
  classical
  by_cases hm : x ∈ Pm
  · rw [trialCoeff, ite_eq_left hm]
    intro ξ
    change vecEuclideanNorm ((σ • (1 : Mat d)) *ᵥ ξ) ≤ _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, vecEuclideanNorm_smul]
    have hs : |σ| ≤ 2 := by
      have hh := abs_add_le (σ - 1) (1 : ℝ)
      rw [sub_add_cancel, abs_one] at hh
      linarith only [hh, hσ, K.cEff_le]
    exact mul_le_mul_of_nonneg_right hs (vecEuclideanNorm_nonneg _)
  · rw [trialCoeff, ite_eq_right hm, State.coeff, gaugedCoeff]
    have ha' : IsEllipticMatrix 1 Λ (ω.a x) := by
      refine ⟨zero_lt_one, hΛ₁, fun ξ => ?_, fun ξ => (ha ξ).2⟩
      rw [one_mul]
      exact (ha ξ).1
    exact gauged_opNorm_le_two (by omega) hΛ ha' (hρ x) (hhx hxU)

end IsotropicDrift.Construction

end
