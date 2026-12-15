/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Foundations.UnitCore.CoefficientExtension
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Proofs.UnitB.HarnackNear
public import IsotropicDrift.Proofs.UnitB.HarnackAnnulus
public import IsotropicDrift.Proofs.UnitB.HarnackOut
import IsotropicDrift.Foundations.UnitCore.RepairScales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The three Harnack inputs of `unit_trace_core`

From Theorem `t.harnack` (Section 4) we prove the three Harnack-type hypotheses
of the internal unit-trace theorem (Section 13): the local Harnack inequality near
every point, with no hierarchy; the Harnack inequality on the annulus balls; and the Harnack
inequality for the extended harmonic functions.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations.UnitCore

variable {d : ℕ}

theorem forHierarchyScales_cEff_le_one :
    ForHierarchyScales d fun K _ _ => K.cEff ≤ 1 := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales
  refine Eventually.of_forall fun γA => ?_
  have hceff : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ 1 :=
    (eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [hceff] with cEff hce
  refine Eventually.of_forall fun rSep => Eventually.of_forall fun cShell =>
    Eventually.of_forall fun cB => Eventually.of_forall fun cCap =>
    Eventually.of_forall fun cDep => Eventually.of_forall fun c0 => ?_
  intro K _ hKce _ _ _ E _ _ _ α _ _
  exact Eventually.of_forall fun m => Eventually.of_forall fun η S _ => hKce ▸ hce

theorem forHierarchyScales_four_lt_rpow :
    ForHierarchyScales d fun K α S => ∀ n, 4 < S.r n ^ (0.20 * K.tau α) := by
  refine forHierarchyScales_of_threshold 0 fun K _ α hα _ => ?_
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1
    (eventually_repair_scales K hα (δ := 1) one_pos (P := fun _ => True)
      (Eventually.of_forall fun _ => trivial))
  exact ⟨m₀, fun S hS n => (hm₀ S.mBase hS S rfl n).2.2.2.2.2.1⟩

theorem HarnackAt.mono_const {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {CH CH' : ℝ} (h : HarnackAt CH S) (hle : CH ≤ CH') : HarnackAt CH' S := by
  intro n H hH x s hs hrad lam hlam hlam1 a b v hmeas hM hell hsharp hb hpos hsol N₁ N₂ hN₁ hN₂
    hN₁b hN₂b
  obtain ⟨lo, hi, hband, hlog⟩ := h n H hH x s hs hrad lam hlam hlam1 a b v hmeas hM hell hsharp
    hb hpos hsol N₁ N₂ hN₁ hN₂ hN₁b hN₂b
  refine ⟨lo, hi, hband.trans (mul_le_mul_of_nonneg_right hle ?_), hlog⟩
  positivity

/-- The three Harnack-type hypotheses of `unit_trace_core`, from `t.harnack`. -/
theorem unitB_harnack_inputs (hd : 3 ≤ d) :
    ∃ CH : ℝ, 0 ≤ CH ∧ ForHierarchyScales d fun K α S =>
    -- (1) the local Harnack inequality near every point (no hierarchy)
    (∀ (W : Set (Vec d)) (a : CoeffField d), AEStronglyMeasurable a (volumeOn W) →
      (∀ x ∈ W, ∃ s b : ℝ, 0 < s ∧ 0 < b ∧ euclideanBall x s ⊆ W ∧
        ∃ k : Mat d, k.transpose = -k ∧
          ∀ᵐ w ∂volumeOn (euclideanBall x s), ∀ ξ,
            vecEuclideanNorm (matVecMul (a w - b • (1 + k)) ξ) ≤
              (K.cEff / 2) * b * vecEuclideanNorm ξ) →
      ∀ F : Vec d → Vec d, (∀ i : Fin d, MemLp (fun x => F x i) (2 * d : ℕ) (volumeOn W)) →
      ∀ x ∈ W, ∃ s C₀ : ℝ, 0 < s ∧ euclideanBall x (2 * s) ⊆ W ∧
        ∀ (v : H1Function (euclideanBall x (2 * s))) (D : Vec d → Vec d),
          (∀ i : Fin d, MemLp (fun w => D w i) (2 * d : ℕ) (volumeOn (euclideanBall x (2 * s)))) →
          (∀ᵐ w ∂volumeOn (euclideanBall x (2 * s)), vecEuclideanNorm (D w) ≤ vecEuclideanNorm (F w)) →
          (∀ᵐ w ∂volumeOn (euclideanBall x (2 * s)), 0 < v w) →
          IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) (euclideanBall x (2 * s))
            v 0 (fun w => v w • D w) →
          ∃ lo hi, hi - lo ≤ C₀ ∧
            ∀ᵐ w ∂volumeOn (euclideanBall x (s / 2)), Real.log (v w) ∈ Icc lo hi) ∧
    -- (2) the Harnack inequality on the annulus balls
    (∀ n : ℕ, ∀ old : Set (Label d), IsAdmissibleHierarchy S n old →
      ∀ (z : Vec d) (R : ℝ) (N J : ℕ) (y : Fin N → Vec d) (ρ : Fin N → ℝ)
        (c : Fin J → Vec d) (t : Fin J → ℝ) (f : Fin N → Fin J),
      0 < R → (∀ i, 0 < ρ i) → (∀ j, 0 < t j) →
      (∀ i, euclideanBall (y i) (S.r n ^ (0.20 * K.tau α) * ρ i) ⊆
        euclideanClosedBall (c (f i)) (t (f i))) →
      (∀ j, euclideanClosedBall (c j) (4 * (cRad d * t j)) ⊆ euclideanClosedBall z R) →
      ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ →
        AEStronglyMeasurable a (volumeOn (euclideanBall z (2 * R))) →
        (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)),
          ∀ ξ, vecEuclideanNorm (matVecMul (a x) ξ) ≤ M * vecEuclideanNorm ξ) →
        (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)),
          ∀ ξ, κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ)) →
        (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)), x ∉ ballUnion 1.60 old → ∀ ξ,
          (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
          vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ) →
      ∀ F : Vec d → Vec d,
        (∀ i : Fin d, MemLp (fun x => F x i) (2 * d : ℕ) (volumeOn (euclideanBall z (2 * R)))) →
      ∀ i, ∀ x ∈ euclideanSphere (y i) (3.5 * ρ i),
        let s := 0.08 * ρ i
        let V := euclideanBall x (2 * s)
        (∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.001 * s) →
        (∀ᵐ w ∂volumeOn (V ∩ ballUnion 2.10 old), F w = 0) →
        s * (avgLpNorm (2 * d : ℕ) V (fun w => vecEuclideanNorm (F w))).toReal ≤ 1 →
        ∀ v : H1Function V, (∀ᵐ w ∂volumeOn V, 0 < v w) →
          IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) V v 0 (fun w => v w • F w) →
          ∃ lo hi, hi - lo ≤ 2 * CH ∧
            ∀ᵐ w ∂volumeOn (euclideanBall x (s / 2)), Real.log (v w) ∈ Icc lo hi) ∧
    -- (3) the Harnack inequality for the extended harmonic functions
    (∀ n : ℕ, ∀ old : Set (Label d), IsAdmissibleHierarchy S n old →
      ∀ (z : Vec d) (R : ℝ), 0 < R →
      ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ →
        AEStronglyMeasurable a (volumeOn (euclideanBall z (2 * R))) →
        (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)),
          ∀ ξ, vecEuclideanNorm (matVecMul (a x) ξ) ≤ M * vecEuclideanNorm ξ) →
        (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)),
          ∀ ξ, κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ)) →
        (∀ᵐ x ∂volumeOn (euclideanBall z (2 * R)), x ∉ ballUnion 1.60 old → ∀ ξ,
          (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
          vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ) →
      ∀ Ω : Set (Vec d), MeasurableSet Ω → Ω ⊆ euclideanBall z (2 * R) →
      ∀ x ∈ euclideanBall z (2 * R), ∀ D : ℝ, 0 < D → D ≤ 4 * R →
        let V := euclideanBall x (0.8 * D)
        let aExt := extendAdjointCoefficient Ω a
        (∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.0004 * D) →
        ∀ v : H1Function V, IsWeakDivergenceFormHarmonicOn aExt V v →
          (∀ᵐ w ∂volumeOn V, 0 < v w) →
          ∃ lo hi, hi - lo ≤ CH ∧
            ∀ᵐ w ∂volumeOn (euclideanBall x (0.2 * D)), Real.log (v w) ∈ Icc lo hi) := by
  obtain ⟨CH, hCH⟩ := harnack_center hd
  refine ⟨max CH 0, le_max_right _ _, ?_⟩
  refine ForHierarchyScales.mono
    ((hCH.and forHierarchyScales_cEff_le_one).and forHierarchyScales_four_lt_rpow) ?_
  rintro K α S ⟨⟨hS, hce⟩, hr4⟩
  have hS' : HarnackAt (max CH 0) S := hS.mono_const (le_max_left _ _)
  exact ⟨harnack_near hS' hce, harnack_ann hS' hr4, harnack_out hS'⟩

end IsotropicDrift.Construction

end
