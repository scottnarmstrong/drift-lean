/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.ContrLocality.Covariance
import IsotropicDrift.Proofs.ContrLocality.HoleLocality
import IsotropicDrift.Proofs.ContrLocality.PendingMeasurable
import IsotropicDrift.Proofs.ContrLocality.TileMatrix
import IsotropicDrift.Proofs.ContractionStep.Deviation
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Proofs.ContractionStep.TestLocal
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Locality and covariance of the contraction test

`p.contraction.step`, Step 1 and the locality and covariance of `Contr_n(z)`
(Section 10): under the induction hypothesis the event
`Contr_n(z)` is `F_{m_n}(z + 5 r_{n+1} □₀)`-measurable and the family is covariant.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- For a large base scale the nominal label radii, even after dilation by `R_sep`, are at
most `r_n` (Section 10). -/
private theorem eventually_label_width :
    ForHierarchyScales d fun K _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ β ∈ H,
        K.rSep * β.radius ≤ S.r n ∧ β.radius ≤ S.r n := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  have hτ := hierarchy_tau_pos (K := K) hα
  have hpow : Tendsto (fun m : ℕ => (3 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hdecay : Tendsto (fun m : ℕ => ((3 : ℝ) ^ m) ^ (-(K.tau α / 4))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos hτ (by norm_num))).comp hpow
  have hcr : (1 : ℝ) ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hε : 0 < (max K.rSep 1)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le (le_max_right _ _))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hdecay.eventually (eventually_lt_nhds hε))
  refine ⟨m₀, fun S hS n H hH β hβ => ?_⟩
  have hbase : (3 : ℝ) ^ S.mBase ≤ S.r 0 := by
    unfold ScaleParameters.r ScaleParameters.m
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [mShifted_eq_exponent]
    exact (Scales.exponent_strictMono hτ (Nat.zero_lt_of_lt S.one_le_mBase)).monotone
      (Nat.zero_le _)
  have hγ : gammaStar S ≤ (max K.rSep 1)⁻¹ := by
    rw [gammaStar, neg_div]
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hbase
      (by linarith only [hτ])).trans (hm₀ _ hS).le
  have hpos := (hH.1.1 β hβ).1
  have hr : 0 < S.r n := stage_radius_pos S n
  have h1 : β.radius ≤ gammaStar S * S.r n :=
    (le_mul_of_one_le_left hpos.le hcr).trans ((label_radius_le_stage_mul S hH hβ).trans
      (mul_le_mul_of_nonneg_left ((stage_radius_strictMono S).monotone (hH.1.1 β hβ).2.2)
        (gammaStar_pos S).le))
  have h2 : max K.rSep 1 * β.radius ≤ S.r n := by
    have hM : 0 < max K.rSep 1 := zero_lt_one.trans_le (le_max_right _ _)
    have h := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hγ hr.le)) hM.le
    rwa [mul_inv_cancel_left₀ hM.ne'] at h
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le).trans h2,
    (le_mul_of_one_le_left hpos.le (le_max_right _ _)).trans h2⟩

/-- For a large base scale a contraction tile enlarged by `60 r_n` is smaller than the
parent side. -/
private theorem eventually_contr_gap :
    ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ),
      contrSide ⟨K, E, α, S, η, Lam⟩ n + 60 * S.r n ≤ S.r (n + 1) := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  obtain ⟨M, hM⟩ := eventually_contr_window_margins K hα
  exact ⟨M, fun S hS E η Lam n => (hM ⟨K, E, α, S, η, Lam⟩ rfl rfl hS n).2.2.1⟩

/-- A scale statement and the contrast bound give a statement under the construction
prefix. -/
private theorem forConstructionsK_of_scales
    {Q : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForHierarchyScales d Q)
    (Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] → Measure Ω →
      (Ω → Realization d) → Prop)
    (hΨ : ∀ (p : ConstructionParams d), Q p.K p.α p.S → 1 ≤ p.Lam →
      ∀ (kit : Kit d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        (X : Ω → Realization d), Ψ p kit P X) :
    ForConstructionsK Ψ := by
  intro κ
  unfold ForHierarchyScales EventuallyDim EventuallyScales at h
  unfold EventuallyDim EventuallyScales
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  filter_upwards [h] with m h
  filter_upwards [h] with η h
  intro S hS Lam hLam _ Ω _ P _ a bs _ _ _ _ _ kit _
  exact hΨ ⟨K, E, α, S, η, Lam⟩ (h S hS) hLam kit P (realize a bs)

/-- Locality and covariance of the contraction test, the first two clauses of the
contraction-test statement (Section 10). -/
theorem contrTest_measurable_covariant (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ z, MeasurableSet[realSigmaOn p.Lam (p.S.m n)
            (cube (latticePoint z) (5 * p.S.r (n + 1)))]
          {ω : RealSpace d p.Lam | contrTest p run n (good p kit run n) z ω.1}) ∧
      IsCovariantEvents (fun z => contrTest p run n (good p kit run n) z) := by
  have hscales := ForHierarchyScales.and (eventually_label_width (d := d))
    (ForHierarchyScales.and (eventually_contr_gap (d := d))
      (ForHierarchyScales.and (pendingMaterial_local hd)
        (measurableSet_mem_pendingMaterial.{0} hd)))
  refine forConstructionsK_of_scales hscales _ ?_
  intro p ⟨hwidth, hgap, hlocal, hpend⟩ hLam kit Ω _ P X run n hRun hInd _
  refine ⟨fun z => ?_, isCovariantEvents_contrTest hRun hInd⟩
  have hgapn : contrSide p n + 60 * p.S.r n ≤ p.S.r (n + 1) :=
    hgap p.E p.η p.Lam n
  have hr : 0 < p.S.r n := stage_radius_pos p.S n
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  have hData (x : PDE.Vec d) (ω : RealSpace d p.Lam) :=
    isCGData_cubeCoeff_of_induction hRun hInd hLam ω.property x (contrSide p n)
  refine measurableSet_contrTest_of_tile_matrices hRun hInd z hgapn
    (fun _ _ _ _ ω => hData _ ω) fun y hy j hj => ?_
  have hm := measurable_tileMatrix hRun hInd hLam (hwidth n) (hlocal n)
    (fun H Q => hpend n H Q) (latticePoint y + contrSide p n • latticePoint j) hH (hData _)
  have h15 : 15 * p.S.r n ≤ contrSide p n / 2 + 30 * p.S.r n := by
    linarith only [hr, hH]
  have hsub : thicken (15 * p.S.r n)
      (cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)) ⊆
        cube (latticePoint z) (5 * p.S.r (n + 1)) := by
    refine Subset.trans ?_ (contr_tile_window_subset_test_window p n z y hy hgapn j hj)
    rintro u (hu | ⟨v, hv, huv⟩)
    · exact Or.inl hu
    · exact Or.inr ⟨v, hv, huv.trans_le h15⟩
  exact hm.mono (realSigmaOn_mono_region hsub) le_rfl

end IsotropicDrift.Construction

end
