/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Proofs.UpdateOverlap.CollapsingRamp
public import IsotropicDrift.Proofs.UpdateOverlapSup.Norms
public import IsotropicDrift.Proofs.CloseHarmonic.Gradient
public import IsotropicDrift.Proofs.CloseExtension.Extension
public import IsotropicDrift.Proofs.KitMonotone.Order
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.UpdateOverlapSup.Interpolation
import IsotropicDrift.Proofs.UpdateOverlapSup.Restriction
import IsotropicDrift.Proofs.UpdateBounds.EnergyBound
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.Truncation.CoefficientBounds

/-!
# The gradient step: Caccioppoli and `t.gradient`

Section 11: for `B_{8R}(y) ⊆ V` (the paper's `B_ε(y)`, `ε = 8R`), the Caccioppoli
estimate for the collapsing ramp gives
`‖1_{B_{2R}(y) ∖ K^{(1.60)}} ∇u‖_{L²} ≤ C ε^{-1} ‖1_{E} u‖_{L²(B_ε)}` and Theorem `t.gradient`(i) at
`p = 4d` on `B_R(y)` turns this into a bound of `‖1_{ℝ^d ∖ 𝒦_n} ∇u‖_{L̲^{4d}(B_R(y))}` by
`C R^{-1} ‖1_{E} u‖_{L̲²(B_{8R}(y))}`, `E = ℝ^d ∖ H(4)`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- The constants of `t.gradient` and `p.extension`, merged: the standing assumptions for the
merged constants imply those of both. -/
@[expose] noncomputable def ovSupKit (hd : 3 ≤ d) : KitConstants d :=
  KitConstants.merge (t_gradient hd).choose (p_extension hd).choose

theorem ovSupKit_standing_gradient (hd : 3 ≤ d) {p : ConstructionParams d}
    (hp : (ovSupKit hd).Standing p) : (t_gradient hd).choose.Standing p :=
  hp.anti_num (KitConstants.numLE_of_le (KitConstants.le_merge_left _ _))

theorem ovSupKit_standing_extension (hd : 3 ≤ d) {p : ConstructionParams d}
    (hp : (ovSupKit hd).Standing p) : (p_extension hd).choose.Standing p :=
  hp.anti_num (KitConstants.numLE_merge_right _ _)

/-- **The gradient step** (Section 11; see the module docstring). -/
theorem ovSup_gradient_step (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      (ovSupKit hd).Standing p → ∀ (Bs₁ Bs₂ : Set (Label d)),
      IsAdmissiblePairBalls p n Bs₁ Bs₂ →
      ∀ (H : Set (Label d)), IsAdmissibleHierarchy T n H →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ obstacleSet Bs₁ → x ∈ overlapHFour H) →
      ∀ (y : Vec d) (R : ℝ), (3 : ℝ) ^ T.mShifted n ≤ 8 * R →
      ∀ {V : Set (Vec d)}, IsOpen V → eBall y (8 * R) ⊆ V →
      ∀ {A : Vec d → Mat d} {μ M : ℝ}, 0 < μ → IsBoundedCoercive A V μ M →
      (∀ᵐ x ∂volume.restrict V, x ∉ obstacleSet Bs₁ → OpNormLe (A x - 1) (2 * K.cEff)) →
      ∀ u : H1Function V,
      (∀ ψ : H10Function V, ∫ x in V, vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) = 0) →
        VecMemLp (4 * d : ℕ) (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
        vecAvgLpNorm (4 * d : ℕ) (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
          ENNReal.ofReal (C / R) *
            avgLpNorm 2 (eBall y (8 * R)) ((overlapHFour H)ᶜ.indicator u.toFun) := by
  classical
  set κG := (t_gradient hd).choose with hκG
  have hG := (t_gradient hd).choose_spec
  have hκC : 0 < κG.C := zero_lt_one.trans_le κG.one_le_C
  refine ⟨κG.C * Real.sqrt (6 * 4 ^ d), by positivity, ?_⟩
  refine ForHierarchyScales.mono (overlap_cellRamp_energy hd) ?_
  intro K α T hcell E η Λ n p hκ Bs₁ Bs₂ hpair H hH hK₁Z y R hR V hV hball A μ M hμ hA hnear u hsol
  have hm : (0 : ℝ) < 3 ^ T.mShifted n := by positivity
  have hR0 : 0 < R := by linarith only [hm, hR]
  have h8 : 0 < 8 * R := by linarith only [hR0]
  have h2R : 0 < 2 * R := by linarith only [hR0]
  have hV2 : IsOpen (eBall y (2 * R)) := Foundations.HarnackCore.isOpen_eBall y h2R
  have hVR : IsOpen (eBall y R) := Foundations.HarnackCore.isOpen_eBall y hR0
  have hV8 : IsOpen (eBall y (8 * R)) := Foundations.HarnackCore.isOpen_eBall y h8
  have hsub2 : eBall y (2 * R) ⊆ V :=
    (Foundations.HarnackCore.eBall_mono_radius y (by linarith only [hR0])).trans hball
  have hDS := ovSup_isDirichletSolution_of_h1 hV hA u hsol
  have hK₁m : MeasurableSet (obstacleSet Bs₁) := isClosed_closure.measurableSet
  have hZo : IsOpen (overlapHFour H) :=
    isOpen_biUnion fun β _ => isOpen_lt
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have hKm : MeasurableSet (obstacleSet Bs₁ ∩ overlapHFour H) := hK₁m.inter hZo.measurableSet
  have hnearK : ∀ᵐ x ∂volume.restrict V, x ∉ obstacleSet Bs₁ ∩ overlapHFour H →
      OpNormLe (A x - 1) (2 * K.cEff) := by
    filter_upwards [hnear, ae_restrict_of_ae hK₁Z] with x hx hxZ hxK
    exact hx fun hx1 => hxK ⟨hx1, hxZ hx1⟩
  have hcacc := hcell n H hH y (8 * R) hR hV hball hμ hA hDS hKm inter_subset_right
    (δ := 2 * K.cEff) (by linarith only [K.cEff_le]) hnearK
  -- the integrals in the normalized form
  set B₂ := eBall y (2 * R) with hB₂
  set B₈ := eBall y (8 * R) with hB₈
  set Z := overlapHFour H with hZ
  set g₁ := vecIndicator (obstacleSet Bs₁)ᶜ u.grad with hg₁
  set h := Zᶜ.indicator u.toFun with hh
  have hB₂8 : B₂ ⊆ B₈ := Foundations.HarnackCore.eBall_mono_radius y (by linarith only [hR0])
  have hI1 : ∫ x in B₂, vecNormSq (g₁ x) ≤
      384 * ((8 * R) ^ 2)⁻¹ * ∫ x in B₈, h x ^ 2 := by
    rw [hg₁, ovSup_integral_vecIndicator hK₁m.compl, hh,
      ovSup_integral_indicator_sq hZo.measurableSet.compl]
    have e1 : ∫ x in (obstacleSet Bs₁)ᶜ ∩ B₂, vecNormSq (u.grad x) =
        ∫ x in B₂ \ (obstacleSet Bs₁ ∩ Z), vecNormSq (u.grad x) := by
      refine setIntegral_congr_set ?_
      refine eventuallyEqSet_iff.mpr ?_
      filter_upwards [hK₁Z] with x hx
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun h3 => h1 h3.1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h3 => h2 ⟨h3, hx h3⟩, h1⟩
    rw [e1, Set.inter_comm Zᶜ B₈, ← Set.sdiff_eq]
    rw [show 8 * R / 4 = 2 * R by ring] at hcacc
    exact hcacc
  have hV₂pos : volume B₂ ≠ 0 := (Foundations.HarnackCore.volume_eBall_pos y h2R).ne'
  have hV₂t : volume B₂ ≠ ∞ := Foundations.HarnackCore.volume_eBall_ne_top y h2R
  have hV₈t : volume B₈ ≠ ∞ := Foundations.HarnackCore.volume_eBall_ne_top y h8
  have hvol : volume B₈ = ENNReal.ofReal (4 ^ d) * volume B₂ := by
    have := Construction.volume_eBall_scale y y h2R h8
    rw [show (8 * R) / (2 * R) = 4 by field_simp; norm_num] at this
    exact this
  have hg₁L2 : VecMemLp 2 B₂ g₁ := ovSup_vecMemLp_indicator hK₁m.compl
    (fun i => (u.gradMemL2 i).mono_measure (Measure.restrict_mono_set _ hsub2))
  have hhL2 : MemLp h 2 (volume.restrict B₈) :=
    (u.memL2.mono_measure (Measure.restrict_mono_set _ hball)).indicator hZo.measurableSet.compl
  have hv₂ := ovSup_vecAvg_two_sq hV₂t hg₁L2
  have hv₈ := ovSup_avg_two_sq hV₈t hhL2
  have hmain : vecAvgLpNorm 2 B₂ g₁ ≤
      ENNReal.ofReal (Real.sqrt (6 * 4 ^ d) / R) * avgLpNorm 2 B₈ h := by
    refine ovSup_le_of_sq_le ?_
    rw [mul_pow, hv₂, ← ENNReal.ofReal_pow (by positivity), hv₈]
    set I₂ := ∫ x in B₈, h x ^ 2 with hI₂
    have hk : 0 ≤ 384 * ((8 * R) ^ 2)⁻¹ := by positivity
    have he4 : ENNReal.ofReal (4 ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hcancel : ENNReal.ofReal (4 ^ d) * (ENNReal.ofReal (4 ^ d))⁻¹ = 1 :=
      ENNReal.mul_inv_cancel he4 ENNReal.ofReal_ne_top
    have hc2 : (Real.sqrt (6 * 4 ^ d) / R) ^ 2 = 384 * ((8 * R) ^ 2)⁻¹ * 4 ^ d := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    rw [hc2, hvol, ENNReal.mul_inv (Or.inl he4) (Or.inl ENNReal.ofReal_ne_top),
      ENNReal.ofReal_mul hk]
    calc (volume B₂)⁻¹ * ENNReal.ofReal (∫ x in B₂, vecNormSq (g₁ x))
        ≤ (volume B₂)⁻¹ * (ENNReal.ofReal (384 * ((8 * R) ^ 2)⁻¹) * ENNReal.ofReal I₂) := by
          rw [← ENNReal.ofReal_mul hk]
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hI1)
      _ = ENNReal.ofReal (384 * ((8 * R) ^ 2)⁻¹) *
            (ENNReal.ofReal (4 ^ d) * (ENNReal.ofReal (4 ^ d))⁻¹) * (volume B₂)⁻¹ *
              ENNReal.ofReal I₂ := by
          rw [hcancel]; ring
      _ = _ := by ring
  -- `t.gradient`(i) at `p = 4d` on `B_R(y)`
  have hM₂ : volume.restrict B₂ ≤ volume.restrict V := Measure.restrict_mono_set _ hsub2
  let u' : H1Function B₂ := u.restrict hV2 hsub2
  have heq : ∀ ψ : H10Function B₂,
      ∫ x in B₂, vecDot (matVecMul (A x) (u'.grad x) + (fun _ => (0 : Vec d)) x)
        (ψ.grad x) = 0 := by
    intro ψ
    simp only [add_zero]
    exact ovSup_restrict_solution hV hV2 hsub2 u hsol ψ
  have hAm : AEStronglyMeasurable A (volume.restrict B₂) := by
    have h : AEStronglyMeasurable (fun x => (fun i j => A x i j : Fin d → Fin d → ℝ))
        (volume.restrict B₂) :=
      (AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j =>
        (hA.meas i j).aemeasurable).aestronglyMeasurable.mono_measure hM₂
    exact h
  have hNear : NearIdentityOff p B₂ (obstacleSet Bs₁) A := by
    refine ⟨hAm, ⟨M, ae_mono hM₂ hA.bound⟩, ⟨μ, hμ, ?_⟩, ?_⟩
    · filter_upwards [ae_mono hM₂ hA.coercive] with x hx v
      rw [Foundations.Truncation.vecDot_matVecMul_symmPart]
      exact hx v
    · have h := ae_restrict_of_ae_restrict_of_subset (show B₂ \ obstacleSet Bs₁ ⊆ V from
        sdiff_subset.trans hsub2) hnear
      filter_upwards [h, ae_restrict_mem (hV2.measurableSet.diff hK₁m)] with x hx hxm
      exact hx hxm.2
  have hF0 : VecMemLp ((4 * d : ℕ) : ℝ≥0∞) B₂ (fun _ => (0 : Vec d)) := fun i => by
    simp
  obtain ⟨hmem, hbound⟩ := (hG p (ovSupKit_standing_gradient hd hκ) y R hR0 A (fun _ => 0) u'
    heq).1 n Bs₁ Bs₂ hpair hNear ((4 * d : ℕ) : ℝ≥0∞)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hF0
  refine ⟨hmem, hbound.trans ?_⟩
  have hsrc : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) B₂ (sourceSize A (fun _ => (0 : Vec d))) = 0 := by
    have : sourceSize A (fun _ => (0 : Vec d)) = fun _ => 0 := by
      funext x
      simp [sourceSize, vecDot]
    rw [this]
    simp [avgLpNorm]
  rw [hsrc, add_zero]
  calc ENNReal.ofReal κG.C * vecAvgLpNorm 2 B₂ g₁
      ≤ ENNReal.ofReal κG.C *
          (ENNReal.ofReal (Real.sqrt (6 * 4 ^ d) / R) * avgLpNorm 2 B₈ h) :=
        mul_le_mul' le_rfl hmain
    _ = ENNReal.ofReal (κG.C * Real.sqrt (6 * 4 ^ d) / R) * avgLpNorm 2 B₈ h := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hκC.le, mul_div_assoc]

end IsotropicDrift.UpdateOverlap

end
