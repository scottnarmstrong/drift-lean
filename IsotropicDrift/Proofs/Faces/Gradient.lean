/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.FacesCore.Core
import IsotropicDrift.Foundations.FacesCore.Energy
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Faces.GradientBridge
import IsotropicDrift.Proofs.Faces.Minimizer
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.Holes.ReflectedObstacle
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Provider.CoarseGrainedMatrixSpec
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-! # The face gradient estimate conditional on the ball gradient theorem -/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.FacesCore

variable {d : ℕ}

private theorem face_exponent (d : ℕ) : ((4 * d : ℕ) : ℝ≥0∞) = 4 * (d : ℝ≥0∞) := by
  norm_cast

private theorem vecAvgLpNorm_indicator (r : ℝ≥0∞) (O K : Set (Vec d)) (f : Vec d → Vec d) :
    vecAvgLpNorm r O (vecIndicator K f) =
      eLpMeanNormOn O r (K.indicator fun x => vecEuclideanNorm (f x)) := by
  rw [vecAvgLpNorm, PoincareForms.avgLpNorm_eq_eLpMeanNormOn]
  congr 1
  funext x
  by_cases hx : x ∈ K
  · simp only [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
  · simp only [vecIndicator, ite_eq_right hx, indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]

private theorem face_obstacle_nested {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)} {A t₁ t₂ : ℝ} {L : Set (LBall d)}
    (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (ht₁ : 1.05 ≤ t₁) (hgap : 1 / 50 ≤ (t₂ - t₁) / (2 * t₁))
    (hsmall : gHole S < 1 / 1000000)
    (hupper : fixedObstacle t₁ L ⊆ listUnion ((1 + 10 * Real.sqrt (gHole S)) * t₁) L)
    (hlower : listUnion t₂ L ⊆ fixedObstacle t₂ L) :
    closure (fixedObstacle t₁ L) ⊆ closure (fixedObstacle t₂ L) := by
  have hp : 0 < t₁ := (by norm_num : (0 : ℝ) < 1.05).trans_le ht₁
  have hs : Real.sqrt (gHole S) ≤ 1 / 1000 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    exact hsmall.le.trans (by norm_num)
  have ht := (le_div_iff₀ (by positivity : 0 < 2 * t₁)).mp hgap
  have hm : (1 + 10 * Real.sqrt (gHole S)) * t₁ ≤ t₂ := by
    refine (mul_le_mul_of_nonneg_right (show 1 + 10 * Real.sqrt (gHole S) ≤ 1.01 by
      linarith only [hs]) hp.le).trans ?_
    linarith only [ht, hp]
  have hUnion : listUnion ((1 + 10 * Real.sqrt (gHole S)) * t₁) L ⊆ listUnion t₂ L := by
    apply iUnion₂_mono
    intro b hb x hx
    have hbr : 0 ≤ b.radius := (hH.1.1 b.label (hL.2 b hb).1).1.le.trans (hL.2 b hb).2.1
    exact hx.trans_le (mul_le_mul_of_nonneg_right hm hbr)
  exact closure_mono (hupper.trans (hUnion.trans hlower))

/-- **`p.faces`(ii)**, higher integrability (Section 8): under the label count, the potentials
`u, v` of the minimizer of `l.cg`(a) (Section 6) satisfy
`‖1_{Q∖K₂}(∇u, ∇v)‖_{L̲^{4d}(Q)} ≤ C|P|`.

The ball estimate `t.gradient` is an explicit input. -/
theorem faces_gradient_of_gradient_estimate (hd : 3 ≤ d)
    (hGradient : ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (y : PDE.Vec d) (R : ℝ),
      0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
        (u : PDE.H1Function (eBall y (2 * R))),
        (∀ ψ : PDE.H10Function (eBall y (2 * R)),
          ∫ x in eBall y (2 * R), PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x) = 0) →
        (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
          NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
          ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
            VecMemLp q (eBall y (2 * R)) F →
            VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
            vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
              ENNReal.ofReal κ.C *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                  avgLpNorm q (eBall y (2 * R)) (sourceSize a F))) ∧
        (∀ (n : ℕ) (Us Vs : Set (Label d)), IsIncreasingPairBalls p n Us Vs →
          NearIdentityOff p (eBall y (2 * R)) (ballsSet Us) a →
          VecMemLp (2 * d : ℕ) (eBall y (2 * R)) F →
          VecMemLp (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ∧
          vecAvgLpNorm (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2)) *
              (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (ballsSet Us)ᶜ u.grad) +
                avgLpNorm (2 * d : ℕ) (eBall y (2 * R)) (sourceSize a F)))) :
    ∃ C : ℝ, ForFacePairs d fun _ _ S Q IQ _ K₂ a => LabelCountFive S IQ →
      ∀ (p q : PDE.Vec d) (A : Mat2 d), IsCoarseGrainedMatrix Q a A →
      ∀ (φ : PDE.H10Function Q) (g : PDE.Vec d → PDE.Vec d), IsSolZero Q g →
      cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) =
        1 / 2 * dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) →
      ∀ u v : PDE.H1Function Q,
      (∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x) →
      (∀ᵐ x ∂volume.restrict Q, q + g x =
        PDE.matVecMul (a x) (u.grad x) - PDE.matVecMul (a x).transpose (v.grad x)) →
      VecMemLp (4 * d : ℕ) (Q \ K₂) u.grad ∧
      VecMemLp (4 * d : ℕ) (Q \ K₂) v.grad ∧
      avgLpNorm (4 * d : ℕ) Q ((Q \ K₂).indicator fun x =>
          Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x))) ≤
        ENNReal.ofReal (C * Real.sqrt (PDE.vecNormSq p + PDE.vecNormSq q)) := by
  classical
  obtain ⟨κ, hgrad⟩ := hGradient
  have hcast := face_exponent d
  have hCore := faces_core d hd (fixed_sandwich hd) (closure_obstacle hd) (by
    refine ⟨κ.C, zero_lt_one.trans_le κ.one_le_C, ?_⟩
    apply (face_kit_standing hd κ).mono
    intro K α S hstanding n H hH A hA hA' L hL t₁ t₂ ht₁ ht₁₂ ht₂ hgap
    dsimp only
    intro _ z r hr
    rw [← HarnackCore.eBall_eq_euclideanBall z (by positivity : 0 < 2 * r),
      ← HarnackCore.eBall_eq_euclideanBall z hr]
    intro a u F ha hweak hF
    let E : ExtraConstants d := ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl⟩
    let params : ConstructionParams d := ⟨K, E, α, S, 1, 1⟩
    let O := eBall z (2 * r)
    have hF' : VecMemLp (4 * d : ℕ) O F := by
      rw [hcast]
      exact gradMemLpOn_iff_memLp_toHilbertVecField.mpr hF
    have hF₂ : VecMemLp 2 O F := by
      let : IsFiniteMeasure (volume.restrict O) := isFiniteMeasure_restrict.mpr
        (by simpa only [O, HarnackCore.eBall_eq_euclideanBall z (by positivity : 0 < 2 * r)] using
          (PoincareForms.volume_euclideanBall_lt_top' z (r := 2 * r) (by positivity)).ne)
      intro i
      exact (hF' i).mono_exponent
        (by exact_mod_cast (show 2 ≤ 4 * d by omega))
    have hWeak₀ := face_h10_of_weakTest ha u hF₂ hweak
    have hPair : IsAdmissiblePairBalls params n (retainedLabels t₁ L) (retainedLabels t₂ L) :=
      ⟨H, hH, A, t₁, t₂, L, hA', hA, hL, ht₁, ht₁₂, ht₂, hgap, rfl, rfl⟩
    have hNear : NearIdentityOff params O (obstacleSet (retainedLabels t₁ L)) a := by
      rw [obstacleSet_retainedLabels]
      exact ha
    have hq : ((4 * d : ℕ) : ℝ≥0∞) ∈
        ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞) :=
      Or.inr rfl
    have hEst := ((hgrad params (hstanding E 1 1) z r hr a F u hWeak₀).1
      n _ _ hPair hNear _ hq hF').2
    rw [vecAvgLpNorm_indicator, vecAvgLpNorm_indicator, obstacleSet_retainedLabels,
      obstacleSet_retainedLabels, PoincareForms.avgLpNorm_eq_eLpMeanNormOn, hcast] at hEst
    have hsrc : eLpMeanNormOn O (4 * (d : ℝ≥0∞)) (sourceSize a F) =
        eLpMeanNormOn O (4 * (d : ℝ≥0∞))
          (fun x => vecEuclideanNorm (matVecMul (ellipticNormalizer (a x)) (F x))) :=
      eLpMeanNormOn_congr_ae (Measure.ae_smul_measure (face_sourceSize_eq_normalizer ha F) _)
    rwa [hsrc] at hEst)
  obtain ⟨C, _, hCore⟩ := hCore
  refine ⟨C, ?_⟩
  have hFixed := fixed_sandwich hd
  unfold ForFixedLists at hFixed
  have hSmall := holeScale_small (d := d) (e := 1 / 1000000) (by norm_num)
  apply (hCore.and (hFixed.and hSmall)).mono
  intro K α S ⟨hcore, hfixed, hsmall, _⟩ n H hH y h hh IQ hIH hdet ρ hρ t₁ t₂ ht₁ ht₁₂ ht₂ hgap
    a ha hcount p q A hA φ g hg he u v h₁ h₂
  let Q := cube y h
  let L := faceObstacleList IQ ρ
  let K₁ := closure (fixedObstacle t₁ L)
  let K₂ := closure (fixedObstacle t₂ L)
  have hRes : IsRescaledList IQ (2 * cRad d) L := isRescaledList_faceObstacleList hH hIH hρ
  have hResH : IsRescaledList H (2 * cRad d) L :=
    ⟨hRes.1, fun b hb => ⟨hIH (hRes.2 b hb).1, (hRes.2 b hb).2⟩⟩
  have hcRad : 1 ≤ 2 * cRad d := by
    unfold cRad
    have hp : 0 ≤ (12 : ℝ) ^ d := by positivity
    linarith only [hp]
  have hcAttach : 2 * cRad d ≤ 2 * cAttach d := by
    have hc := cRad_lt_mAttach_pow_lt_cAttach hd
    exact mul_le_mul_of_nonneg_left (hc.1.trans hc.2).le (by norm_num)
  have hfix := hfixed n H hH _ hcRad hcAttach L hResH
  have hK₁₂ : K₁ ⊆ K₂ := face_obstacle_nested hH hResH ht₁ hgap hsmall
    (hfix t₁ ht₁ (ht₁₂.le.trans ht₂)).2 (hfix t₂ (ht₁.trans ht₁₂.le) ht₂).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cg, _, hm⟩ :=
    hcore n H hH y h hh IQ hIH hdet ρ hρ t₁ t₂ ht₁ ht₁₂ ht₂ hgap hK₁₂ a ha p q
  obtain ⟨φ', g', hg', he', u', v', h₁', h₂', hB⟩ := hm hcount
  have hAeq := (Provider.coarseGrainedMatrix_spec cg).2 A hA
  rw [← hAeq] at he'
  let hQ := PoincareForms.isOpenBoundedConvexDomain_cube y h
  have hne : Q.Nonempty := ⟨y, PoincareForms.center_mem_cube y hh⟩
  obtain ⟨μ, M, hell⟩ := (isCGData_iff_exists_ellipticOn.mp cg).2.2
  have hEq := face_minimizer_gradients_ae_eq hQ hne hell hA p q φ φ' hg
    ((isSolZero_iff_isSolenoidalZero g').mpr hg') he he'.symm u v u' v' h₁ h₂ h₁' h₂'
  have hind :
      ((Q \ K₂).indicator fun x => Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x))) =ᵐ[volumeOn Q]
      (K₂ᶜ.indicator fun x => Real.sqrt (vecNormSq (u'.grad x) + vecNormSq (v'.grad x))) := by
    filter_upwards [hEq, ae_restrict_mem hQ.measurableSet] with x hx hxQ
    by_cases hxK : x ∈ K₂
    · have hnot : x ∉ Q \ K₂ := fun hmem => hmem.2 hxK
      rw [indicator_of_notMem hnot, indicator_of_notMem (notMem_compl_iff.mpr hxK)]
    · simp only [indicator_of_mem (show x ∈ Q \ K₂ from ⟨hxQ, hxK⟩),
        indicator_of_mem (show x ∈ K₂ᶜ from hxK), hx.1, hx.2]
  have hfinal : avgLpNorm (4 * d : ℕ) Q ((Q \ K₂).indicator fun x =>
      Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x))) ≤
        ENNReal.ofReal (C * Real.sqrt (vecNormSq p + vecNormSq q)) := by
    rw [PoincareForms.avgLpNorm_eq_eLpMeanNormOn, hcast,
      eLpMeanNormOn_congr_ae (Measure.ae_smul_measure hind _)]
    exact hB
  have hmem := face_gradient_memLp hQ.measurableSet isClosed_closure.measurableSet
    (PoincareForms.volume_cube_lt_top y hh).ne (hfinal.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hmem.1, hmem.2, hfinal⟩

end IsotropicDrift.Construction

end

