/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.BallGradient
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.Enlargements
import IsotropicDrift.Foundations.PatchCore.GradientGlobal
import IsotropicDrift.Foundations.PatchCore.GradientPairs
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.Deficit.FieldResponse
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# The gradient of `d_F` on the patch ball

Both estimates of (e.patch.grad), Section 11, in the plain norm, from the explicit
hypothesis `t.gradient` (parts (i) and (ii), at exponent `2d`), the weighted energy estimate of
Section 11 and the floor on `D`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE RoughDrift

variable {d : ℕ}

/-- The vector norm of an indicator is monotone in the set. -/
theorem patch_vecLpNorm_indicator_mono {W T₁ T₂ : Set (Vec d)} (hT₁ : MeasurableSet T₁)
    (h : T₁ ⊆ T₂) (G : Vec d → Vec d) (hG : AEStronglyMeasurable G (volume.restrict W))
    (q : ℝ≥0∞) :
    vecLpNorm q W (vecIndicator T₁ G) ≤ vecLpNorm q W (vecIndicator T₂ G) := by
  classical
  have hn : AEStronglyMeasurable (fun x => vecEuclideanNorm (G x)) (volume.restrict W) :=
    (measurable_vecEuclideanNorm.comp_aemeasurable hG.aemeasurable).aestronglyMeasurable
  have h1 : (fun x => vecEuclideanNorm (vecIndicator T₁ G x)) =
      T₁.indicator (fun x => vecEuclideanNorm (G x)) := by
    funext x
    by_cases hx : x ∈ T₁
    · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
    · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx,
        vecEuclideanNorm_eq_zero_iff.mpr rfl]
  apply eLpNorm_mono_ae (by rw [h1]; exact hn.indicator hT₁)
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
    Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
  by_cases hx : x ∈ T₁
  · simp only [vecIndicator, ite_eq_left hx, ite_eq_left (h hx)]
    exact le_rfl
  · simp only [vecIndicator, ite_eq_right hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact vecEuclideanNorm_nonneg _

/-- The inverse square root of the floor `(2 C₀)⁻¹ r^{-δ}`. -/
theorem patch_inv_sqrt_floor {C₀ r δ : ℝ} (hC₀ : 0 < C₀) (hr : 0 < r) :
    (Real.sqrt ((2 * C₀)⁻¹ * r ^ (-δ)))⁻¹ = Real.sqrt 2 * Real.sqrt C₀ * r ^ (δ / 2) := by
  have hs : Real.sqrt (r ^ (-δ)) = r ^ (-(δ / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have h1 : Real.sqrt ((2 * C₀)⁻¹ * r ^ (-δ)) =
      (Real.sqrt 2 * Real.sqrt C₀)⁻¹ * (r ^ (δ / 2))⁻¹ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_mul (by norm_num), hs,
      Real.rpow_neg hr.le]
  rw [h1, mul_inv, inv_inv, inv_inv]

/-- **The two gradient estimates (e.patch.grad)**, Section 11, for every zero-trace
solution of the patch equation: from `t.gradient` at exponent `2d` (the hypothesis `hG` is the statement
`t_gradient`, Section 8, verbatim). -/
theorem patch_gradient_estimates (hd : 3 ≤ d)
    (hG : ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (y : PDE.Vec d) (R : ℝ),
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
    ∃ (κ : KitConstants d) (C₁ : ℝ), 0 < C₁ ∧ ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam C₀ : ℝ), 1 ≤ C₀ →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      κ.Standing p →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C₀ n H tr D a ρ Dρ h Dh →
      ∀ F : Vec d → Vec d, VecMemLp (2 * d : ℕ) D.carrier F →
      ∀ u : H10Function (eBall D.rootCenter (1.8 * D.rootRadius)),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) u u.grad →
        vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
            (vecIndicator (Vext p H) u.grad) ≤
          ENNReal.ofReal (κ.C * C₁ * Real.sqrt C₀ * S.r n ^ (K.delta1 α / 2)) *
            vecLpNorm (2 * d : ℕ) D.carrier F ∧
        vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
            (vecIndicator (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
              u.grad) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2) * C₁ * Real.sqrt C₀ *
            S.r n ^ (K.delta1 α / 2)) * vecLpNorm (2 * d : ℕ) D.carrier F := by
  classical
  obtain ⟨κ, hBall⟩ := patch_ball_gradient_of_t_gradient hd hG
  obtain ⟨C₁', hC₁', hglob⟩ := patch_gradient_global hd
  refine ⟨κ, Real.sqrt 2 * C₁', by positivity, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hBall (ForHierarchyScales.and
    (hole_roots hd) (ForHierarchyScales.and (patch_enlargement_pairs hd)
      (patch_gradient_admissible_pair hd))))
  intro K α S ⟨hBall, hRoots, hPairs, hFixed⟩ E η Lam C₀ hC₀ n H hH D hD tr htr p hκ a ρ Dρ h Dh hp F hF u hsol
  obtain ⟨⟨β, hβ, -, hr, -⟩, -, -, hDb⟩ := hRoots n H hH D hD
  have hR : 0 < D.rootRadius := by
    rw [hr]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  have hr1 : 1 ≤ S.r n := hierarchy_radius_one_le S n
  have hrpos : 0 < S.r n := lt_of_lt_of_le one_pos hr1
  obtain ⟨-, -, hUV, hVU', hU'⟩ := hPairs E η Lam n H hH D hD tr htr
  obtain ⟨hAdm, hUK, hVext⟩ := hFixed E η Lam n H hH tr htr
  have hDm : MeasurableSet D.carrier := by
    have hu : IsOpen (ballsUnion (obstacleBalls 2.50 (holeList H))) :=
      isOpen_iUnion fun Q => isOpen_iUnion fun _ =>
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const
    obtain ⟨x, _, he⟩ := hD.1
    rw [← he]
    exact hu.connectedComponentIn.measurableSet
  have hBo : IsOpen (eBall D.rootCenter (1.8 * D.rootRadius)) := eBall_isOpen _ _
  obtain ⟨μ, M, hμ, hA⟩ := patch_coeff_transpose_boundedCoercive hp
  let Bs₁ := retainedLabels 1.60 (nominalList H)
  let Bs₂ := retainedLabels 2.05 (nominalList H)
  let Us := dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩
  have hS : MeasurableSet (obstacleSet Bs₁) := isClosed_closure.measurableSet
  have hQ : MeasurableSet (obstacleSet Bs₂) := isClosed_closure.measurableSet
  have hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius) :=
    hDb.trans (eBall_mono_radius _ (by linarith only [hR]))
  have hFI : VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.8 * D.rootRadius))
      (vecIndicator D.carrier F) := by
    intro i
    have he : (fun x => vecIndicator D.carrier F x i) = D.carrier.indicator (fun x => F x i) := by
      funext x
      by_cases hx : x ∈ D.carrier
      · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
      · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx, Pi.zero_apply]
    rw [he]
    exact ((memLp_indicator_iff_restrict hDm).mpr (hF i)).mono_measure Measure.restrict_le_self
  have hfloor : ∀ᵐ y ∂volume.restrict D.carrier, ∀ v : Vec d,
      (2 * C₀)⁻¹ * S.r n ^ (-(K.delta1 α)) * vecNormSq v ≤
        vecDot v (matVecMul (symmPart ((gaugedCoeff a ρ h y).transpose)) v) := by
    filter_upwards [hp.2.2.2.2.2.2.2.2.2.1] with y hy v
    rw [IsotropicDrift.Foundations.symmPart_transpose_eq]
    exact hy v
  have hnear : ∀ᵐ y ∂volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius) \ obstacleSet Bs₁),
      OpNormLe ((gaugedCoeff a ρ h y).transpose - 1) (1 / 8) := by
    have hMeas : volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius) \ obstacleSet Bs₁) ≤
        volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius) \ ballsSet Us) :=
      Measure.restrict_mono_set _ (sdiff_subset_sdiff_right hUK)
    filter_upwards [ae_mono hMeas hp.2.2.2.2.2.2.2.2.2.2] with y hy
    have hδ : 0 ≤ 2 * K.cEff := mul_nonneg (by norm_num) K.cEff_pos.le
    have ht := RoughGradient.vecEuclideanNorm_matVecMul_transpose_le hδ hy
    intro v
    have := ht v
    simp only [Matrix.transpose_sub, Matrix.transpose_one] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg v))
    linarith only [K.cEff_le]
  have hlam : 0 < (2 * C₀)⁻¹ * S.r n ^ (-(K.delta1 α)) :=
    mul_pos (inv_pos.mpr (by linarith only [hC₀])) (Real.rpow_pos_of_pos hrpos _)
  have hC₀' : 0 < C₀ := by linarith only [hC₀]
  have hgrad := hBall E η Lam C₀ n H hH D hD tr htr hκ a ρ Dρ h Dh hp (vecIndicator D.carrier F) u hsol
  have hinv := patch_inv_sqrt_floor (δ := K.delta1 α) hC₀' hrpos
  have hgm : AEStronglyMeasurable u.grad
      (volume.restrict (eBall D.rootCenter (1.65 * D.rootRadius))) := by
    have hg : MemVectorL2On (eBall D.rootCenter (1.8 * D.rootRadius)) u.grad :=
      u.toH1Function.gradMemL2
    exact ((aemeasurable_pi_iff.mpr fun i => (hg i).aemeasurable).aestronglyMeasurable).mono_measure
      (Measure.restrict_mono_set _ (eBall_mono_radius _ (by linarith only [hR])))
  have hW : ∀ (y : Vec d) (r : ℝ), 0 < r →
      eBall y (2 * r) ⊆ eBall D.rootCenter (1.8 * D.rootRadius) →
      VecMemLp (2 * d : ℕ) (eBall y (2 * r)) (vecIndicator D.carrier F) := fun y r _ hW i =>
    (hFI i).mono_measure (Measure.restrict_mono_set _ hW)
  have h1 := hglob D.rootCenter D.rootRadius hR _ μ M ((2 * C₀)⁻¹ * S.r n ^ (-(K.delta1 α)))
    D.carrier (obstacleSet Bs₁) (obstacleSet Bs₂) (ENNReal.ofReal κ.C) F u hDm hS hQ hDb hμ hA
    hlam hfloor hnear hF hsol
    (fun y r hr hWB => (hgrad y r hr hWB (hW y r hr hWB)).1.2)
  have h2 := hglob D.rootCenter D.rootRadius hR _ μ M ((2 * C₀)⁻¹ * S.r n ^ (-(K.delta1 α)))
    D.carrier (ballsSet Us) (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))
    (ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2))) F u hDm
    (isOpen_biUnion fun _ _ => eBall_isOpen _ _).measurableSet
    (isOpen_biUnion fun _ _ => eBall_isOpen _ _).measurableSet hDb hμ hA hlam hfloor
    (by
      have hMeas : volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius) \ ballsSet Us) ≤
          volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius) \ ballsSet Us) := le_rfl
      filter_upwards [ae_mono hMeas hp.2.2.2.2.2.2.2.2.2.2] with y hy
      have hδ : 0 ≤ 2 * K.cEff := mul_nonneg (by norm_num) K.cEff_pos.le
      have ht := RoughGradient.vecEuclideanNorm_matVecMul_transpose_le hδ hy
      intro v
      have := ht v
      simp only [Matrix.transpose_sub, Matrix.transpose_one] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg v))
      linarith only [K.cEff_le])
    hF hsol
    (fun y r hr hWB => (hgrad y r hr hWB (hW y r hr hWB)).2.2)
  refine ⟨?_, ?_⟩
  · refine (patch_vecLpNorm_indicator_mono (W := eBall D.rootCenter (1.65 * D.rootRadius))
      (isClosed_closure.isOpen_compl.measurableSet) hVext _ hgm _).trans (h1.trans ?_)
    rw [hinv, mul_assoc]
    apply le_of_eq
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  · refine h2.trans ?_
    rw [hinv]
    apply le_of_eq
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
