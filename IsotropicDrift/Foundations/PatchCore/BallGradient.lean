/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.Enlargements
import IsotropicDrift.Foundations.PatchCore.GradientPairs
import IsotropicDrift.Foundations.PatchCore.Restriction
import IsotropicDrift.Foundations.Deficit.FieldResponse
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Off-obstacle estimates on the covering balls

The two applications of t.gradient at Section 11 take place
at exponent two times the dimension. The input is the exact statement
of t.gradient (Section 8).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE RoughDrift

variable {d : ℕ}

/-- The two normalized gradient estimates on a ball whose double lies
in the patch ball, with the obstacle pairs of Section 11. -/
theorem patch_ball_gradient_of_t_gradient (hd : 3 ≤ d)
    (hGradient :
    ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (y : PDE.Vec d) (R : ℝ),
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
    ∃ κ : KitConstants d, ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam C : ℝ) (n : ℕ) (H : Set (Label d)),
        IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      κ.Standing p →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let B := eBall D.rootCenter (1.8 * D.rootRadius)
      let A := fun x => (gaugedCoeff a ρ h x).transpose
      let Us := dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩
      let Vs := dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩
      let K₁ := obstacleSet (retainedLabels 1.60 (nominalList H))
      let K₂ := obstacleSet (retainedLabels 2.05 (nominalList H))
      ∀ (F : Vec d → Vec d) (u : H10Function B),
        IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u u.grad →
      ∀ (y : Vec d) (r : ℝ), 0 < r →
        let W := eBall y (2 * r)
        let W₁ := eBall y r
        W ⊆ B → VecMemLp (2 * d : ℕ) W F →
        (VecMemLp (2 * d : ℕ) W₁ (vecIndicator K₂ᶜ u.grad) ∧
          vecAvgLpNorm (2 * d : ℕ) W₁ (vecIndicator K₂ᶜ u.grad) ≤
            ENNReal.ofReal κ.C * (vecAvgLpNorm 2 W (vecIndicator K₁ᶜ u.grad) +
              avgLpNorm (2 * d : ℕ) W (sourceSize A F))) ∧
        (VecMemLp (2 * d : ℕ) W₁ (vecIndicator (ballsSet Vs)ᶜ u.grad) ∧
          vecAvgLpNorm (2 * d : ℕ) W₁ (vecIndicator (ballsSet Vs)ᶜ u.grad) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2)) *
              (vecAvgLpNorm 2 W (vecIndicator (ballsSet Us)ᶜ u.grad) +
                avgLpNorm (2 * d : ℕ) W (sourceSize A F))) := by
  obtain ⟨κ, hG⟩ := hGradient
  refine ⟨κ, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (patch_enlargement_pairs hd)
    (patch_gradient_admissible_pair hd))
  intro K α S ⟨hPair, hFixed⟩ E η Lam C n H hH D hD tr htr p hκ a ρ Dρ h Dh hp
    B A Us Vs K₁ K₂ F u hsol y r hr W W₁ hWB hF
  obtain ⟨hIncreasing, _, _⟩ := hPair E η Lam n H hH D hD tr htr
  obtain ⟨hAdmissible, hUK, _⟩ := hFixed E η Lam n H hH tr htr
  obtain ⟨μ, M, hμ, hA⟩ := patch_coeff_transpose_boundedCoercive hp
  have hmA : AEStronglyMeasurable A (volume.restrict B) :=
    continuous_id.matrix_transpose.comp_aestronglyMeasurable (aestronglyMeasurable_patch_coeff hp)
  have hM : volume.restrict W ≤ volume.restrict B := Measure.restrict_mono_set _ hWB
  have hCo : ∀ᵐ x ∂volume.restrict W, ∀ v : Vec d,
      μ * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v) := by
    filter_upwards [ae_mono hM hA.coercive] with x hx v
    rw [Truncation.vecDot_matVecMul_symmPart]
    exact hx v
  have hNear : NearIdentityOff p W (ballsSet Us) A := by
    refine ⟨hmA.mono_measure hM, ⟨M, ae_mono hM hA.bound⟩, ⟨μ, hμ, hCo⟩, ?_⟩
    have hMeas : volume.restrict (W \ ballsSet Us) ≤ volume.restrict (B \ ballsSet Us) :=
      Measure.restrict_mono_set _ (sdiff_subset_sdiff_left hWB)
    filter_upwards [ae_mono hMeas hp.2.2.2.2.2.2.2.2.2.2] with z hz
    have hδ : 0 ≤ 2 * p.K.cEff := mul_nonneg (by norm_num) p.K.cEff_pos.le
    have ht := RoughGradient.vecEuclideanNorm_matVecMul_transpose_le hδ hz
    simpa only [A, Matrix.transpose_sub, Matrix.transpose_one] using ht
  have hNear₁ : NearIdentityOff p W K₁ A := by
    refine ⟨hNear.1, hNear.2.1, hNear.2.2.1, ?_⟩
    exact ae_mono (Measure.restrict_mono_set _ (sdiff_subset_sdiff_right hUK)) hNear.2.2.2
  have hWo : IsOpen W := eBall_isOpen _ _
  let v := u.toH1Function.restrict hWo hWB
  have he (ψ : H10Function W) :
      ∫ x in W, vecDot (matVecMul (A x) (v.grad x) + F x) (ψ.grad x) = 0 :=
    patch_dirichlet_pairing_restrict (eBall_isOpen _ _) hWo hWB hsol ψ
  obtain ⟨hG₁, hG₂⟩ := hG p hκ y r hr A F v he
  have hq : ((2 * d : ℕ) : ℝ≥0∞) ∈ ({((2 * d : ℕ) : ℝ≥0∞),
      ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞) := mem_insert _ _
  exact ⟨hG₁ n _ _ hAdmissible hNear₁ _ hq hF, hG₂ n _ _ hIncreasing hNear hF⟩

end IsotropicDrift.Foundations.PatchCore
