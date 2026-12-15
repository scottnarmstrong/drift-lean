/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdatePBound.GradientCover
import IsotropicDrift.Foundations.PatchCore.Enlargements
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Proofs.CloseHarmonic.Gradient
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateTrialCap.Cap
import IsotropicDrift.Proofs.UpdateTrialCap.Geometry

/-!
# The trials off `𝒲_1` (Section 11)

`t.gradient`(ii) for the increasing pair `(𝒲_0, 𝒲_1)` (`𝒲_0 = 𝒰_n`), on `C(d)` balls of radius
`S` inside `B_{6S}(z)`, bounds the uncapped trial current off `𝒲_1`:
`‖1_{ℝ^d ∖ 𝒲_1} q*_z‖_{L̲^{2d}(B_{4S}(z))} ≤ C 2^{C(n+10)²} ‖f_ν‖_{L̲^{2d}(B_{6S}(z))}`, `q* = f +
a^{Z,t}∇φ*`. The load vanishes on the holes, which contain `𝒲_1`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations RoughDrift

variable {d : ℕ}

private theorem trialII_capBall (z : Vec d) (r : ℝ) :
    IsOpen (eBall z r) ∧ Bornology.IsBounded (eBall z r) := by
  refine ⟨isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const, Metric.isBounded_ball.subset
      (show eBall z r ⊆ Metric.ball z r from fun x hx => ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm (x - z)).trans_lt hx

private theorem trialII_ballsSet_measurable (Bs : Set (Label d)) : MeasurableSet (ballsSet Bs) := by
  unfold ballsSet
  exact (isOpen_biUnion fun β _ =>
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet

/-- **The trial current off `𝒲_1`** (Section 11), `t.gradient`(ii) on balls of radius
`S` covering `B_{4S}(z)`. -/
theorem trialII_bounds (hd : 3 ≤ d) :
    ∃ (κ : KitConstants d) (C : ℝ), 0 < C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      IsAdmissibleHierarchy T n st.labels → (holes p st.labels).Nonempty →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 → |σ - 1| ≤ 2 * K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      ∀ (z : Vec d) (S : ℝ), 0 < S →
      ∀ f : Vec d → Vec d, VecMemLp (2 * d : ℕ) (eBall z (6 * S)) f →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ holeUnion p st → f x = 0) →
      ∀ (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
        IsDirichletSolution (eBall z (6 * S)) (fun x => (trialCoeff σ Pm st ω x).transpose) f
          (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
        vecAvgLpNorm (2 * d : ℕ) (eBall z (4 * S))
            (vecIndicator (ballsSet (dilatedBalls p n st.labels 1))ᶜ
              (fun x => f x + matTVec (trialCoeff σ Pm st ω x) (dφ x))) ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2)) *
            vecAvgLpNorm (2 * d : ℕ) (eBall z (6 * S)) f := by
  obtain ⟨κ, hG⟩ := t_gradient hd
  obtain ⟨N, hN, hcover⟩ := trialII_gradient_cover (d := d) (by omega)
  have hκ1 : 1 ≤ κ.C := κ.one_le_C
  let C₀ : ℝ := (6 : ℝ) ^ d + 2 * ((3 : ℝ) ^ d * (2 + Real.sqrt 2))
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨κ, N * C₀, mul_pos hN hC₀, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (Foundations.PatchCore.patch_standing hd κ)
    (Foundations.PatchCore.patch_enlargement_pairs hd))
  intro K α T ⟨hstand, hpairs⟩ E η Λ n σ Pm st ω p hH hne hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 z S hS
    f hf hfz φ dφ hsol
  obtain ⟨D, hD⟩ := hne
  obtain ⟨hpair, -, hUV, hVU, hU'⟩ := hpairs E η Λ n st.labels hH D hD 0 (Or.inl rfl)
  have hp : κ.Standing p := hstand E η Λ
  obtain ⟨hB, hBb⟩ := trialII_capBall z (6 * S)
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, K.cEff_le]
  obtain ⟨μ, M, hμ, hA⟩ := trialCoeff_isBoundedCoercive (p := p) hω hΛ1 hσpos hPm hrep.1
    hrep.2.1 hρ hskew hB hBb
  have hnear := trialCap_trialCoeff_near_identity (p := p) (n := n) (σ := σ) (Pm := Pm)
    (by omega) hω hΛ1 hΛ hσ hρ hskew hH3
  have hU : removedSet p n st.labels = ballsSet (dilatedBalls p n st.labels 0) := by
    change _ = dilatedSet p n st.labels 0
    rw [dilatedSet_eq_wSet]
    rfl
  have hKc : 0 ≤ (2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2) := by positivity
  have hfK : ∀ᵐ x ∂volume.restrict (eBall z (6 * S)),
      x ∈ ballsSet (dilatedBalls p n st.labels 1) → f x = 0 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hfz] with x hx hxK
    exact hx (by
      have h := hU' (hVU hxK)
      simpa only [holeUnion, holes, holeSet, mem_iUnion, exists_prop] using h)
  have h := hcover (p := p) ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2)) hKc
    (ballsSet (dilatedBalls p n st.labels 0)) (ballsSet (dilatedBalls p n st.labels 1))
    (removedSet p n st.labels) (trialII_ballsSet_measurable _) (trialII_ballsSet_measurable _)
    hU.le hUV ?_ z S hS _ μ M hμ hA (ae_restrict_of_ae hnear) f hf hfK φ dφ hsol
  · refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    set Kc := (2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2) with hKcdef
    have hK1 : 1 ≤ Kc := Real.one_le_rpow (by norm_num) (by positivity)
    have hs : 0 ≤ 2 * (3 : ℝ) ^ d * (2 + Real.sqrt 2) := by positivity
    have h6 : (0 : ℝ) ≤ 6 ^ d := by positivity
    calc N * ((6 : ℝ) ^ d + 2 * (Kc * (3 : ℝ) ^ d * (2 + Real.sqrt 2)))
        ≤ N * (((6 : ℝ) ^ d + 2 * ((3 : ℝ) ^ d * (2 + Real.sqrt 2))) * Kc) := by
          refine mul_le_mul_of_nonneg_left ?_ hN.le
          nlinarith only [hK1, hs, h6]
      _ = N * C₀ * Kc := by ring
  · intro y R hR a F u heq hNear hF
    exact ((hG p hp y R hR a F u heq).2 n _ _ hpair hNear hF)
