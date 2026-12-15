/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.CloseExtension.Extension
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.KitMonotone.Order
import IsotropicDrift.Proofs.UpdateSolve.CloseOnMask
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateTrialCap.Cover
import IsotropicDrift.Proofs.UpdateTrialCap.Energy
import IsotropicDrift.Proofs.UpdateTrialCap.Geometry
import IsotropicDrift.Proofs.UpdateTrialCap.GradientBound
import IsotropicDrift.Proofs.UpdateTrialCap.Maximum
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.OldRoots

/-!
# The a priori bounds of the trials

Section 11, Step 6 of the proof of `p.update`. For a trial on
`Ω = B_{6S}(z)`:

* `trialCap_trial_energy`: the energy bound `e.upd.trialenergy` (Section 11),
  `‖1_{ℝ^d ∖ 𝒰_n} ∇φ*‖_{L²(Ω)} ≤ 2 ‖f_ν‖_{L²(Ω)}`;
* `trialCap_trial_bounds`: `‖φ*‖_{L^∞(Ω)} ≤ C S ‖f_ν‖_{L̲^{2d}(Ω)}` and
  `‖1_{V_ext} q*‖_{L̲^{2d}(B_{4S}(z))} ≤ C ‖f_ν‖_{L̲^{2d}(Ω)}`;
* `trials_pass_cap_of_incoming`: if `S ‖f_ν‖_{L̲^{2d}(Ω)} ≤ C₁ l_ν d_ν`, then `ϑ_z = 1`
  as soon as `C_cap ≥ 18 C₂`.

The theorem `t.gradient`(i) (Section 8) is an explicit hypothesis.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations RoughDrift

variable {d : ℕ}

private theorem trialCap_capBall (z : Vec d) (r : ℝ) :
    IsOpen (eBall z r) ∧ Bornology.IsBounded (eBall z r) := by
  refine ⟨isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const, Metric.isBounded_ball.subset
      (show eBall z r ⊆ Metric.ball z r from fun x hx => ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm (x - z)).trans_lt hx

/-- Off the removed set the transposed trial coefficient is within `2 c_eff` of the identity,
on the mask as well as off it (Section 11, with `(H3)`). -/
theorem trialCap_trialCoeff_near_identity (hd : 0 < d) {p : ConstructionParams d} {n : ℕ}
    {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hσ : |σ - 1| ≤ 2 * p.K.cEff) (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ) :
    ∀ᵐ y ∂(volume : Measure (Vec d)), y ∉ removedSet p n st.labels →
      OpNormLe ((trialCoeff σ Pm st ω y).transpose - 1) (2 * p.K.cEff) := by
  classical
  filter_upwards [ae_opNormLe_transpose_coeff_sub_one (σ := σ) (Pm := Pm) hd hω hΛ1 hΛ hρ
    hskew hH3] with y hy hyU
  by_cases hm : y ∈ Pm
  · have he : (trialCoeff σ Pm st ω y).transpose - 1 = (σ - 1) • (1 : Mat d) := by
      rw [trialCoeff, ite_eq_left hm, Matrix.transpose_smul, Matrix.transpose_one, sub_smul,
        one_smul]
    rw [he]
    exact (opNormLe_smul_one (σ - 1)).mono hσ
  · exact (hy hyU hm).mono (by linarith only [p.K.cEff_pos])

/-- **`e.upd.trialenergy`** for the trials (Section 11):
`‖1_{ℝ^d ∖ 𝒰_n} ∇φ*‖_{L²(B)} ≤ 2 ‖f‖_{L²(B)}` on a ball `B`, for a load `f` vanishing a.e.
on `𝒰_n`. No cap and no largeness of the scales are used. -/
theorem trialCap_trial_energy (hd : 0 < d) {p : ConstructionParams d} {n : ℕ}
    {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hσ : |σ - 1| ≤ 2 * p.K.cEff) (hPm : MeasurableSet Pm)
    (hrep : st.fields.IsRepresentative) (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ)
    {z : Vec d} {R : ℝ} {f : Vec d → Vec d} (hf : VecMemLp 2 (eBall z R) f)
    (hfz : ∀ᵐ x ∂volume.restrict (eBall z R), x ∈ removedSet p n st.labels → f x = 0)
    {φ : Vec d → ℝ} {dφ : Vec d → Vec d}
    (hsol : IsDirichletSolution (eBall z R) (fun x => (trialCoeff σ Pm st ω x).transpose) f
      (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ) :
    vecLpNorm 2 (eBall z R) (vecIndicator (removedSet p n st.labels)ᶜ dφ) ≤
      2 * vecLpNorm 2 (eBall z R) f := by
  obtain ⟨hB, hBb⟩ := trialCap_capBall z R
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, p.K.cEff_le]
  obtain ⟨μ, M, hμ, hA⟩ := trialCoeff_isBoundedCoercive hω hΛ1 hσpos hPm hrep.1 hrep.2.1 hρ
    hskew hB hBb
  have hU : MeasurableSet (removedSet p n st.labels) :=
    (show IsOpen (removedSet p n st.labels) from
      isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const).measurableSet
  refine trialCap_energy_bound hB hμ.le hA hf hsol hU.compl ?_ ?_
  · have h := trialCap_trialCoeff_near_identity (σ := σ) (Pm := Pm) hd hω hΛ1 hΛ hσ hρ hskew hH3
    filter_upwards [ae_restrict_of_ae h] with x hx hxU
    exact (trialCap_near_identity (by linarith only [p.K.cEff_le]) (hx hxU)).1
  · filter_upwards [hfz] with x hx hxU
    exact hx (not_not.mp hxU)

/-- **The two a priori bounds of a trial** (Section 11). For a load `f ∈ L^{2d}_loc`
vanishing a.e. on `⋃𝒟_n` and a zero-data solution on `Ω = B_{6S}(z)`,
`‖φ*‖_{L^∞(Ω)} ≤ C S ‖f‖_{L̲^{2d}(Ω)}` and
`‖1_{V_ext} (f + a^{Z,t}∇φ*)‖_{L̲^{2d}(B_{4S}(z))} ≤ C ‖f‖_{L̲^{2d}(Ω)}`, with `C` independent
of the stage data. -/
theorem trialCap_trial_bounds (hd : 3 ≤ d)
    (hGradient :
    ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (y : PDE.Vec d) (R : ℝ),
      0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
        (u : PDE.H1Function (eBall y (2 * R))),
        (∀ ψ : PDE.H10Function (eBall y (2 * R)),
          ∫ x in eBall y (2 * R),
            PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x) = 0) →
        (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
          NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
          ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
            VecMemLp q (eBall y (2 * R)) F →
            VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
            vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
              ENNReal.ofReal κ.C *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                  avgLpNorm q (eBall y (2 * R)) (sourceSize a F)))) :
    ∃ (κ : KitConstants d) (C : ℝ), 0 < C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      κ.Standing p → IsAdmissibleHierarchy T n st.labels →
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
        eLpNorm φ ⊤ (volume.restrict (eBall z (6 * S))) ≤
            ENNReal.ofReal (C * S) * vecAvgLpNorm (2 * d : ℕ) (eBall z (6 * S)) f ∧
          vecAvgLpNorm (2 * d : ℕ) (eBall z (4 * S)) (vecIndicator (Vext p st.labels)
              (fun x => f x + matTVec (trialCoeff σ Pm st ω x) (dφ x))) ≤
            ENNReal.ofReal C * vecAvgLpNorm (2 * d : ℕ) (eBall z (6 * S)) f := by
  obtain ⟨κE, ext, hext⟩ := p_extension hd
  obtain ⟨Cm, hCm, hmax⟩ := trialCap_maximum_bound hd κE
  obtain ⟨κG, Cg, hCg, hgrad⟩ := trialCap_gradient_bound hGradient (by omega)
  refine ⟨KitConstants.merge κG κE, max (6 * Cm) Cg,
    lt_max_of_lt_left (mul_pos (by norm_num) hCm), ?_⟩
  apply ForHierarchyScales.mono (trialCap_obstacles hd)
  intro K α T hobs E η Λ n σ Pm st ω p hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 z S hS f hf hfz
    φ dφ hsol
  obtain ⟨hpair, hU, h12, hholes⟩ := hobs E η Λ n st hH
  have hκG : κG.Standing p :=
    hκ.anti_num (KitConstants.numLE_of_le (KitConstants.le_merge_left κG κE))
  have hκE : κE.Standing p := hκ.anti_num (KitConstants.numLE_merge_right κG κE)
  have h6 : 0 < 6 * S := by positivity
  obtain ⟨hB, hBb⟩ := trialCap_capBall z (6 * S)
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, K.cEff_le]
  obtain ⟨μ, M, hμ, hA⟩ := trialCoeff_isBoundedCoercive (p := p) hω hΛ1 hσpos hPm hrep.1
    hrep.2.1 hρ hskew hB hBb
  have hnear := trialCap_trialCoeff_near_identity (p := p) (n := n) (σ := σ) (Pm := Pm)
    (by omega) hω hΛ1 hΛ hσ hρ hskew hH3
  have hfK : ∀ᵐ x ∂volume.restrict (eBall z (6 * S)),
      x ∈ obstacleSet (oldBalls p st.labels) → f x = 0 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hholes, hfz] with x hx hfx hxK
    exact hfx (hx hxK)
  constructor
  · have hfloor : ∀ᵐ x ∂volume.restrict (eBall z (6 * S)),
        x ∉ obstacleSet (oldBalls p st.labels) → ∀ v : Vec d,
          1 / 2 * vecNormSq v ≤
            vecDot v (matVecMul ((trialCoeff σ Pm st ω x).transpose) v) := by
      filter_upwards [ae_restrict_of_ae hnear] with x hx hxK
      exact (trialCap_near_identity (by linarith only [K.cEff_le])
        (hx fun hxU => hxK (h12 (hU hxU)))).1
    have h := hmax p n (oldBalls p st.labels) hκE
      (oldBalls_isFixedObstacleBalls p n st hH) ext (hext p) z (6 * S) h6 _ μ M hμ hA hfloor
      f hf hfK φ dφ hsol
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    rw [show Cm * (6 * S) = 6 * Cm * S by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hS.le
  · have h := hgrad p hκG n _ _ hpair _ hU h12 z S hS _ μ M hμ hA (ae_restrict_of_ae hnear)
      f hf hfK φ dφ hsol
    have he : Vext p st.labels = (obstacleSet (oldBalls p st.labels))ᶜ := by
      rw [Vext, ← obstacleSet_oldBalls p st]
    rw [he]
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

end IsotropicDrift.Construction

end
