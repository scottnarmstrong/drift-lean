/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Proofs.UpdateResidual.Residual
import IsotropicDrift.Proofs.UpdateTrialCap.Cap
import IsotropicDrift.Proofs.UpdateTrialCap.GradientBound

/-!
# The trial coefficient on `V_ext` and the difference of two capped currents (Section 11)

On `V_ext` the transposed trial coefficient has operator norm at most `2` (it is within `2 c_eff`
of the identity off the removed set `𝒰_n ⊆ closure 𝒦_n`); for two trials with `ϑ = 1`,
`𝐪_{z''} - 𝐪_{z₀} = a_n^{Z,t}(∇φ*_{z''} - ∇φ*_{z₀})`, so `|1_{V_ext}(𝐪_{z''} - 𝐪_{z₀})| ≤ 2 |1_{V_ext}∇u|`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- On `V_ext` the transposed trial coefficient has operator norm at most `2`. -/
theorem newres_transCoeff_le_two (hd : 0 < d) {p : ConstructionParams d} {n : ℕ} {σ : ℝ}
    {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hσ : |σ - 1| ≤ 2 * p.K.cEff) (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ)
    (hobst : removedSet p n st.labels ⊆ obstacleSet (oldBalls p st.labels)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Vext p st.labels →
      OpNormLe (trialCoeff σ Pm st ω x).transpose 2 := by
  have hV : Vext p st.labels = (obstacleSet (oldBalls p st.labels))ᶜ := by
    rw [Vext, ← obstacleSet_oldBalls p st]
  filter_upwards [trialCap_trialCoeff_near_identity (σ := σ) (Pm := Pm) hd hω hΛ1 hΛ hσ hρ hskew
    hH3] with x hx hxV
  rw [hV] at hxV
  exact (trialCap_near_identity (by linarith only [p.K.cEff_le]) (hx fun h => hxV (hobst h))).2

/-- With `ϑ = 1` for both trials, the difference of the currents is `a_n^{Z,t}` applied to the
difference of the gradients. -/
theorem newres_trialQ_sub_of_cap (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ)
    (z₀ z'' : Fin d → ℤ) (h₀ : capTheta p dat n σ Pm st ω ν z₀ = 1)
    (h'' : capTheta p dat n σ Pm st ω ν z'' = 1) (x : Vec d) :
    trialQ p dat n σ Pm st ω ν z'' x - trialQ p dat n σ Pm st ω ν z₀ x =
      matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z'' x - dat.dphi ν z₀ x) := by
  unfold trialQ
  rw [h₀, h'', one_smul, one_smul, updRes_matTVec_sub]
  abel

/-- `|1_{V_ext}(𝐪_{z''} - 𝐪_{z₀})| ≤ 2 |1_{V_ext} (∇φ*_{z''} - ∇φ*_{z₀})|` a.e. -/
theorem newres_vecIndicator_trialQ_sub_le (hd : 0 < d) {p : ConstructionParams d} {n : ℕ}
    {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {dat : UpdateData d} {ν : ℕ}
    {z₀ z'' : Fin d → ℤ}
    (hcoef : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Vext p st.labels →
      OpNormLe (trialCoeff σ Pm st ω x).transpose 2)
    (h₀ : capTheta p dat n σ Pm st ω ν z₀ = 1) (h'' : capTheta p dat n σ Pm st ω ν z'' = 1) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      vecEuclideanNorm (vecIndicator (Vext p st.labels) (fun y =>
          trialQ p dat n σ Pm st ω ν z'' y - trialQ p dat n σ Pm st ω ν z₀ y) x) ≤
        2 * vecEuclideanNorm (vecIndicator (Vext p st.labels) (fun y =>
          trialDPhi p dat n σ Pm st ω ν z'' y - trialDPhi p dat n σ Pm st ω ν z₀ y) x) := by
  have _ := hd
  filter_upwards [hcoef] with x hx
  by_cases hxV : x ∈ Vext p st.labels
  · simp only [vecIndicator, hxV, ite_true]
    rw [newres_trialQ_sub_of_cap p dat n σ Pm st ω ν z₀ z'' h₀ h'' x]
    have hdφ : trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x =
        dat.dphi ν z'' x - dat.dphi ν z₀ x := by
      unfold trialDPhi
      rw [h₀, h'', one_smul, one_smul]
    rw [hdφ]
    exact hx hxV _
  · simp only [vecIndicator, hxV, ite_false, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    simp

end IsotropicDrift.Construction

end
