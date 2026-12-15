/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateTrialCap.Cap
import IsotropicDrift.Proofs.UpdateTrialCap.Scales

/-!
# The trials pass the cap test

Section 11, Step 6 of the proof of `p.update`: if
`S ‖f_ν‖_{L̲^{2d}(B_{6S}(z))} ≤ C₁ l_ν d_ν` (the printed consequence of `e.upd.incoming`),
then each of the three terms of the cap test is at most `C₂ l_ν d_ν`, with
`l_ν d_ν ≤ 6 L^{1/n_sub} ε_n L^{-5/4}`, and so `C_cap ≥ 18 C₂` gives `ϑ_z = 1`.

The constant `C₂` depends on `d`, on `C₁` and on the constants of `p.extension` and
`t.gradient`(i); it is chosen before every dimensional constant and in particular before
`C_cap` (see `trialCap_eventuallyDim_of_cCap` in `UpdateTrialCap/Incoming.lean`).
The result `t.gradient`(i) (Section 8) is an explicit hypothesis.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The residuals of a run of `d.update` vanish a.e. on the holes (Section 11). -/
theorem trialCap_residual_ae_zero_on_holes {p : ConstructionParams d} {kit : Kit d}
    {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    (hdat : IsUpdateData p kit dat n σ Pm st ω) {ν : ℕ} (hν : ν < nSub d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ holeUnion p st → dat.f ν x = 0 := by
  classical
  have key : ∀ F : Vec d → Vec d, dat.f ν =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ F →
      ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ holeUnion p st → dat.f ν x = 0 := by
    intro F h
    filter_upwards [h] with x hx hxD
    rw [hx, vecIndicator, ite_eq_right]
    exact fun hc => hc (Or.inr hxD)
  cases ν with
  | zero => exact key _ hdat.1
  | succ μ =>
    exact key _ (hdat.2.2.2.2.1 μ (Nat.lt_of_succ_lt hν)).2.2.2.2

/-- **The trials pass the cap test** (Section 11). There are Section-8 constants `κ`
such that for every `C₁ > 0` there is `C₂ > 0` with the following property at large base
scales: for every run of `d.update` with `C_cap ≥ 18 C₂`, every substep `ν < n_sub` and every
`z ∈ ℤ^d`, the bound `S ‖f_ν‖_{L̲^{2d}(B_{6S}(z))} ≤ C₁ l_ν d_ν`, `S = s_{ν+1}`, implies
`ϑ_z = 1`. -/
theorem trials_pass_cap_of_incoming (hd : 3 ≤ d)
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
    ∃ κ : KitConstants d, ∀ C₁ : ℝ, 0 < C₁ → ∃ C₂ : ℝ, 0 < C₂ ∧
      ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ), 18 * C₂ ≤ E.cCap →
      ∀ (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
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
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d, ∀ z : Fin d → ℤ,
        ENNReal.ofReal (substepScale p n (ν + 1)) *
            vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
              (dat.f ν) ≤
          ENNReal.ofReal (C₁ * substepRatio p n ν * substepD p n ν) →
        capTheta p dat n σ Pm st ω ν z = 1 := by
  obtain ⟨κ, C, hC, hbounds⟩ := trialCap_trial_bounds hd hGradient
  refine ⟨κ, fun C₁ hC₁ => ?_⟩
  have hC₂ : 0 < (C + 1) * C₁ := mul_pos (by linarith only [hC]) hC₁
  refine ⟨(C + 1) * C₁, hC₂, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hbounds
    (trialCap_ratio_mul_substepD_le hd))
  intro K α T ⟨hbounds, hscale⟩ E η Λ hcap kit dat n σ Pm st ω p hκ hH hω hΛ1 hΛ hσ hPm
    hrep hρ hskew hH3 hdat ν hν z hin
  set S := substepScale p n (ν + 1) with hSdef
  have hS : 0 < S := by
    unfold S substepScale ScaleParameters.r
    positivity
  set N := vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (6 * S)) (dat.f ν) with hNdef
  have hf : VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (6 * S)) (dat.f ν) := by
    have hsub : eBall (latticePoint z) (6 * S) ⊆
        Metric.closedBall (latticePoint z) (6 * S) := fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact ((norm_le_vecEuclideanNorm (x - latticePoint z)).trans_lt hx).le
    intro i
    exact (hdat.2.1 ν hν.le _ (isCompact_closedBall (latticePoint z) (6 * S)) i).mono_measure
      (Measure.restrict_mono_set _ hsub)
  obtain ⟨hsup, hgrad⟩ := hbounds E η Λ n σ Pm st ω hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew
    hH3 (latticePoint z) S hS (dat.f ν) hf (trialCap_residual_ae_zero_on_holes hdat hν)
    (dat.phi ν z) (dat.dphi ν z) ((hdat.2.2.2.2.1 ν hν).1 z).1
  -- each term of the cap test is at most `C₂ l_ν d_ν`
  set X := substepRatio p n ν * substepD p n ν with hXdef
  have hX : 0 ≤ C₁ * substepRatio p n ν * substepD p n ν := by
    have hl : 0 ≤ substepRatio p n ν := by
      unfold substepRatio substepScale ScaleParameters.r
      positivity
    exact mul_nonneg (mul_nonneg hC₁.le hl) (trialCap_substepD_pos p n ν).le
  have hXnn : 0 ≤ C₁ * X := by rwa [hXdef, ← mul_assoc]
  have hin' : ENNReal.ofReal S * N ≤ ENNReal.ofReal (C₁ * X) := by
    rwa [hXdef, ← mul_assoc]
  have hterm : ∀ c : ℝ, 0 ≤ c → c ≤ C + 1 →
      ENNReal.ofReal c * (ENNReal.ofReal S * N) ≤ ENNReal.ofReal ((C + 1) * C₁ * X) := by
    intro c hc hcC
    refine (mul_le_mul_right hin' _).trans ?_
    rw [← ENNReal.ofReal_mul hc, mul_assoc (C + 1)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcC hXnn)
  have h1 : eLpNorm (dat.phi ν z) ⊤ (volume.restrict (eBall (latticePoint z) (2 * S))) ≤
      ENNReal.ofReal ((C + 1) * C₁ * X) := by
    have hsub : eBall (latticePoint z) (2 * S) ⊆ eBall (latticePoint z) (6 * S) :=
      fun x hx => (show vecEuclideanNorm (x - latticePoint z) < 2 * S from hx).trans
        (by linarith only [hS])
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hsub)).trans (hsup.trans ?_)
    rw [ENNReal.ofReal_mul hC.le, mul_assoc]
    exact hterm C hC.le (by linarith only [])
  have h2 : ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * S))
      (vecIndicator (Vext p st.labels) (fun x =>
        dat.f ν x + matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z x))) ≤
      ENNReal.ofReal ((C + 1) * C₁ * X) := by
    refine (mul_le_mul_right hgrad _).trans ?_
    rw [mul_left_comm]
    exact hterm C hC.le (by linarith only [])
  have h3 : ENNReal.ofReal S * N ≤ ENNReal.ofReal ((C + 1) * C₁ * X) := by
    have h := hterm 1 zero_le_one (by linarith only [hC])
    rwa [ENNReal.ofReal_one, one_mul] at h
  -- the threshold
  set M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ)) with hMdef
  have hXM : X ≤ 6 * M := hscale E η Λ n ν
  have hM : 0 ≤ M := by
    have hr (k : ℕ) : 0 < T.r k := by
      unfold ScaleParameters.r
      positivity
    have hL : 0 < T.bigL n := div_pos (hr _) (hr _)
    have he : 0 < T.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hL _) he) (Real.rpow_pos_of_pos hL _)).le
  have hfinal : (C + 1) * C₁ * X + (C + 1) * C₁ * X + (C + 1) * C₁ * X ≤
      capThreshold p n := by
    have hcapM : capThreshold p n = E.cCap * M := by
      change E.cCap * T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n *
        T.bigL n ^ (-(5 / 4 : ℝ)) = _
      rw [hMdef]
      ring
    have h18 : 18 * ((C + 1) * C₁) * M ≤ E.cCap * M := mul_le_mul_of_nonneg_right hcap hM
    have h6 := mul_le_mul_of_nonneg_left hXM hC₂.le
    rw [hcapM]
    linarith only [h18, h6]
  have hsum := add_le_add (add_le_add h1 h2) h3
  have hY : 0 ≤ (C + 1) * C₁ * X := by
    rw [mul_assoc]
    exact mul_nonneg (by linarith only [hC]) hXnn
  rw [← ENNReal.ofReal_add hY hY, ← ENNReal.ofReal_add (add_nonneg hY hY) hY] at hsum
  unfold capTheta
  exact ite_eq_left (hsum.trans (ENNReal.ofReal_le_ofReal hfinal))

end IsotropicDrift.Construction

end
