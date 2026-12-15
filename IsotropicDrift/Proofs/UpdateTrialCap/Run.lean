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
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateTrialCap.Cap
import IsotropicDrift.Proofs.UpdateTrialCap.Geometry
import IsotropicDrift.Proofs.UpdateTrialCap.GradientBound
import IsotropicDrift.Proofs.UpdateTrialCap.Maximum
import IsotropicDrift.Proofs.UpdateTrialCap.Pass
import IsotropicDrift.Foundations.UpdatePartition.OldRoots

/-!
# The maximum and energy bounds of the trials of a run

Section 11 for the uncapped trials `φ*_z` of a run of `d.update`: the
maximum bound `‖φ*_z‖_{L^∞(Ω)} ≤ C S ‖f_ν‖_{L̲^{2d}(Ω)}`, `Ω = B_{6S}(z)`, and the energy
bound `e.upd.trialenergy`. Neither uses `t.gradient` nor the cap.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations RoughDrift

variable {d : ℕ}

/-- **The maximum and energy bounds of every trial** of a run (Section 11), capped or not. The constants `κ`, `C` are chosen before the scales. -/
theorem trialCap_run_sup_energy (hd : 3 ≤ d) :
    ∃ (κ : KitConstants d) (C : ℝ), 0 < C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
        (Pm : Set (Vec d)) (st : State d) (ω : Realization d),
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
        let S := substepScale p n (ν + 1)
        let Ω := eBall (latticePoint z) (6 * S)
        eLpNorm (dat.phi ν z) ⊤ (volume.restrict Ω) ≤
            ENNReal.ofReal (C * S) * vecAvgLpNorm (2 * d : ℕ) Ω (dat.f ν) ∧
          vecLpNorm 2 Ω (vecIndicator (removedSet p n st.labels)ᶜ (dat.dphi ν z)) ≤
            2 * vecLpNorm 2 Ω (dat.f ν) := by
  obtain ⟨κ, ext, hext⟩ := p_extension hd
  obtain ⟨C, hC, hmax⟩ := trialCap_maximum_bound hd κ
  refine ⟨κ, 6 * C, mul_pos (by norm_num) hC, ?_⟩
  apply ForHierarchyScales.mono (trialCap_obstacles hd)
  intro K α T hobs E η Λ kit dat n σ Pm st ω p hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hdat
    ν hν z S Ω
  obtain ⟨-, hU, h12, hholes⟩ := hobs E η Λ n st hH
  have hS : 0 < S := by
    unfold S substepScale ScaleParameters.r
    positivity
  have h6 : 0 < 6 * S := by positivity
  have hB : IsOpen Ω :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hBb : Bornology.IsBounded Ω := Metric.isBounded_ball.subset
    (show Ω ⊆ Metric.ball (latticePoint z) (6 * S) from fun x hx => by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_le_vecEuclideanNorm (x - latticePoint z)).trans_lt hx)
  have hf : VecMemLp (2 * d : ℕ) Ω (dat.f ν) := fun i =>
    (hdat.2.1 ν hν.le _ hBb.isCompact_closure i).mono_measure
      (Measure.restrict_mono_set _ subset_closure)
  have hsol := ((hdat.2.2.2.2.1 ν hν).1 z).1
  have hfK : ∀ᵐ x ∂volume.restrict Ω, x ∈ obstacleSet (oldBalls p st.labels) →
      dat.f ν x = 0 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hholes, trialCap_residual_ae_zero_on_holes hdat hν] with x hx hfx hxK
    exact hfx (hx hxK)
  constructor
  · have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, K.cEff_le]
    obtain ⟨μ, M, hμ, hA⟩ := trialCoeff_isBoundedCoercive (p := p) hω hΛ1 hσpos hPm hrep.1
      hrep.2.1 hρ hskew hB hBb
    have hnear := trialCap_trialCoeff_near_identity (p := p) (n := n) (σ := σ) (Pm := Pm)
      (by omega) hω hΛ1 hΛ hσ hρ hskew hH3
    have hfloor : ∀ᵐ x ∂volume.restrict Ω,
        x ∉ obstacleSet (oldBalls p st.labels) → ∀ v : Vec d,
          1 / 2 * vecNormSq v ≤
            vecDot v (matVecMul ((trialCoeff σ Pm st ω x).transpose) v) := by
      filter_upwards [ae_restrict_of_ae hnear] with x hx hxK
      exact (trialCap_near_identity (by linarith only [K.cEff_le])
        (hx fun hxU => hxK (h12 (hU hxU)))).1
    refine (hmax p n (oldBalls p st.labels) hκ (oldBalls_isFixedObstacleBalls p n st hH) ext
      (hext p) (latticePoint z) (6 * S) h6 _ μ M hμ hA hfloor (dat.f ν) hf hfK (dat.phi ν z)
      (dat.dphi ν z) hsol).trans_eq ?_
    rw [show C * (6 * S) = 6 * C * S by ring]
  · refine trialCap_trial_energy (by omega) hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3
      (fun i => ?_) ?_ hsol
    · have : IsFiniteMeasure (volume.restrict Ω) :=
        isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
      exact (hf i).mono_exponent (by exact_mod_cast (show 2 ≤ 2 * d by omega))
    · filter_upwards [hfK] with x hx hxU
      exact hx (h12 (hU hxU))

end IsotropicDrift.Construction

end
