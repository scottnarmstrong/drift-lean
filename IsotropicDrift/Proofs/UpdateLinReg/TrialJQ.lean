/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.UpdatePartition.TrialNorm
import IsotropicDrift.Proofs.UpdateTrialClose.Representative
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The bound for `𝒥𝐪_z` without continuity of the stored trial values (Section 11)

`trial_jQ_scaled_avgLpNorm_le` assumes that the stored trial value `φ*_z` is continuous on `B_{6S}(z)`.
The data of `d.update` only store `φ*_z` as a weak solution; its continuous representative differs from it
on a null set, and `𝒥𝐪_z` depends on `φ*_z` only through `ϑ_z`, which uses the essential supremum.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- Continuous representatives of all the trials of substep `ν`, simultaneously. -/
theorem linreg_continuous_trials (hd : 2 ≤ d) {p : ConstructionParams d}
    {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d}
    {ω : Realization d} (hdat : IsUpdateData p kit dat n σ Pm st ω) {ν : ℕ} (hν : ν < nSub d) :
    ∃ φ : (Fin d → ℤ) → Vec d → ℝ, ∀ z : Fin d → ℤ, φ z =ᵐ[volume] dat.phi ν z ∧
      ContinuousOn (φ z) (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) := by
  have h : ∀ z : Fin d → ℤ, ∃ v : Vec d → ℝ, v =ᵐ[volume] dat.phi ν z ∧
      ContinuousOn v (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) := by
    intro z
    have h6 : 0 < 6 * substepScale p n (ν + 1) := by
      unfold substepScale ScaleParameters.r
      positivity
    exact trialClose_exists_continuousOn_of_dirichlet hd (HarnackCore.isOpen_eBall _ h6)
      ((hdat.2.2.2.2.1 ν hν).1 z).1 ((hdat.2.2.2.2.1 ν hν).1 z).2
  choose φ hφ using h
  exact ⟨φ, hφ⟩

/-- **`𝒥𝐪_z` in `L^{2d}(B_{2S}(z))`** (Section 11): `trial_jQ_scaled_avgLpNorm_le` for the data of a run,
without the continuity of the stored trial values. -/
theorem linreg_jQ_scaled_avgLpNorm_le (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ → ℝ, (∀ a > 0, 0 ≤ C a) ∧
      ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
        (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
        (ν : Fin (nSub d)) (z : Fin d → ℤ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν.val + 1)
      let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      IsUpdateData p kit dat n σ Pm st ω →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (2 * S)) (jQ p kit dat n σ Pm st ω ν z) ∧
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (2 * S))
        (jQ p kit dat n σ Pm st ω ν z) ≤ ENNReal.ofReal (C E.cCap * (1 + (n : ℝ)) * M) := by
  obtain ⟨C, hC, h⟩ := trial_jQ_scaled_avgLpNorm_le hd κ
  refine ⟨C, hC, ForHierarchyScales.mono h ?_⟩
  intro K α T h E η Λ kit dat n σ Pm st ω ν z p S M hLift hstand hH hdat hq
  obtain ⟨φ, hφ⟩ := linreg_continuous_trials (by omega) hdat ν.isLt
  let dat' : UpdateData d := { dat with phi := Function.update dat.phi ν.val φ }
  have hphi : dat'.phi ν.val = φ := Function.update_self ..
  have hae : ∀ z : Fin d → ℤ, dat'.phi ν.val z =ᵐ[volume] dat.phi ν.val z := by
    intro z
    rw [hphi]
    exact (hφ z).1
  have hcap : ∀ z : Fin d → ℤ,
      capTheta p dat' n σ Pm st ω ν.val z = capTheta p dat n σ Pm st ω ν.val z := by
    intro z
    have he : eLpNorm (dat'.phi ν.val z) ⊤
          (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν.val + 1)))) =
        eLpNorm (dat.phi ν.val z) ⊤
          (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν.val + 1)))) :=
      eLpNorm_congr_ae (ae_restrict_of_ae (hae z))
    unfold capTheta
    rw [he]
  have hQ : ∀ z : Fin d → ℤ,
      trialQ p dat' n σ Pm st ω ν.val z = trialQ p dat n σ Pm st ω ν.val z := by
    intro z
    funext x
    unfold trialQ
    rw [hcap]
  have hJ : jQ p kit dat' n σ Pm st ω ν.val z = jQ p kit dat n σ Pm st ω ν.val z := by
    funext x
    unfold jQ liftZI
    simp only [hQ]
    rfl
  have hres := h E η Λ kit dat' n σ Pm st ω ν z hLift hstand hH hdat.2.2.1 (by
      rw [hphi]
      exact (hφ z).2) (by rw [hQ]; exact hq)
    (trialClose_isDirichletSolution_congr_value ((hdat.2.2.2.2.1 ν.val ν.isLt).1 z).1
      (ae_restrict_of_ae (hae z)))
  rw [hJ] at hres
  exact hres

end IsotropicDrift.Construction

end
