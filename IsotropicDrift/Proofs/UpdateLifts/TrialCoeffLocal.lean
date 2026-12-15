/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds
import IsotropicDrift.Proofs.UpdateSolve.TrialFields
import IsotropicDrift.Proofs.UpdateCutoffs.TrialQMembership
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The trial coefficient and the trial current on the balls of a substep (Section 11)

The trial coefficient `a_n^Z` is measurable and bounded on compact sets, and the capped current
`𝐪_z = ϑ_z (f_ν + a_n^{Z,t} ∇φ*_z)` of a trial with `∇φ*_z ∈ L^{2d}_loc(B_{6S}(z))` and
`f_ν ∈ L^{2d}_loc` lies in `L^{2d}(B_{4S}(z))`.
-/

public section

open MeasureTheory Set
open PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem tcl_aestronglyMeasurable_mat {μ : Measure (Vec d)} {A : Vec d → Mat d}
    (h : ∀ i j, AEStronglyMeasurable (fun x => A x i j) μ) : AEStronglyMeasurable A μ := by
  have : AEStronglyMeasurable (fun x => (fun i j => A x i j : Fin d → Fin d → ℝ)) μ :=
    aestronglyMeasurable_iff_aemeasurable.mpr
      (aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => (h i j).aemeasurable)
  exact this

/-- The trial coefficient `a_n^Z` is measurable and bounded in operator norm on compact sets. -/
theorem trialCoeff_measurable_locBdd {p : ConstructionParams d} {σ : ℝ} {Pm : Set (Vec d)}
    {st : State d} {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (hΛ : 1 ≤ p.Lam)
    (hσ : 0 < σ) (hPm : MeasurableSet Pm) (hrep : st.fields.IsRepresentative)
    (hρ : ∀ x, 0 < st.fields.rho x) (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x) :
    AEStronglyMeasurable (trialCoeff σ Pm st ω) volume ∧
      ∀ K : Set (Vec d), IsCompact K →
        ∃ M : ℝ, ∀ᵐ x ∂volume.restrict K, OpNormLe (trialCoeff σ Pm st ω x) M := by
  refine ⟨tcl_aestronglyMeasurable_mat fun i j =>
    trialCoeff_entry_aestronglyMeasurable hω hPm hrep.1 hrep.2.1 i j, fun K hK => ?_⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : Vec d)
  obtain ⟨μ, M, _, hA⟩ := trialCoeff_isBoundedCoercive hω hΛ hσ hPm hrep.1 hrep.2.1 hρ hskew
    Metric.isOpen_ball Metric.isBounded_ball
  refine ⟨M, ?_⟩
  have hb : ∀ᵐ x ∂volume.restrict K, OpNormLe (trialCoeff σ Pm st ω x).transpose.transpose M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hr hA.bound] with x hx
    exact OpNormLe.transpose hA.bound_nonneg hx
  simpa only [Matrix.transpose_transpose] using hb

/-- The capped trial current `𝐪_z` lies in `L^{2d}(B_{4S}(z))`, for `f_ν ∈ L^{2d}_loc` and
`∇φ*_z ∈ L^{2d}` on the compact subsets of `B_{6S}(z)` (Section 11). -/
theorem trialQ_vecMemLp_ball {p : ConstructionParams d} {σ : ℝ} {Pm : Set (Vec d)}
    {st : State d} {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (hΛ : 1 ≤ p.Lam)
    (hσ : 0 < σ) (hPm : MeasurableSet Pm) (hrep : st.fields.IsRepresentative)
    (hρ : ∀ x, 0 < st.fields.rho x) (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (dat : UpdateData d) (n ν : ℕ) (z : Fin d → ℤ)
    (hf : ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K (dat.f ν))
    (hdφ : ∀ K : Set (Vec d), IsCompact K → K ⊆ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
      VecMemLp (2 * d : ℕ) K (dat.dphi ν z)) :
    VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
      (trialQ p dat n σ Pm st ω ν z) := by
  obtain ⟨hmeas, hbdd⟩ := trialCoeff_measurable_locBdd hω hΛ hσ hPm hrep hρ hskew
  have hS : 0 < substepScale p n (ν + 1) := by
    unfold substepScale ScaleParameters.r; positivity
  have h4 : 0 < 4 * substepScale p n (ν + 1) := by positivity
  have hK := Foundations.HarnackCore.eBall_closure_compact (latticePoint z) h4
  have hsub := Foundations.HarnackCore.eBall_closure_subset (latticePoint z) h4
    (show 4 * substepScale p n (ν + 1) < 6 * substepScale p n (ν + 1) by linarith only [hS])
  obtain ⟨M, hM⟩ := hbdd _ hK
  refine trialQ_vecMemLp p dat n σ Pm st ω ν z (M := M) (fun i => ?_) (fun i => ?_)
    (hmeas.mono_measure Measure.restrict_le_self) (ae_restrict_of_ae_restrict_of_subset subset_closure hM)
  · exact ((hf _ hK i).mono_measure (Measure.restrict_mono subset_closure le_rfl))
  · exact ((hdφ _ hK hsub i).mono_measure (Measure.restrict_mono subset_closure le_rfl))

end IsotropicDrift.Construction

end
