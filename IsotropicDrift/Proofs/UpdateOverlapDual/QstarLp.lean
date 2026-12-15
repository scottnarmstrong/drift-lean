/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateSolve.TrialFields

/-!
# The uncapped trial current is in `L^{2d}(B_{4S}(z))`

Section 11: `𝐪* = f_ν + a_n^{Z,t}∇φ*` is in `L^{2d}(B_{4S}(z))`, the hypothesis of the
vector identity `e.upd.vector` (`testQstar`). The proof is that of `trialClose_trialQ_vecMemLp`
without the cap `ϑ_z`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE IsotropicDrift.Foundations

variable {d : ℕ}

/-- **The uncapped trial current is in `L^{2d}(B_{4S}(z))`** (Section 11). -/
theorem testQstar_vecMemLp {p : ConstructionParams d} {kit : Kit d}
    {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d}
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (hΛ : 1 ≤ p.Lam) (hσ : 0 < σ)
    (hPm : MeasurableSet Pm) (hrep : st.fields.IsRepresentative)
    (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) {ν : ℕ} (hν : ν < nSub d)
    (z : Fin d → ℤ) :
    VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
      (testQstar σ Pm st ω (dat.f ν) (dat.dphi ν z)) := by
  set S := substepScale p n (ν + 1) with hSdef
  have hS : 0 < S := by
    unfold S substepScale ScaleParameters.r
    positivity
  set W := eBall (latticePoint z) (4 * S) with hW
  have h4 : 0 < 4 * S := by positivity
  have hWo : IsOpen W := HarnackCore.isOpen_eBall _ h4
  have hKc : IsCompact (closure W) := HarnackCore.eBall_closure_compact _ h4
  have hKB : closure W ⊆ eBall (latticePoint z) (6 * S) := by
    have hcl : closure W ⊆ {x | vecEuclideanNorm (x - latticePoint z) ≤ 4 * S} :=
      closure_minimal (fun x (hx : vecEuclideanNorm (x - latticePoint z) < 4 * S) =>
          Set.mem_ofPred.mpr hx.le)
        (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const)
    intro x hx
    exact lt_of_le_of_lt (hcl hx) (show 4 * S < 6 * S by linarith only [hS])
  have hWb : Bornology.IsBounded W := hKc.isBounded.subset subset_closure
  obtain ⟨μ, M, -, hA⟩ := trialCoeff_isBoundedCoercive (p := p) hω hΛ hσ hPm hrep.1 hrep.2.1
    hρ hskew hWo hWb
  have hf : VecMemLp (2 * d : ℕ) W (dat.f ν) := fun i =>
    (hdat.2.1 ν hν.le _ hKc i).mono_measure (Measure.restrict_mono_set _ subset_closure)
  have hdφ : VecMemLp (2 * d : ℕ) W (dat.dphi ν z) := fun i =>
    (((hdat.2.2.2.2.1 ν hν).1 z).2 _ hKc hKB i).mono_measure
      (Measure.restrict_mono_set _ subset_closure)
  exact fun i => (hf i).add
    (vecMemLp_matTVec (μ := volume.restrict W) hA.bound_nonneg hA.meas hA.bound hdφ i)

end IsotropicDrift.UpdateOverlapDual

end
