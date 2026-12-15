/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.GNu
public import IsotropicDrift.Proofs.UpdateMeasStep.Listing
import IsotropicDrift.Proofs.UpdateMeasStep.CapTheta

/-!
# The next residual `f_{ν+1}` is measurable (Section 11)

`f_{ν+1} = 1_{ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)} ((1 - Σ_z η_z ϑ_z) f_ν + 𝐠_ν + Σ_{D ∈ selected} 𝓔_{ν,D})` a.e.
It has a measurable version when `f_ν`, `𝐠_ν`, the cap tests `ϑ_z`, the partition `η_z`, the random
cut-off set and the (listed) error terms `𝓔_{ν,D_j}` of the linear corrections on the selected
holes have; the last is the conclusion of the compact correction module.  Whatever the
witnesses, `f_{ν+1}` is then a measurable random vector field (it is `L^{2d}_loc`).
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- `L^{2d}` on compact sets gives local integrability of the components. -/
theorem locallyIntegrable_of_vecMemLp_compact (hd : 0 < d) {F : PDE.Vec d → PDE.Vec d}
    (h : ∀ K : Set (PDE.Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K F) (j : Fin d) :
    LocallyIntegrable (fun x => F x j) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    have : (1 : ℕ) ≤ 2 * d := by omega
    exact_mod_cast this
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact memLp_one_iff_integrable.1 ((h K hK j).mono_exponent hp)

/-- **The next residual `f_{ν+1}` is a measurable random vector field.** -/
theorem measVecField_fNext (hd : 0 < d) {ν : ℕ}
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω)) (hν : ν < nSub d)
    (hEta : ∀ z : Fin d → ℤ, HasMeasVersion volume
      (fun ω x => etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hθ : ∀ z : Fin d → ℤ,
      Measurable fun ω => capTheta p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z)
    (hf : HasMeasVersion volume (fun ω x => (dt ω).f ν x))
    (hg : HasMeasVersion volume (fun ω x => gNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x))
    (hcut : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (Pm q.1 ∪ holeUnion p (st q.1))ᶜ})
    {ι : Type*} [Countable ι] {Dℓ : ι → Ω → Hole d} {SD : Ω → Set ι}
    (hl : IsListing Dℓ SD (fun ω => selectedHoles p n (Pm ω) (st ω) (rl ω)))
    (hE : ∀ j, HasMeasVersion volume (fun ω : {ω | j ∈ SD ω} => fun x =>
      ((dt ω).lin ν (Dℓ j ω)).E x)) :
    MeasVecField (fun ω x => (dt ω).f (ν + 1) x) := by
  have hcoef : HasMeasVersion volume (fun ω x => (1 - ∑ᶠ z : Fin d → ℤ,
      etaPart (st ω) (substepScale p n (ν + 1)) z x *
        capTheta p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z)) :=
    (HasMeasVersion.of_measurable measurable_const).sub
      (hasMeasVersion_finsum_countable fun z => (hEta z).mul (HasMeasVersion.of_param (hθ z)))
  have hinner : HasMeasVersion volume (fun ω x =>
      (1 - ∑ᶠ z : Fin d → ℤ, etaPart (st ω) (substepScale p n (ν + 1)) z x *
          capTheta p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z) • (dt ω).f ν x +
        gNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x +
        ∑ᶠ D ∈ selectedHoles p n (Pm ω) (st ω) (rl ω), ((dt ω).lin ν D).E x) :=
    ((hcoef.smul hf).add hg).add
      (hasMeasVersion_finsum_mem_listing hl (F := fun D ω x => ((dt ω).lin ν D).E x) hE)
  have hcut' := hinner.indicator (A := fun ω => (Pm ω ∪ holeUnion p (st ω))ᶜ) hcut
  have hvec : HasMeasVersion volume (fun ω x => (dt ω).f (ν + 1) x) := by
    refine hcut'.congr fun ω => ?_
    filter_upwards [(hdat ω).2.2.2.2.1 ν hν |>.2.2.2.2] with x hx
    rw [hx, vecIndicator_eq_indicator]
  refine MeasVecField.of_hasMeasVersion hvec fun ω j => ?_
  exact locallyIntegrable_of_vecMemLp_compact hd ((hdat ω).2.1 (ν + 1) hν) j

end IsotropicDrift.Proofs.UpdateMeasStep

end
