/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.Substep
public import IsotropicDrift.Proofs.UpdateMeasStep.MatrixInstances
import IsotropicDrift.Proofs.UpdateMeasStep.CapTheta

/-!
# The substep recursion and the linear pair (Section 11)

* `measVecField_subResid_of_steps`: if `f_0` is a measurable random vector field and every substep
  `ν < n_sub` preserves measurability (`substep_measurable` proves this under its inputs), then
  every `f_ν`, `0 ≤ ν ≤ n_sub`, is one; so are the data of the substeps.
* `hasMeasVersion_chiLin`, `hasMeasVersion_rhoLin`, `hasMeasVersion_hLin`: the linear pair
  `ρ = χ_lin ρ_n`, `h = χ_lin h_n + Σ_ν (𝕛_ν + Σ_D P_{ν,D})` has measurable versions, given the
  substep outputs and the measurable versions of `w_{ν,D_j}`, `P_{ν,D_j}` on the selected
  holes.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- **`f_0 = 1_{ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)} e_n` is a measurable random vector field.** -/
theorem measVecField_f_zero
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω))
    (hres : MeasVecField (fun ω x => (st ω).residual (rl ω) (p.S.m n) x))
    (hcut : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (Pm q.1 ∪ holeUnion p (st q.1))ᶜ}) :
    MeasVecField (fun ω x => (dt ω).f 0 x) := by
  have h := hres.indicator (A := fun ω => (Pm ω ∪ holeUnion p (st ω))ᶜ) hcut
  refine h.congr fun ω => ?_
  filter_upwards [(hdat ω).1] with x hx
  rw [hx, vecIndicator_eq_indicator]

/-- **The substep recursion.**  If `f_0` is measurable and each substep `ν < n_sub` produces the
measurable outputs from a measurable `f_ν`, then every `f_ν`, `ν ≤ n_sub`, is measurable and every
substep has measurable outputs. -/
theorem measVecField_f_all (h0 : MeasVecField (fun ω x => (dt ω).f 0 x))
    (hstep : ∀ ν < nSub d, MeasVecField (fun ω x => (dt ω).f ν x) →
      SubstepOut p kit n (rl := rl) (st := st) (Pm := Pm) (sg := sg) (dt := dt) ν) :
    (∀ ν ≤ nSub d, MeasVecField (fun ω x => (dt ω).f ν x)) ∧
      ∀ ν < nSub d, SubstepOut p kit n (rl := rl) (st := st) (Pm := Pm) (sg := sg) (dt := dt) ν := by
  have hall : ∀ ν ≤ nSub d, MeasVecField (fun ω x => (dt ω).f ν x) := by
    intro ν
    induction ν with
    | zero => exact fun _ => h0
    | succ k ih =>
      intro hk
      exact (hstep k (by omega) (ih (by omega))).f_next
  exact ⟨hall, fun ν hν => hstep ν hν (hall ν hν.le)⟩

variable {ι : Type*} [Countable ι] {Dℓ : ι → Ω → Hole d} {SSel : Ω → Set ι}

/-- **`χ_lin` has a measurable version.** -/
theorem hasMeasVersion_chiLin
    (hsub : ∀ ν < nSub d,
      SubstepOut p kit n (rl := rl) (st := st) (Pm := Pm) (sg := sg) (dt := dt) ν)
    (hl : IsListing Dℓ SSel (fun ω => selectedHoles p n (Pm ω) (st ω) (rl ω)))
    (hW : ∀ ν < nSub d, ∀ j, HasMeasVersion volume (fun ω : {ω | j ∈ SSel ω} => fun x =>
      ((dt ω).lin ν (Dℓ j ω)).w x)) :
    HasMeasVersion volume (fun ω x => chiLin p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) x) :=
  (HasMeasVersion.of_measurable measurable_const).add
    (HasMeasVersion.finsetSum _ fun ν hν =>
      (hsub ν (Finset.mem_range.1 hν)).psi.add
        (hasMeasVersion_finsum_mem_listing hl
          (F := fun D ω x => ((dt ω).lin ν D).w x) (hW ν (Finset.mem_range.1 hν))))

/-- **`ρ = χ_lin ρ_n` has a measurable version.** -/
theorem hasMeasVersion_rhoLin
    (hchi : HasMeasVersion volume
      (fun ω x => chiLin p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) x))
    (hρ : MeasField (fun ω x => (st ω).fields.rho x)) :
    HasMeasVersion volume (fun ω x => rhoLin p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) x) :=
  hchi.mul hρ.hasMeasVersion

/-- **`h = χ_lin h_n + Σ_ν (𝕛_ν + Σ_D P_{ν,D})` has a measurable version.** -/
theorem hasMeasVersion_hLin
    (hsub : ∀ ν < nSub d,
      SubstepOut p kit n (rl := rl) (st := st) (Pm := Pm) (sg := sg) (dt := dt) ν)
    (hl : IsListing Dℓ SSel (fun ω => selectedHoles p n (Pm ω) (st ω) (rl ω)))
    (hP : ∀ ν < nSub d, ∀ j, HasMeasVersion volume (fun ω : {ω | j ∈ SSel ω} => fun x =>
      ((dt ω).lin ν (Dℓ j ω)).P x))
    (hchi : HasMeasVersion volume
      (fun ω x => chiLin p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) x))
    (hh : MeasMatField (fun ω x => (st ω).fields.h x)) :
    HasMeasVersion volume (fun ω x => hLin p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) x) :=
  (hchi.smul hh.hasMeasVersion).add
    (HasMeasVersion.finsetSum _ fun ν hν =>
      (hsub ν (Finset.mem_range.1 hν)).jj.add
        (hasMeasVersion_finsum_mem_listing hl
          (F := fun D ω x => ((dt ω).lin ν D).P x) (hP ν (Finset.mem_range.1 hν))))

end IsotropicDrift.Proofs.UpdateMeasStep

end
