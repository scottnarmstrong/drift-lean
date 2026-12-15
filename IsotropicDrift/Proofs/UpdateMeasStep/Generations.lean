/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.Recursion
public import IsotropicDrift.Proofs.UpdateMeasStep.LocalIntegrals
public import IsotropicDrift.Proofs.UpdateMeasStep.HoleListing

/-!
# The generation loop and the update pair (Section 11)

The nonlinear pairs `(ρ_g, h_g)` of the generation loop satisfy
`ρ_{g+1} = Π_{D ∈ PG}(1 + w_{g,D}) ρ_g`, `h_{g+1} = Π_{D ∈ PG}(1 + w_{g,D}) h_g + Σ_{D ∈ PG} P_{g,D}`
a.e. on the passing holes `PG` of root generation `n - g`.  Given the measurable versions of
`w_{g,D_j}`, `P_{g,D_j}` on the event that `D_j` is a passing hole of that generation and the listing of `PG` (`isListing_passingHoles`), every `ρ_g`, `h_g`
has a measurable version; being continuous they are measurable random fields, jointly measurable in
`(ω, x)`; and so is the update pair, a continuous representative determined by its a.e. class.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- **The generation loop is measurable.** -/
theorem hasMeasVersion_genLoop
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω))
    (hρ0 : HasMeasVersion volume (fun ω x => rhoLin p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) x))
    (hh0 : HasMeasVersion volume (fun ω x => hLin p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) x))
    {ι : Type*} [Countable ι] {Dℓ : ι → Ω → Hole d} {SPG : ℕ → Ω → Set ι}
    (hPG : ∀ g < n - 8, IsListing Dℓ (SPG g)
      (fun ω => {D | IsPassingHole p n (Pm ω) (st ω) (rl ω) D ∧
        holeGen p (st ω).labels D = n - g}))
    (hW : ∀ g < n - 8, ∀ j, HasMeasVersion volume
      (fun ω : {ω | j ∈ SPG g ω} => fun x => ((dt ω).nl g (Dℓ j ω)).w x))
    (hP : ∀ g < n - 8, ∀ j, HasMeasVersion volume
      (fun ω : {ω | j ∈ SPG g ω} => fun x => ((dt ω).nl g (Dℓ j ω)).P x)) :
    ∀ g ≤ n - 8, HasMeasVersion volume (fun ω x => (dt ω).rhoSeq g x) ∧
      HasMeasVersion volume (fun ω x => (dt ω).hSeq g x) := by
  intro g
  induction g with
  | zero =>
    intro _
    exact ⟨hρ0.congr fun ω => ((hdat ω).2.2.2.2.2.1).symm,
      hh0.congr fun ω => ((hdat ω).2.2.2.2.2.2.1).symm⟩
  | succ k ih =>
    intro hk
    obtain ⟨hr, hh⟩ := ih (by omega)
    have hkn : k < n - 8 := by omega
    have hprod : HasMeasVersion volume (fun ω x =>
        ∏ᶠ D ∈ {D | IsPassingHole p n (Pm ω) (st ω) (rl ω) D ∧
          holeGen p (st ω).labels D = n - k}, (1 + ((dt ω).nl k D).w x)) :=
      hasMeasVersion_finprod_mem_listing (hPG k hkn)
        (F := fun D ω x => 1 + ((dt ω).nl k D).w x)
        fun j => (HasMeasVersion.of_measurable measurable_const).add (hW k hkn j)
    refine ⟨(hprod.mul hr).congr fun ω => ?_, ?_⟩
    · exact ((hdat ω).2.2.2.2.2.2.2 k hkn).2.1.symm
    · have hsum := hasMeasVersion_finsum_mem_listing (hPG k hkn)
        (F := fun D ω x => ((dt ω).nl k D).P x) (hP k hkn)
      exact ((hprod.smul hh).add hsum).congr fun ω => ((hdat ω).2.2.2.2.2.2.2 k hkn).2.2.symm

/-- **The loop fields are measurable random fields**, being continuous. -/
theorem measField_genLoop
    (hcont : ∀ ω, ∀ g ≤ n - 8, Continuous ((dt ω).rhoSeq g) ∧ Continuous ((dt ω).hSeq g))
    {g : ℕ} (hg : g ≤ n - 8)
    (h : HasMeasVersion volume (fun ω x => (dt ω).rhoSeq g x) ∧
      HasMeasVersion volume (fun ω x => (dt ω).hSeq g x)) :
    MeasField (fun ω x => (dt ω).rhoSeq g x) ∧ MeasMatField (fun ω x => (dt ω).hSeq g x) :=
  ⟨MeasField.of_hasMeasVersion h.1 fun ω => (hcont ω g hg).1.locallyIntegrable,
    MeasMatField.of_hasMeasVersion h.2 fun ω i j =>
      (((continuous_apply j).comp ((continuous_apply i).comp (hcont ω g hg).2)).locallyIntegrable)⟩

/-- **The update pair is a measurable random field pair**, jointly measurable in `(ω, x)`. -/
theorem measField_update_pair (upd : Ω → FieldPair d)
    (hcont : ∀ ω, ∀ g ≤ n - 8, Continuous ((dt ω).rhoSeq g) ∧ Continuous ((dt ω).hSeq g))
    (hrep : ∀ ω, (upd ω).IsRepresentative)
    (hrho : ∀ ω, (upd ω).rho =ᵐ[volume] (dt ω).rhoSeq (n - 8))
    (hh : ∀ ω, (upd ω).h =ᵐ[volume] (dt ω).hSeq (n - 8))
    (hloop : HasMeasVersion volume (fun ω x => (dt ω).rhoSeq (n - 8) x) ∧
      HasMeasVersion volume (fun ω x => (dt ω).hSeq (n - 8) x)) :
    MeasField (fun ω x => (upd ω).rho x) ∧ MeasMatField (fun ω x => (upd ω).h x) ∧
      Measurable (Function.uncurry fun ω x => (upd ω).rho x) ∧
      Measurable (Function.uncurry fun ω x => (upd ω).h x) := by
  obtain ⟨hr, hm⟩ := measField_genLoop n hcont le_rfl hloop
  have hr' : MeasField (fun ω x => (upd ω).rho x) := hr.congr fun ω => (hrho ω).symm
  have hm' : MeasMatField (fun ω x => (upd ω).h x) := hm.congr fun ω => (hh ω).symm
  exact ⟨hr', hm', measurable_uncurry_rho_of_continuous hr' fun ω => (hrep ω).1,
    measurable_uncurry_h_of_continuous hm' fun ω => (hrep ω).2.1⟩

/-- **The local integrals of the update pair are measurable** (the hypothesis `hmeas` of
`isLocalFieldPair_of_determined`). -/
theorem measurable_localIntegrals_update (upd : Ω → FieldPair d)
    (hcont : ∀ ω, ∀ g ≤ n - 8, Continuous ((dt ω).rhoSeq g) ∧ Continuous ((dt ω).hSeq g))
    (hrep : ∀ ω, (upd ω).IsRepresentative)
    (hrho : ∀ ω, (upd ω).rho =ᵐ[volume] (dt ω).rhoSeq (n - 8))
    (hh : ∀ ω, (upd ω).h =ᵐ[volume] (dt ω).hSeq (n - 8))
    (hloop : HasMeasVersion volume (fun ω x => (dt ω).rhoSeq (n - 8) x) ∧
      HasMeasVersion volume (fun ω x => (dt ω).hSeq (n - 8) x))
    (U : Set (PDE.Vec d)) : Measurable fun ω => localIntegrals U (upd ω).values :=
  have h := measField_update_pair n upd hcont hrep hrho hh hloop
  measurable_localIntegrals_values h.1 h.2.1 U

end IsotropicDrift.Proofs.UpdateMeasStep

end
