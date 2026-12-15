/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateAMeas.SubstepData
import IsotropicDrift.Proofs.UpdateMeasStep.Generations

/-!
# The recursion of `d.update` is measurable, given the compact corrections (Section 11)

`uam_substeps_measurable`: the induction over the substeps `ν < n_sub`; `uam_update_measurable`:
then over the generation loop `g < n - 8`.  The compact corrections enter in the order in which
they are solved: those of substep `ν` are used only after `f_ν` is known to be measurable, those
of generation `g` only after `(ρ_g, h_g)` is.  These two inputs are discharged by the
measurability of the corrections of `l.patch`.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Proofs.UpdateMeasGeometry IsotropicDrift.Proofs.UpdateMeasStep PDE

namespace IsotropicDrift.Proofs.UpdateAMeas

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {p : ConstructionParams d} {n : ℕ}
  {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d} {κ : KitConstants d} {kit : Kit d}

/-- **The substep recursion is measurable**: every residual `f_ν`, `ν ≤ n_sub`, and the outputs of
every substep, from the measurability of the linear corrections at each substep given measurable
`f_ν`.  The drift `b_{m_{n+1}}` is not read. -/
theorem uam_substeps_measurable (M : UamData p n rl st Pm sg) (G : UamGeom p n st)
    (F : SubLocScales κ p kit) (hd : 0 < d)
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω))
    {D : ℕ → Ω → Hole d} {J : Ω → Set ℕ} (H : UamHoles p st D J)
    (h_lin : ∀ ν < nSub d, MeasVecField (fun ω x => (dt ω).f ν x) → ∀ j,
        let E : Set Ω := {ω | j ∈ J ω ∧ IsSelectedHole p n (Pm ω) (st ω) (rl ω) (D j ω)}
        HasMeasVersion volume (fun ω : E => fun x => ((dt ω).lin ν (D j ω)).E x) ∧
          HasMeasVersion volume (fun ω : E => fun x => ((dt ω).lin ν (D j ω)).w x) ∧
          HasMeasVersion volume (fun ω : E => fun x => ((dt ω).lin ν (D j ω)).P x)) :
    (∀ ν ≤ nSub d, MeasVecField (fun ω x => (dt ω).f ν x)) ∧
      ∀ ν < nSub d, SubstepOut p kit n (rl := rl) (st := st) (Pm := Pm) (sg := sg) (dt := dt) ν :=
  measVecField_f_all p kit n (measVecField_f_zero p kit n hdat M.res (M.cut_graph G))
    fun _ hν hf => uam_substep_out M G F hd hdat hν hf H.listing H.carrier
      fun j => (h_lin _ hν hf j).1

/-- **The recursion of the update is measurable**: every substep residual `f_ν`, and the pair
`(ρ'_{n+1}, h'_{n+1})` with its local integrals, from the measurability of the compact corrections
at each substep and at each generation, given measurable incoming data. -/
theorem uam_update_measurable (M : UamData p n rl st Pm sg) (G : UamGeom p n st)
    (F : SubLocScales κ p kit) (hd : 0 < d)
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω))
    (hb1 : HasMeasVersion volume (fun ω x => (rl ω).b (p.S.m (n + 1)) x))
    (upd : Ω → FieldPair d) (hrep : ∀ ω, (upd ω).IsRepresentative)
    (hrho : ∀ ω, (upd ω).rho =ᵐ[volume] (dt ω).rhoSeq (n - 8))
    (hh : ∀ ω, (upd ω).h =ᵐ[volume] (dt ω).hSeq (n - 8))
    (hcont : ∀ ω, ∀ g ≤ n - 8, Continuous ((dt ω).rhoSeq g) ∧ Continuous ((dt ω).hSeq g))
    {D : ℕ → Ω → Hole d} {J : Ω → Set ℕ} (H : UamHoles p st D J)
    (h_lin : ∀ ν < nSub d, MeasVecField (fun ω x => (dt ω).f ν x) → ∀ j,
        let E : Set Ω := {ω | j ∈ J ω ∧ IsSelectedHole p n (Pm ω) (st ω) (rl ω) (D j ω)}
        HasMeasVersion volume (fun ω : E => fun x => ((dt ω).lin ν (D j ω)).E x) ∧
          HasMeasVersion volume (fun ω : E => fun x => ((dt ω).lin ν (D j ω)).w x) ∧
          HasMeasVersion volume (fun ω : E => fun x => ((dt ω).lin ν (D j ω)).P x))
    (h_nl : ∀ g < n - 8, HasMeasVersion volume (fun ω x => (dt ω).rhoSeq g x) →
        HasMeasVersion volume (fun ω x => (dt ω).hSeq g x) → ∀ j,
        let E : Set Ω := {ω | j ∈ J ω ∧ IsPassingHole p n (Pm ω) (st ω) (rl ω) (D j ω) ∧
          holeGen p (st ω).labels (D j ω) = n - g}
        HasMeasVersion volume (fun ω : E => fun x => ((dt ω).nl g (D j ω)).w x) ∧
          HasMeasVersion volume (fun ω : E => fun x => ((dt ω).nl g (D j ω)).P x)) :
    MeasField (fun ω x => (upd ω).rho x) ∧ MeasMatField (fun ω x => (upd ω).h x) ∧
      ∀ U : Set (Vec d), Measurable fun ω => localIntegrals U (upd ω).values := by
  -- the substeps
  have hsub := uam_substeps_measurable M G F hd hdat H h_lin
  have hlin := fun ν (hν : ν < nSub d) => h_lin ν hν (hsub.1 ν hν.le)
  -- the linear pair
  have hlSel := isListing_selectedHoles p n H.listing (fun j ω _ => (H.carrier j).isOpen ω)
    (fun j => (H.carrier j).measurableSet_graph) M.mask_open M.mask_graph M.res M.rho
    M.rho_cont
  have hchi := hasMeasVersion_chiLin p kit n hsub.2 hlSel fun ν hν j => (hlin ν hν j).2.1
  have hρ0 := hasMeasVersion_rhoLin p n hchi M.rho
  have hh0 := hasMeasVersion_hLin p kit n hsub.2 hlSel (fun ν hν j => (hlin ν hν j).2.2) hchi
    M.h
  -- the generation loop
  have hPG : ∀ g, IsListing D (fun ω => {j | j ∈ J ω ∧
        IsPassingHole p n (Pm ω) (st ω) (rl ω) (D j ω) ∧
        holeGen p (st ω).labels (D j ω) = n - g})
      (fun ω => {D' | IsPassingHole p n (Pm ω) (st ω) (rl ω) D' ∧
        holeGen p (st ω).labels D' = n - g}) := fun g =>
    isListing_passingHoles p n g H.listing (fun j ω _ => (H.carrier j).isOpen ω)
      (fun j => (H.carrier j).measurableSet_graph) M.mask_open M.mask_graph M.res M.rho
      M.rho_cont H.radius M.b0.hasMeasVersion hb1 H.gen
  have hloop : ∀ g ≤ n - 8, HasMeasVersion volume (fun ω x => (dt ω).rhoSeq g x) ∧
      HasMeasVersion volume (fun ω x => (dt ω).hSeq g x) := by
    intro g
    induction g with
    | zero =>
      intro _
      exact ⟨hρ0.congr fun ω => ((hdat ω).2.2.2.2.2.1).symm,
        hh0.congr fun ω => ((hdat ω).2.2.2.2.2.2.1).symm⟩
    | succ k ih =>
      intro hk
      obtain ⟨hr, hhk⟩ := ih (by omega)
      have hkn : k < n - 8 := by omega
      have hnl := h_nl k hkn hr hhk
      have hprod : HasMeasVersion volume (fun ω x =>
          ∏ᶠ D' ∈ {D' | IsPassingHole p n (Pm ω) (st ω) (rl ω) D' ∧
            holeGen p (st ω).labels D' = n - k}, (1 + ((dt ω).nl k D').w x)) :=
        hasMeasVersion_finprod_mem_listing (hPG k)
          (F := fun D' ω x => 1 + ((dt ω).nl k D').w x)
          fun j => (HasMeasVersion.of_measurable measurable_const).add (hnl j).1
      refine ⟨(hprod.mul hr).congr fun ω => ?_, ?_⟩
      · exact ((hdat ω).2.2.2.2.2.2.2 k hkn).2.1.symm
      · have hsum := hasMeasVersion_finsum_mem_listing (hPG k)
          (F := fun D' ω x => ((dt ω).nl k D').P x) fun j => (hnl j).2
        exact ((hprod.smul hhk).add hsum).congr fun ω =>
          ((hdat ω).2.2.2.2.2.2.2 k hkn).2.2.symm
  have hlast := hloop (n - 8) le_rfl
  have hpair := measField_update_pair n upd hcont hrep hrho hh hlast
  exact ⟨hpair.1, hpair.2.1,
    fun U => measurable_localIntegrals_update n upd hcont hrep hrho hh hlast U⟩

end IsotropicDrift.Proofs.UpdateAMeas

end
