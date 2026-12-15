/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateAMeas.SubstepData
import IsotropicDrift.Proofs.UpdateMeasPatch.Instance
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateNonlinear.PassHole
import IsotropicDrift.Proofs.UpdateMeasStep.TrialCoeff
import IsotropicDrift.Proofs.UpdateMeasurable.DataFields

/-!
# The compact corrections of a stage are measurable (Section 11)

The measurability of `l.patch` for a random hole of a random admissible hierarchy
(`measurable_patchOut_of_hierarchy` and its nonlinear variant) applied to the two families of
corrections of `d.update`: the linear corrections of substep `ν` on the selected holes, given
that `f_ν` is measurable (`uam_lin_patch`), and the nonlinear corrections of generation `g` on
the passing holes, given that `(ρ_g, h_g)` is measurable (`uam_nl_patch`).  The corrections are
measurable on the event that the listed hole is selected, resp. passing of that generation.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Foundations.PatchA IsotropicDrift.Proofs.UpdateMeasGeometry
  IsotropicDrift.Proofs.UpdateMeasStep IsotropicDrift.Proofs.UpdateMeasPatch PDE
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateAMeas

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {p : ConstructionParams d} {n : ℕ}
  {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (Vec d)} {sg : Ω → ℝ}
  {D : ℕ → Ω → Hole d} {J : Ω → Set ℕ}

/-- A measurable version of a field which is locally integrable in every realization gives a
measurable random vector field. -/
private theorem uam_measVecField_of_memLp (hd : 0 < d) {F : Ω → Vec d → Vec d}
    (hF : HasMeasVersion volume F)
    (hL : ∀ ω, ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K (F ω)) :
    MeasVecField F := by
  refine MeasVecField.of_hasMeasVersion hF fun ω i => ?_
  rw [locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  exact memLp_one_iff_integrable.1 ((hL ω K hK i).mono_exponent h1)

/-- A function with `L^{2d}` global norm which has a measurable version is a measurable random
field. -/
private theorem uam_measField_of_memLp (hd : 0 < d) {F : Ω → Vec d → ℝ}
    (hF : HasMeasVersion volume F) (hL : ∀ ω, MemLp (F ω) (2 * d : ℕ) volume) :
    MeasField F :=
  MeasField.of_hasMeasVersion hF fun ω =>
    (hL ω).locallyIntegrable (by exact_mod_cast (show 1 ≤ 2 * d by omega))

private theorem uam_measVecField_of_memLp_univ (hd : 0 < d) {F : Ω → Vec d → Vec d}
    (hF : HasMeasVersion volume F) (hL : ∀ ω, VecMemLp (2 * d : ℕ) univ (F ω)) :
    MeasVecField F :=
  uam_measVecField_of_memLp hd hF fun ω K _ i =>
    (hL ω i).mono_measure (Measure.restrict_mono_set _ (subset_univ K))

/-- A listed hole is a hole of the stage. -/
private theorem uam_mem_holes (hl : IsListing D J (fun ω => holes p (st ω).labels)) {j : ℕ} {ω : Ω}
    (hj : j ∈ J ω) : D j ω ∈ holes p (st ω).labels := by
  rw [← hl.image_eq ω]
  exact ⟨j, hj, rfl⟩

/-- **The linear corrections of substep `ν`** on the selected holes are measurable, given that
`f_ν` is, at all large scales. -/
theorem uam_lin_patch (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ)
      {Ω : Type} [MeasurableSpace Ω] (n : ℕ) (rl : Ω → Realization d) (st : Ω → State d)
      (Pm : Ω → Set (Vec d)) (sg : Ω → ℝ) (dt : Ω → UpdateData d) (κ : KitConstants d)
      (kit : Kit d),
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      UamData p n rl st Pm sg → UamGeom p n st → SubLocScales κ p kit →
      (∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω)) →
      ∀ ν < nSub d,
      (∀ ω, ∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc
        (gNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν)) →
      ∀ (D : ℕ → Ω → Hole d) (J : Ω → Set ℕ), UamHoles p st D J →
      MeasVecField (fun ω x => (dt ω).f ν x) → ∀ j,
      let Ev : Set Ω := {ω | j ∈ J ω ∧ IsSelectedHole p n (Pm ω) (st ω) (rl ω) (D j ω)}
      HasMeasVersion volume (fun ω : Ev => fun x => ((dt ω).lin ν (D j ω)).E x) ∧
        HasMeasVersion volume (fun ω : Ev => fun x => ((dt ω).lin ν (D j ω)).w x) ∧
        HasMeasVersion volume (fun ω : Ev => fun x => ((dt ω).lin ν (D j ω)).P x) := by
  refine ForHierarchyScales.mono (measurable_patchOut_of_hierarchy.{0} hd) ?_
  intro K α S h_patch E η Lam Ω _ n rl st Pm sg dt κ kit p M G F hdat ν hν hgNu D J H hf j Ev
  have hd0 : 0 < d := by omega
  obtain ⟨hg, hdata⟩ := uam_substep_data M G F hd0 hdat hν hf
  obtain ⟨hv, hdv, hxi⟩ := hdata (D j) (H.center j) (H.carrier j)
  have hsel : ∀ ω : Ev, D j ω.1 ∈ selectedHoles p n (Pm ω.1) (st ω.1) (rl ω.1) := fun ω => ω.2.2
  have hout : ∀ ω : Ev, IsPatchOut p kit n (st ω.1).labels 0 (D j ω.1) ((st ω.1).coeff (rl ω.1))
      (gNu p kit (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν)
      (vLin p (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν (D j ω.1))
      (dvLin p (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν (D j ω.1))
      (xiLin p kit (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν (D j ω.1))
      ((dt ω.1).lin ν (D j ω.1)) := fun ω =>
    ((hdat ω.1).2.2.2.2.1 ν hν).2.2.2.1 (D j ω.1) (hsel ω)
  have hPD := fun ω : Ev => ((isPatchOut_iff ..).1 (hout ω)).1
  have hX : ∀ ω : Ev, PatchCtx κ p kit n (st ω.1).labels 0 (D j ω.1)
      ((st ω.1).coeff (rl ω.1)) := by
    intro ω
    have hD : D j ω.1 ∈ holes p (st ω.1).labels := uam_mem_holes H.listing ω.2.1
    obtain ⟨hDo, -, hR, -⟩ := (F.geom n (st ω.1) (M.adm ω.1)).hole _ hD
    exact F.patchCtx 1 le_rfl n _ (M.adm ω.1) (D j ω.1) hD 0 (Or.inl rfl) (rl ω.1).a _ _ _ _
      (patchHyp_of_state hd le_rfl (M.real ω.1) M.one_le_lam M.lam_le (M.rep ω.1) (M.pos ω.1)
        (M.skew ω.1) (M.off ω.1) hDo hR fun x hx => ((hsel ω).2.2.2 x hx).1)
  have h := h_patch (Ω := Ev) κ p kit n 0 (fun ω => (st ω.1).labels) (fun ω => M.adm ω.1)
    (M.labels.comp measurable_subtype_coe) (Or.inl rfl) (fun ω => D j ω.1)
    (fun ω => uam_mem_holes H.listing ω.2.1) ((H.center j).comp measurable_subtype_coe)
    ((H.radius j).comp measurable_subtype_coe) (fun ω => (st ω.1).coeff (rl ω.1))
    (fun ω => gNu p kit (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν)
    (fun ω => dvLin p (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν (D j ω.1))
    (fun ω => xiLin p kit (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν (D j ω.1))
    (fun ω => vLin p (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν (D j ω.1))
    (fun ω => (dt ω.1).lin ν (D j ω.1)) hX hPD hout (measMatField_subtype M.coeff)
    (uam_measVecField_of_memLp hd0 (hg.subtype Ev) fun ω => hgNu ω.1)
    (uam_measField_of_memLp hd0 (hv.subtype Ev) fun ω => (hPD ω).2.1)
    (uam_measVecField_of_memLp_univ hd0 (hdv.subtype Ev) fun ω => (hPD ω).2.2.2.1)
    (uam_measVecField_of_memLp_univ hd0 (hxi.subtype Ev) fun ω => (hPD ω).2.2.2.2.1)
  exact ⟨h.2.2, h.1.hasMeasVersion, h.2.1.hasMeasVersion⟩

/-- `𝐯 = ρ_g Δb_n` is a measurable random vector field if `ρ_g` is continuous with a measurable
version. -/
private theorem uam_measVecField_datum (M : UamData p n rl st Pm sg)
    (hb1 : MeasVecField fun ω x => (rl ω).b (p.S.m (n + 1)) x) {ρ : Ω → Vec d → ℝ}
    (hρ : MeasField ρ) (hρc : ∀ ω, Continuous (ρ ω)) :
    MeasVecField fun ω x => ρ ω x • deltaB p n (rl ω) x := by
  intro i
  have hb : MeasField fun ω x => deltaB p n (rl ω) x i := by
    refine ((hb1 i).sub (M.b0 i)).congr fun ω => Filter.Eventually.of_forall fun x => ?_
    simp [deltaB]
  have h := hρ.hasMeasVersion.mul hb.hasMeasVersion
  refine MeasField.of_hasMeasVersion (h.congr fun ω => Filter.Eventually.of_forall fun x => ?_)
    fun ω => ?_
  · simp
  · have h2 := (hb.locallyIntegrable ω).locallyIntegrableOn univ
    have h3 := h2.continuousOn_smul isOpen_univ.isLocallyClosed (hρc ω).continuousOn
    rw [locallyIntegrableOn_univ] at h3
    exact h3

/-- **The nonlinear corrections of generation `g`** on the passing holes are measurable, given
that `(ρ_g, h_g)` is, at all large scales. -/
theorem uam_nl_patch (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ)
      {Ω : Type} [MeasurableSpace Ω] (n : ℕ) (rl : Ω → Realization d) (st : Ω → State d)
      (Pm : Ω → Set (Vec d)) (sg : Ω → ℝ) (dt : Ω → UpdateData d) (κ : KitConstants d)
      (kit : Kit d),
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      UamData p n rl st Pm sg → SubLocScales κ p kit →
      (∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω)) →
      MeasVecField (fun ω x => (rl ω).b (p.S.m (n + 1)) x) →
      (∀ ω, ∀ g ≤ n - 8, Continuous ((dt ω).rhoSeq g) ∧ Continuous ((dt ω).hSeq g)) →
      (∀ ω, ∀ g < n - 8, ∀ D : Hole d,
        IsPassingHole p n (Pm ω) (st ω) (rl ω) D → holeGen p (st ω).labels D = n - g →
        ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
          PatchHyp p 1 n (st ω).labels 2 D (rl ω).a ((dt ω).rhoSeq g) Dρ ((dt ω).hSeq g) Dh) →
      ∀ (D : ℕ → Ω → Hole d) (J : Ω → Set ℕ), UamHoles p st D J →
      ∀ g < n - 8, HasMeasVersion volume (fun ω x => (dt ω).rhoSeq g x) →
      HasMeasVersion volume (fun ω x => (dt ω).hSeq g x) → ∀ j,
      let Ev : Set Ω := {ω | j ∈ J ω ∧ IsPassingHole p n (Pm ω) (st ω) (rl ω) (D j ω) ∧
        holeGen p (st ω).labels (D j ω) = n - g}
      HasMeasVersion volume (fun ω : Ev => fun x => ((dt ω).nl g (D j ω)).w x) ∧
        HasMeasVersion volume (fun ω : Ev => fun x => ((dt ω).nl g (D j ω)).P x) := by
  refine ForHierarchyScales.mono (measurable_patchOut_nonlinear_of_hierarchy.{0} hd) ?_
  intro K α S h_patch E η Lam Ω _ n rl st Pm sg dt κ kit p M F hdat hb1 hcont h_pass D J H g hg
    hρ hh j Ev
  have hρf : MeasField (fun ω x => (dt ω).rhoSeq g x) :=
    MeasField.of_hasMeasVersion hρ fun ω => (hcont ω g hg.le).1.locallyIntegrable
  have hhf : MeasMatField (fun ω x => (dt ω).hSeq g x) :=
    MeasMatField.of_hasMeasVersion hh fun ω i k =>
      ((continuous_apply k).comp ((continuous_apply i).comp
        (hcont ω g hg.le).2)).locallyIntegrable
  have hc : MeasMatField (fun ω x =>
      gaugedCoeff (rl ω).a ((dt ω).rhoSeq g) ((dt ω).hSeq g) x) :=
    measMatField_state_coeff (rl := rl)
      (st := fun ω => ⟨⟨(dt ω).rhoSeq g, 0, (dt ω).hSeq g, fun _ _ => 0⟩, ∅, ∅⟩) hρf hhf M.a
      fun ω i k K _ => ⟨p.Lam, ae_restrict_of_ae
        ((Proofs.UpdateMeasurable.ae_abs_realSpace_a_le M.one_le_lam ⟨rl ω, M.real ω⟩ i k).mono
          fun x hx => by rwa [Real.norm_eq_abs])⟩
  have hvv := uam_measVecField_datum M hb1 hρf fun ω => (hcont ω g hg.le).1
  have hD : ∀ ω : Ev, D j ω.1 ∈ holes p (st ω.1).labels := fun ω =>
    uam_mem_holes H.listing ω.2.1
  have hex : ∀ ω : Ev, ∃ (u : Vec d → ℝ) (Du : Vec d → Vec d),
      IsDirichletSolution (eBall (D j ω.1).rootCenter (1.8 * (D j ω.1).rootRadius))
        (fun x => (gaugedCoeff (rl ω.1).a ((dt ω.1).rhoSeq g) ((dt ω.1).hSeq g) x).transpose)
        (vecIndicator (D j ω.1).carrier
          (fun x => u x • ((dt ω.1).rhoSeq g x • deltaB p n (rl ω.1) x)))
        (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du ∧
      IsPatchOut p kit n (st ω.1).labels 2 (D j ω.1)
        (gaugedCoeff (rl ω.1).a ((dt ω.1).rhoSeq g) ((dt ω.1).hSeq g))
        (fun x => u x • ((dt ω.1).rhoSeq g x • deltaB p n (rl ω.1) x)) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) ((dt ω.1).nl g (D j ω.1)) := fun ω =>
    ((hdat ω.1).2.2.2.2.2.2.2 g hg).1 (D j ω.1) ⟨ω.2.2.1, ω.2.2.2⟩
  choose u Du hsol hout using hex
  have hX : ∀ ω : Ev, PatchCtx κ p kit n (st ω.1).labels 2 (D j ω.1)
      (gaugedCoeff (rl ω.1).a ((dt ω.1).rhoSeq g) ((dt ω.1).hSeq g)) := by
    intro ω
    obtain ⟨Dρ, Dh, hP⟩ := h_pass ω.1 g hg (D j ω.1) ω.2.2.1 ω.2.2.2
    exact F.patchCtx 1 le_rfl n _ (M.adm ω.1) (D j ω.1) (hD ω) 2 (Or.inr rfl) _ _ _ _ _ hP
  have hvvL : ∀ ω : Ev, VecMemLp (2 * d : ℕ) (D j ω.1).carrier
      (fun x => (dt ω.1).rhoSeq g x • deltaB p n (rl ω.1) x) := by
    intro ω
    obtain ⟨hDo, -, hR, -, hDB, -⟩ := (F.geom n (st ω.1) (M.adm ω.1)).hole _ (hD ω)
    exact datum_memLp (M.real ω.1) hR hDo.measurableSet
      (hDB.trans (eBall_subset_eBall (by linarith only [hR]))) (hcont ω.1 g hg.le).1
  have h := h_patch (Ω := Ev) κ p kit n 2 (fun ω => (st ω.1).labels) (fun ω => M.adm ω.1)
    (M.labels.comp measurable_subtype_coe) (Or.inr rfl) (fun ω => D j ω.1) hD
    ((H.center j).comp measurable_subtype_coe) ((H.radius j).comp measurable_subtype_coe)
    (fun ω => gaugedCoeff (rl ω.1).a ((dt ω.1).rhoSeq g) ((dt ω.1).hSeq g))
    (fun ω x => (dt ω.1).rhoSeq g x • deltaB p n (rl ω.1) x) u Du
    (fun ω => (dt ω.1).nl g (D j ω.1)) hX hvvL hsol hout (measMatField_subtype hc)
    (measVecField_subtype hvv)
  exact ⟨h.2.1.hasMeasVersion, h.2.2.1.hasMeasVersion⟩

end IsotropicDrift.Proofs.UpdateAMeas

end
