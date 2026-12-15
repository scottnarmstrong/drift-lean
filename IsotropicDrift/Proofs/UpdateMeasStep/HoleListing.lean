/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.SelectedEvents
public import IsotropicDrift.Proofs.UpdateMeasStep.Listing
public import IsotropicDrift.Proofs.UpdateMeasStep.SubtypeFields

/-!
# The selected holes form a measurable listing (Section 11)

From a measurable listing `(D_j, S)` of the holes `𝒟_n` (open carriers with measurable graphs on the
event `j ∈ S ω`, the form in which they are listed), the selected holes `selectedHoles p n Pm st ω`
are listed by the sub-index set `{j ∈ S ω | IsSelectedHole (D_j ω)}` of measurable events.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (n : ℕ)
  {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)}

/-- **The selected holes are listed measurably.** -/
theorem isListing_selectedHoles {ι : Type*} {Dℓ : ι → Ω → Hole d} {SH : Ω → Set ι}
    (hl : IsListing Dℓ SH (fun ω => holes p (st ω).labels))
    (hDo : ∀ j ω, j ∈ SH ω → IsOpen (Dℓ j ω).carrier)
    (hDg : ∀ j, MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (Dℓ j q.1).carrier})
    (hPo : ∀ ω, IsOpen (Pm ω)) (hPg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Pm q.1})
    (hres : MeasVecField (fun ω x => (st ω).residual (rl ω) (p.S.m n) x))
    (hρ : MeasField (fun ω x => (st ω).fields.rho x))
    (hρc : ∀ ω, Continuous (st ω).fields.rho) :
    IsListing Dℓ
      (fun ω => {j | j ∈ SH ω ∧ IsSelectedHole p n (Pm ω) (st ω) (rl ω) (Dℓ j ω)})
      (fun ω => selectedHoles p n (Pm ω) (st ω) (rl ω)) := by
  have hmemH : ∀ j ω, j ∈ SH ω → Dℓ j ω ∈ holes p (st ω).labels := fun j ω hj => by
    rw [← hl.image_eq ω]
    exact ⟨j, hj, rfl⟩
  have h := hl.filter (fun ω D => Disjoint D.carrier (Pm ω) ∧
      (∀ᵐ x ∂volume.restrict D.carrier, (st ω).residual (rl ω) (p.S.m n) x = 0) ∧
      ∀ x ∈ D.carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ (st ω).fields.rho x ∧
        (st ω).fields.rho x ≤ p.S.r n ^ (p.K.delta1 p.α)) (fun j => by
    have hE := hl.measurableSet j
    have hcore := measurableSet_selectedCore p n (st := fun ω : {ω | j ∈ SH ω} => st ω.1)
      (rl := fun ω : {ω | j ∈ SH ω} => rl ω.1) (Pm := fun ω : {ω | j ∈ SH ω} => Pm ω.1)
      (D := fun ω : {ω | j ∈ SH ω} => Dℓ j ω.1) (fun ω => hDo j ω.1 ω.2)
      ((hDg j).preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (fun ω => hPo ω.1)
      (hPg.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (measVecField_subtype hres) (measField_subtype hρ) (fun ω => hρc ω.1)
    have := hE.subtype_image hcore
    convert this using 1
    ext ω
    simp only [mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hj, hc⟩
      exact ⟨hj, hc⟩
    · rintro ⟨hj, hc⟩
      exact ⟨hj, hc⟩)
  have hS : (fun ω => {j | j ∈ SH ω ∧ IsSelectedHole p n (Pm ω) (st ω) (rl ω) (Dℓ j ω)}) =
      fun ω => {j | j ∈ SH ω ∧ (Disjoint (Dℓ j ω).carrier (Pm ω) ∧
      (∀ᵐ x ∂volume.restrict (Dℓ j ω).carrier, (st ω).residual (rl ω) (p.S.m n) x = 0) ∧
      ∀ x ∈ (Dℓ j ω).carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ (st ω).fields.rho x ∧
        (st ω).fields.rho x ≤ p.S.r n ^ (p.K.delta1 p.α))} := by
    funext ω
    ext j
    constructor
    · rintro ⟨hj, _, hc⟩
      exact ⟨hj, hc⟩
    · rintro ⟨hj, hc⟩
      exact ⟨hj, hmemH j ω hj, hc⟩
  have hA : (fun ω => selectedHoles p n (Pm ω) (st ω) (rl ω)) = fun ω => {a ∈ holes p (st ω).labels |
      Disjoint a.carrier (Pm ω) ∧
      (∀ᵐ x ∂volume.restrict a.carrier, (st ω).residual (rl ω) (p.S.m n) x = 0) ∧
      ∀ x ∈ a.carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ (st ω).fields.rho x ∧
        (st ω).fields.rho x ≤ p.S.r n ^ (p.K.delta1 p.α)} := by
    funext ω
    ext a
    constructor
    · intro ha
      exact ⟨ha.1, ha.2⟩
    · rintro ⟨ha, hc⟩
      exact ⟨ha, hc⟩
  rw [hS, hA]
  exact h

/-- **The passing holes of root generation `n - g` are listed measurably** (Section 11). -/
theorem isListing_passingHoles {ι : Type*} {Dℓ : ι → Ω → Hole d} {SH : Ω → Set ι} (g : ℕ)
    (hl : IsListing Dℓ SH (fun ω => holes p (st ω).labels))
    (hDo : ∀ j ω, j ∈ SH ω → IsOpen (Dℓ j ω).carrier)
    (hDg : ∀ j, MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (Dℓ j q.1).carrier})
    (hPo : ∀ ω, IsOpen (Pm ω)) (hPg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Pm q.1})
    (hres : MeasVecField (fun ω x => (st ω).residual (rl ω) (p.S.m n) x))
    (hρ : MeasField (fun ω x => (st ω).fields.rho x))
    (hρc : ∀ ω, Continuous (st ω).fields.rho)
    (hrad : ∀ j, Measurable fun ω => (Dℓ j ω).rootRadius)
    (hb0 : HasMeasVersion volume (fun ω x => (rl ω).b (p.S.m n) x))
    (hb1 : HasMeasVersion volume (fun ω x => (rl ω).b (p.S.m (n + 1)) x))
    (hgen : ∀ j, Measurable fun ω => holeGen p (st ω).labels (Dℓ j ω)) :
    IsListing Dℓ
      (fun ω => {j | j ∈ SH ω ∧ IsPassingHole p n (Pm ω) (st ω) (rl ω) (Dℓ j ω) ∧
        holeGen p (st ω).labels (Dℓ j ω) = n - g})
      (fun ω => {D | IsPassingHole p n (Pm ω) (st ω) (rl ω) D ∧
        holeGen p (st ω).labels D = n - g}) := by
  have hmemH : ∀ j ω, j ∈ SH ω → Dℓ j ω ∈ holes p (st ω).labels := fun j ω hj => by
    rw [← hl.image_eq ω]
    exact ⟨j, hj, rfl⟩
  let Q : Ω → Hole d → Prop := fun ω a =>
    (Disjoint a.carrier (Pm ω) ∧
      (∀ᵐ x ∂volume.restrict a.carrier, (st ω).residual (rl ω) (p.S.m n) x = 0) ∧
      ∀ x ∈ a.carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ (st ω).fields.rho x ∧
        (st ω).fields.rho x ≤ p.S.r n ^ (p.K.delta1 p.α)) ∧
    (ENNReal.ofReal (2 * p.S.r n ^ (2 * p.K.delta1 p.α) * a.rootRadius) *
        vecAvgLpNorm (2 * d : ℕ) a.carrier
          (fun x => (st ω).fields.rho x • deltaB p n (rl ω) x) ≤
      ENNReal.ofReal (9 / 10 ^ 6 * p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n)) ∧
    holeGen p (st ω).labels a = n - g
  have h := hl.filter Q (fun j => by
    have hE := hl.measurableSet j
    have hcore := measurableSet_selectedCore p n (st := fun ω : {ω | j ∈ SH ω} => st ω.1)
      (rl := fun ω : {ω | j ∈ SH ω} => rl ω.1) (Pm := fun ω : {ω | j ∈ SH ω} => Pm ω.1)
      (D := fun ω : {ω | j ∈ SH ω} => Dℓ j ω.1) (fun ω => hDo j ω.1 ω.2)
      ((hDg j).preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (fun ω => hPo ω.1)
      (hPg.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (measVecField_subtype hres) (measField_subtype hρ) (fun ω => hρc ω.1)
    have hineq := measurableSet_passIneq p n (st := fun ω : {ω | j ∈ SH ω} => st ω.1)
      (rl := fun ω : {ω | j ∈ SH ω} => rl ω.1) (D := fun ω : {ω | j ∈ SH ω} => Dℓ j ω.1)
      ((hDg j).preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (measField_subtype hρ) ((hrad j).comp measurable_subtype_coe) (hb0.subtype _)
      (hb1.subtype _)
    have hg := (hgen j).comp (measurable_subtype_coe (p := fun ω => j ∈ SH ω))
      (measurableSet_singleton (n - g))
    have := hE.subtype_image (hcore.inter (hineq.inter hg))
    convert this using 1
    ext ω
    simp only [mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right, exists_eq_right,
      mem_inter_iff, mem_preimage, mem_singleton_iff, Q]
    constructor
    · rintro ⟨hj, hc⟩
      exact ⟨hj, hc⟩
    · rintro ⟨hj, hc⟩
      exact ⟨hj, hc⟩)
  have hS : (fun ω => {j | j ∈ SH ω ∧ IsPassingHole p n (Pm ω) (st ω) (rl ω) (Dℓ j ω) ∧
        holeGen p (st ω).labels (Dℓ j ω) = n - g}) =
      fun ω => {j | j ∈ SH ω ∧ Q ω (Dℓ j ω)} := by
    funext ω
    ext j
    constructor
    · rintro ⟨hj, ⟨⟨_, hc⟩, hi⟩, hg⟩
      exact ⟨hj, hc, hi, hg⟩
    · rintro ⟨hj, hc, hi, hg⟩
      exact ⟨hj, ⟨⟨hmemH j ω hj, hc⟩, hi⟩, hg⟩
  have hA : (fun ω => {D | IsPassingHole p n (Pm ω) (st ω) (rl ω) D ∧
        holeGen p (st ω).labels D = n - g}) = fun ω => {a ∈ holes p (st ω).labels | Q ω a} := by
    funext ω
    ext a
    constructor
    · rintro ⟨⟨⟨ha, hc⟩, hi⟩, hg⟩
      exact ⟨ha, hc, hi, hg⟩
    · rintro ⟨ha, hc, hi, hg⟩
      exact ⟨⟨⟨ha, hc⟩, hi⟩, hg⟩
  rw [hS, hA]
  exact h

end IsotropicDrift.Proofs.UpdateMeasStep

end
