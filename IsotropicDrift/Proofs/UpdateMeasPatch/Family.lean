/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Proofs.UpdateMeasPatch.EventGlue
import IsotropicDrift.Proofs.UpdateMeasPatch.OutputFacts
import IsotropicDrift.Proofs.UpdateMeasPatch.Sums

/-!
# Sums and products of the compact corrections over all listed holes

For a family of holes `D j ω`, `j ∈ J ω` (a listing by a countable type with measurable
membership events), outputs `out j ω` of `l.patch` which are measurable random fields on the
events `j ∈ J ω`, and balls `B_{1.65 r_{D_j}}` which are locally finite, the sums
`∑_D w_D`, `∑_D P_D`, `∑_D 𝓔_D` and the products `∏_D (1 + w_D)` (the latter for bounded data
`v`, in particular `v = 0` in the nonlinear step) are measurable random fields
(Section 11).
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA
  IsotropicDrift.Foundations.MeasFields PDE
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {κ : KitConstants d}
  {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ} {H : Ω → Set (Label d)}
  {J : Ω → Set ι} {D : ι → Ω → Hole d} {c : ι → Ω → Vec d → Mat d}
  {F Dv ξ : ι → Ω → Vec d → Vec d} {v : ι → Ω → Vec d → ℝ} {out : ι → Ω → PatchOut d}

omit [MeasurableSpace Ω] [Countable ι] in
/-- On a finite support set, an entry of a `finsum` is the `finsum` of the entries. -/
private theorem finsum_mem_entry {M : Type*} [AddCommMonoid M] {S : Set ι} {f : ι → M}
    (g : M →+ ℝ) (hfin : {j ∈ S | f j ≠ 0}.Finite) :
    g (∑ᶠ j ∈ S, f j) = ∑ᶠ j ∈ S, g (f j) := by
  have h1 : ∑ᶠ j ∈ S, f j = ∑ j ∈ hfin.toFinset, f j :=
    finsum_mem_eq_sum_of_subset f (fun j hj => hfin.coe_toFinset.symm ▸ ⟨hj.1, hj.2⟩)
      (fun j hj => (hfin.mem_toFinset.1 hj).1)
  have h2 : ∑ᶠ j ∈ S, g (f j) = ∑ j ∈ hfin.toFinset, g (f j) :=
    finsum_mem_eq_sum_of_subset (fun j => g (f j))
      (fun j hj => hfin.coe_toFinset.symm ▸ ⟨hj.1, fun h => hj.2 (by
        change g (f j) = 0
        rw [h, map_zero])⟩)
      (fun j hj => (hfin.mem_toFinset.1 hj).1)
  rw [h1, h2, map_sum]

/-- **The sums of the compact corrections over all listed holes are measurable random
fields.** -/
theorem measurable_patchSums (hJ : ∀ j, MeasurableSet {ω | j ∈ J ω})
    (X : ∀ ω, ∀ j ∈ J ω, PatchCtx κ p kit n (H ω) tr (D j ω) (c j ω))
    (hout : ∀ ω, ∀ j ∈ J ω, IsPatchOut p kit n (H ω) tr (D j ω) (c j ω) (F j ω) (v j ω)
      (Dv j ω) (ξ j ω) (out j ω))
    (hm : ∀ j, MeasField (fun (ω : {ω | j ∈ J ω}) x => (out j ω.1).w x) ∧
      MeasMatField (fun (ω : {ω | j ∈ J ω}) x => (out j ω.1).P x) ∧
      HasMeasVersion volume (fun (ω : {ω | j ∈ J ω}) x => (out j ω.1).E x))
    (hloc : ∀ ω, ∀ K : Set (Vec d), IsCompact K → {j ∈ J ω |
      (K ∩ eBall (D j ω).rootCenter (1.65 * (D j ω).rootRadius)).Nonempty}.Finite) :
    MeasField (fun ω x => ∑ᶠ j ∈ J ω, (out j ω).w x) ∧
      MeasMatField (fun ω x => ∑ᶠ j ∈ J ω, (out j ω).P x) ∧
      MeasVecField (fun ω x => ∑ᶠ j ∈ J ω, (out j ω).E x) := by
  classical
  have h0 := fun ω j (hj : j ∈ J ω) => patchOut_ae_zero_off (X ω j hj) (hout ω j hj)
  refine ⟨?_, fun a b => ?_, fun a => ?_⟩
  · have hmeas : ∀ j, HasMeasVersion volume
        (fun ω x => if j ∈ J ω then (out j ω).w x else 0) := by
      intro j
      refine hasMeasVersion_of_event (hJ j) ?_ fun ω hω => funext fun x => ite_eq_right hω
      refine (hm j).1.hasMeasVersion.congr fun ω => Filter.Eventually.of_forall fun x => ?_
      exact (ite_eq_left (show j ∈ J ω.1 from ω.2)).symm
    refine MeasField.of_hasMeasVersion (hasMeasVersion_finsum_family hmeas) fun ω => ?_
    refine locallyIntegrable_finsum_family (S := J ω)
      (B := fun j => eBall (D j ω).rootCenter (1.65 * (D j ω).rootRadius))
      (fun j hj => (hm j).1.locallyIntegrable ⟨ω, hj⟩) (fun j hj => ?_) (hloc ω)
    exact (h0 ω j hj).mono fun x hx hxB => (hx hxB).1
  · have hmeas : ∀ j, HasMeasVersion volume
        (fun ω x => if j ∈ J ω then (out j ω).P x a b else 0) := by
      intro j
      refine hasMeasVersion_of_event (hJ j) ?_ fun ω hω => funext fun x => ite_eq_right hω
      refine ((hm j).2.1 a b).hasMeasVersion.congr fun ω =>
        Filter.Eventually.of_forall fun x => ?_
      exact (ite_eq_left (show j ∈ J ω.1 from ω.2)).symm
    have hae : ∀ ω, (fun x => ∑ᶠ j ∈ J ω, (out j ω).P x a b) =ᵐ[volume]
        fun x => (∑ᶠ j ∈ J ω, (out j ω).P x) a b := by
      intro ω
      have hfin := finsum_mem_matrix_apply_ae (S := J ω)
        (B := fun j => eBall (D j ω).rootCenter (1.65 * (D j ω).rootRadius))
        (P := fun j => (out j ω).P)
        (fun j hj => (h0 ω j hj).mono fun x hx hxB => (hx hxB).2.1) (hloc ω)
      filter_upwards [hfin] with x hx
      exact (finsum_mem_entry (f := fun j => (out j ω).P x)
        (AddMonoidHom.mk' (fun M : Mat d => M a b) fun _ _ => rfl) hx).symm
    refine MeasField.of_hasMeasVersion
      ((hasMeasVersion_finsum_family hmeas).congr hae) fun ω => ?_
    have h := locallyIntegrable_finsum_family (S := J ω)
      (B := fun j => eBall (D j ω).rootCenter (1.65 * (D j ω).rootRadius))
      (f := fun j x => (out j ω).P x a b)
      (fun j hj => ((hm j).2.1 a b).locallyIntegrable ⟨ω, hj⟩)
      (fun j hj => (h0 ω j hj).mono fun x hx hxB => by rw [(hx hxB).2.1]; rfl) (hloc ω)
    exact locallyIntegrable_iff.2 fun K hK =>
      (h.integrableOn_isCompact hK).congr (ae_restrict_of_ae (hae ω))
  · have hmeas : ∀ j, HasMeasVersion volume
        (fun ω x => if j ∈ J ω then (out j ω).E x a else 0) := by
      intro j
      refine hasMeasVersion_of_event (hJ j) ?_ fun ω hω => funext fun x => ite_eq_right hω
      refine ((hm j).2.2.comp (φ := fun u : Vec d => u a)
        (measurable_pi_apply a)).congr fun ω => Filter.Eventually.of_forall fun x => ?_
      exact (ite_eq_left (show j ∈ J ω.1 from ω.2)).symm
    have hae : ∀ ω, (fun x => ∑ᶠ j ∈ J ω, (out j ω).E x a) =ᵐ[volume]
        fun x => (∑ᶠ j ∈ J ω, (out j ω).E x) a := by
      intro ω
      have hz : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j, j ∈ J ω →
          x ∉ eBall (D j ω).rootCenter (1.65 * (D j ω).rootRadius) → (out j ω).E x = 0 :=
        ae_all_iff.2 fun j => by
          by_cases hj : j ∈ J ω
          · exact (h0 ω j hj).mono fun x hx _ hxB => (hx hxB).2.2
          · exact Filter.Eventually.of_forall fun x h => absurd h hj
      filter_upwards [hz] with x hx
      have hfin : {j ∈ J ω | (out j ω).E x ≠ 0}.Finite := by
        refine (hloc ω {x} isCompact_singleton).subset fun j hj => ⟨hj.1, x, rfl, ?_⟩
        by_contra hxB
        exact hj.2 (hx j hj.1 hxB)
      exact (finsum_mem_entry (f := fun j => (out j ω).E x)
        (AddMonoidHom.mk' (fun u : Vec d => u a) fun _ _ => rfl) hfin).symm
    refine MeasField.of_hasMeasVersion
      ((hasMeasVersion_finsum_family hmeas).congr hae) fun ω => ?_
    have h := locallyIntegrable_finsum_family (S := J ω)
      (B := fun j => eBall (D j ω).rootCenter (1.65 * (D j ω).rootRadius))
      (f := fun j x => (out j ω).E x a)
      (fun j hj => by
        have h1 := memLp_patchOut_E (X ω j hj) (hout ω j hj) a
        rw [Measure.restrict_univ] at h1
        have hd : 0 < d := Fin.pos a
        exact h1.locallyIntegrable (by exact_mod_cast (show 1 ≤ 2 * d by omega)))
      (fun j hj => (h0 ω j hj).mono fun x hx hxB => by rw [(hx hxB).2.2]; rfl) (hloc ω)
    exact locallyIntegrable_iff.2 fun K hK =>
      (h.integrableOn_isCompact hK).congr (ae_restrict_of_ae (hae ω))

/-- **The product `∏_D (1 + w_D)` over all listed holes is a measurable random field**, for
bounded data `v` (in the nonlinear step `v = 0`). -/
theorem measurable_patchProd (hJ : ∀ j, MeasurableSet {ω | j ∈ J ω})
    (X : ∀ ω, ∀ j ∈ J ω, PatchCtx κ p kit n (H ω) tr (D j ω) (c j ω))
    (hout : ∀ ω, ∀ j ∈ J ω, IsPatchOut p kit n (H ω) tr (D j ω) (c j ω) (F j ω) (v j ω)
      (Dv j ω) (ξ j ω) (out j ω))
    (hv : ∀ ω, ∀ j ∈ J ω, MemLp (v j ω) ⊤ volume)
    (hm : ∀ j, MeasField (fun (ω : {ω | j ∈ J ω}) x => (out j ω.1).w x))
    (hloc : ∀ ω, ∀ K : Set (Vec d), IsCompact K → {j ∈ J ω |
      (K ∩ eBall (D j ω).rootCenter (1.65 * (D j ω).rootRadius)).Nonempty}.Finite) :
    MeasField (fun ω x => ∏ᶠ j ∈ J ω, (1 + (out j ω).w x)) := by
  classical
  have hmeas : ∀ j, HasMeasVersion volume
      (fun ω x => if j ∈ J ω then 1 + (out j ω).w x else 1) := by
    intro j
    have h : HasMeasVersion volume (fun ω x => if j ∈ J ω then (out j ω).w x else 0) := by
      refine hasMeasVersion_of_event (hJ j) ?_ fun ω hω => funext fun x => ite_eq_right hω
      refine (hm j).hasMeasVersion.congr fun ω => Filter.Eventually.of_forall fun x => ?_
      exact (ite_eq_left (show j ∈ J ω.1 from ω.2)).symm
    refine (h.comp (φ := fun t : ℝ => 1 + t) (measurable_const_add 1)).congr fun ω =>
      Filter.Eventually.of_forall fun x => ?_
    change 1 + (if j ∈ J ω then (out j ω).w x else 0) =
      if j ∈ J ω then 1 + (out j ω).w x else 1
    split_ifs
    · rfl
    · rw [add_zero]
  refine MeasField.of_hasMeasVersion
    (hasMeasVersion_finprod_family (f := fun j ω x => 1 + (out j ω).w x) hmeas) fun ω => ?_
  exact locallyIntegrable_finprod_one_add (S := J ω)
    (B := fun j => eBall (D j ω).rootCenter (1.65 * (D j ω).rootRadius))
    (f := fun j x => (out j ω).w x)
    (fun j hj => memLp_top_patchOut_w (X ω j hj) (hout ω j hj) (hv ω j hj))
    (fun j hj => (patchOut_ae_zero_off (X ω j hj) (hout ω j hj)).mono
      fun x hx hxB => (hx hxB).1) (hloc ω)

end IsotropicDrift.Proofs.UpdateMeasPatch

end
