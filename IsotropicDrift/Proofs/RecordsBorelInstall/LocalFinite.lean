/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.RandomSums
public import IsotropicDrift.Foundations.MeasFields.Field

/-!
# Locally finite random sums and products of random fields (Section 13)

`finsum_mem_random` and `finprod_mem_random` (`Foundations/MeasFields/RandomSums`) need a random
*finite* index set.  The groups admitted at one step form a locally finite family, not a finite
one: every ball of an exhausting sequence `W k` meets the supports of finitely many members.  Here
the sums `∑ᶠ i ∈ S ω, F i ω x` and the products `∏ᶠ i ∈ S ω, F i ω x`, where `F i ω` vanishes
(resp. equals one) off the support `supp i ω`, are glued over `W k` from the finite ones.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift.Foundations.MeasFields

variable {Ω I : Type*} [MeasurableSpace Ω] [Countable I] {d : ℕ}

/-- The finite sub-index set of members whose support meets the window `W`. -/
@[expose] def windowIdx (S : Ω → Set I) (supp : I → Ω → Set (PDE.Vec d)) (W : Set (PDE.Vec d)) :
    Ω → Set I := fun ω => {i | i ∈ S ω ∧ (supp i ω ∩ W).Nonempty}

/-- **Locally finite random sums.** -/
theorem hasMeasVersion_finsum_locallyFinite {S : Ω → Set I} {supp : I → Ω → Set (PDE.Vec d)}
    {W : ℕ → Set (PDE.Vec d)} (hW : ∀ k, MeasurableSet (W k)) (hWc : ⋃ k, W k = univ)
    (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hsupp : ∀ i k, MeasurableSet {ω | (supp i ω ∩ W k).Nonempty})
    (hfin : ∀ ω k, (windowIdx S supp (W k) ω).Finite)
    {F : I → Ω → PDE.Vec d → ℝ} (hout : ∀ i ω x, x ∉ supp i ω → F i ω x = 0)
    (hF : ∀ i, HasMeasVersion volume (F i)) :
    HasMeasVersion volume (fun ω x => ∑ᶠ i ∈ S ω, F i ω x) := by
  refine HasMeasVersion.of_cover hW hWc fun k => ?_
  have h := HasMeasVersion.finsum_mem_random (μ := volume) (S := windowIdx S supp (W k))
    (fun i => (hS i).inter (hsupp i k)) (fun ω => hfin ω k) hF
  have h' := h.restrict (W k)
  refine h'.congr fun ω => ?_
  filter_upwards [ae_restrict_mem (hW k)] with x hx
  refine finsum_mem_inter_support_eq' _ _ _ fun i hi => ?_
  have hxs : x ∈ supp i ω := by
    by_contra hx'
    exact hi (hout i ω x hx')
  exact ⟨fun h => h.1, fun h => ⟨h, x, hxs, hx⟩⟩

/-- **Locally finite random products.** -/
theorem hasMeasVersion_finprod_locallyFinite {S : Ω → Set I} {supp : I → Ω → Set (PDE.Vec d)}
    {W : ℕ → Set (PDE.Vec d)} (hW : ∀ k, MeasurableSet (W k)) (hWc : ⋃ k, W k = univ)
    (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hsupp : ∀ i k, MeasurableSet {ω | (supp i ω ∩ W k).Nonempty})
    (hfin : ∀ ω k, (windowIdx S supp (W k) ω).Finite)
    {F : I → Ω → PDE.Vec d → ℝ} (hout : ∀ i ω x, x ∉ supp i ω → F i ω x = 1)
    (hF : ∀ i, HasMeasVersion volume (F i)) :
    HasMeasVersion volume (fun ω x => ∏ᶠ i ∈ S ω, F i ω x) := by
  refine HasMeasVersion.of_cover hW hWc fun k => ?_
  have h := HasMeasVersion.finprod_mem_random (μ := volume) (S := windowIdx S supp (W k))
    (fun i => (hS i).inter (hsupp i k)) (fun ω => hfin ω k) hF
  have h' := h.restrict (W k)
  refine h'.congr fun ω => ?_
  filter_upwards [ae_restrict_mem (hW k)] with x hx
  refine finprod_mem_inter_mulSupport_eq' _ _ _ fun i hi => ?_
  have hxs : x ∈ supp i ω := by
    by_contra hx'
    exact hi (hout i ω x hx')
  exact ⟨fun h => h.1, fun h => ⟨h, x, hxs, hx⟩⟩

end IsotropicDrift.Proofs.RecordsBorelInstall

end
