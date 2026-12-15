/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Vector
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import IsotropicDrift.Proofs.UpdateMeasGeometry.Finprod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Sums and products over random countable families of fields

The corrections of `d.update` are summed over all selected holes, and the nonlinear factors
`1 + w_D` are multiplied over all passing holes of one generation (Section 11 of
the construction).  The index set `S ω` is a random subset of a countable type with measurable
membership events, possibly infinite.

* The pointwise `finsum` and `finprod` of fields which have measurable versions on the events
  `j ∈ S ω` have measurable versions (no finiteness is needed for this).
* If the fields vanish outside sets `B j ω` which are locally finite, the sum is locally
  integrable, and so is the product of the factors `1 + f_j` when the `f_j` are bounded.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {Ω ι α M : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable ι]
  {μ : Measure α}

open scoped Classical in
/-- Pointwise `finsum` over a random countable family. -/
theorem hasMeasVersion_finsum_family [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    [MeasurableSingletonClass M] {S : Ω → Set ι} {f : ι → Ω → α → M}
    (hf : ∀ j, HasMeasVersion μ (fun ω x => if j ∈ S ω then f j ω x else 0)) :
    HasMeasVersion μ (fun ω x => ∑ᶠ j ∈ S ω, f j ω x) := by
  choose G hG hGf using hf
  refine ⟨fun q => ∑ᶠ j, G j q,
    IsotropicDrift.Proofs.UpdateMeasGeometry.measurable_finsum_countable G hG, fun ω => ?_⟩
  filter_upwards [ae_all_iff.2 fun j => hGf j ω] with x hx
  rw [finsum_mem_def]
  refine finsum_congr fun j => ?_
  rw [hx j]
  by_cases hj : j ∈ S ω
  · rw [ite_eq_left hj, indicator_of_mem hj]
  · rw [ite_eq_right hj, indicator_of_notMem hj]

open scoped Classical in
/-- Pointwise `finprod` over a random countable family. -/
theorem hasMeasVersion_finprod_family [CommMonoid M] [MeasurableSpace M] [MeasurableMul₂ M]
    [MeasurableSingletonClass M] {S : Ω → Set ι} {f : ι → Ω → α → M}
    (hf : ∀ j, HasMeasVersion μ (fun ω x => if j ∈ S ω then f j ω x else 1)) :
    HasMeasVersion μ (fun ω x => ∏ᶠ j ∈ S ω, f j ω x) := by
  choose G hG hGf using hf
  refine ⟨fun q => ∏ᶠ j, G j q,
    IsotropicDrift.Proofs.UpdateMeasGeometry.measurable_finprod_countable G hG, fun ω => ?_⟩
  filter_upwards [ae_all_iff.2 fun j => hGf j ω] with x hx
  rw [finprod_mem_def]
  refine finprod_congr fun j => ?_
  rw [hx j]
  by_cases hj : j ∈ S ω
  · rw [ite_eq_left hj, mulIndicator_of_mem hj]
  · rw [ite_eq_right hj, mulIndicator_of_notMem hj]

variable {d : ℕ}

/-- On a compact set only the members whose support set meets it contribute. -/
private theorem ae_vanish_off_finite {S : Set ι} {B : ι → Set (PDE.Vec d)}
    {f : ι → PDE.Vec d → ℝ} (h0 : ∀ j ∈ S, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      x ∉ B j → f j x = 0) (K : Set (PDE.Vec d)) (hK : MeasurableSet K) :
    ∀ᵐ x ∂volume.restrict K, ∀ j ∈ S, f j x ≠ 0 → j ∈ {j ∈ S | (K ∩ B j).Nonempty} := by
  have h : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ j, j ∈ S → x ∉ B j → f j x = 0 :=
    ae_all_iff.2 fun j => by
      by_cases hj : j ∈ S
      · exact (h0 j hj).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x h => absurd h hj
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hK] with x hx hxK j hj hne
  refine ⟨hj, x, hxK, ?_⟩
  by_contra hxB
  exact hne (hx j hj hxB)

/-- A locally finite sum of locally integrable functions is locally integrable. -/
theorem locallyIntegrable_finsum_family {S : Set ι} {B : ι → Set (PDE.Vec d)}
    {f : ι → PDE.Vec d → ℝ} (hf : ∀ j ∈ S, LocallyIntegrable (f j) volume)
    (h0 : ∀ j ∈ S, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ B j → f j x = 0)
    (hfin : ∀ K : Set (PDE.Vec d), IsCompact K → {j ∈ S | (K ∩ B j).Nonempty}.Finite) :
    LocallyIntegrable (fun x => ∑ᶠ j ∈ S, f j x) volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  have hsum : IntegrableOn (fun x => ∑ j ∈ (hfin K hK).toFinset, f j x) K volume :=
    integrable_finsetSum _ fun j hj =>
      (hf j ((hfin K hK).mem_toFinset.1 hj).1).integrableOn_isCompact hK
  refine hsum.congr ?_
  filter_upwards [ae_vanish_off_finite h0 K hK.measurableSet] with x hx
  refine (finsum_mem_eq_sum_of_subset (fun j => f j x) ?_ ?_).symm
  · intro j hj
    exact (hfin K hK).coe_toFinset.symm ▸ hx j hj.1 hj.2
  · intro j hj
    exact ((hfin K hK).mem_toFinset.1 hj).1

/-- A locally finite product of factors `1 + f_j` with bounded `f_j` is locally integrable. -/
theorem locallyIntegrable_finprod_one_add {S : Set ι} {B : ι → Set (PDE.Vec d)}
    {f : ι → PDE.Vec d → ℝ} (hf : ∀ j ∈ S, MemLp (f j) ⊤ volume)
    (h0 : ∀ j ∈ S, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ B j → f j x = 0)
    (hfin : ∀ K : Set (PDE.Vec d), IsCompact K → {j ∈ S | (K ∩ B j).Nonempty}.Finite) :
    LocallyIntegrable (fun x => ∏ᶠ j ∈ S, (1 + f j x)) volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hbound : ∀ j ∈ S, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      ‖f j x‖ ≤ (eLpNormEssSup (f j) volume).toReal := by
    intro j hj
    have hfin' : eLpNormEssSup (f j) volume ≠ ⊤ := by
      have h := (hf j hj).eLpNorm_lt_top
      rw [eLpNorm_exponent_top (hf j hj).aestronglyMeasurable] at h
      exact h.ne
    filter_upwards [ae_le_eLpNormEssSup (f := f j) (μ := volume)] with x hx
    have h := ENNReal.toReal_mono hfin' hx
    rwa [toReal_enorm] at h
  have hprod : ∀ s : Finset ι, (∀ j ∈ s, j ∈ S) →
      MemLp (fun x => ∏ j ∈ s, (1 + f j x)) ⊤ (volume.restrict K) := by
    intro s hs
    refine memLp_top_of_bound ?_ (∏ j ∈ s, (1 + (eLpNormEssSup (f j) volume).toReal)) ?_
    · refine Finset.aestronglyMeasurable_fun_prod s fun j hj => ?_
      exact aestronglyMeasurable_const.add
        (hf j (hs j hj)).aestronglyMeasurable.restrict
    · have h : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ j ∈ s,
          ‖f j x‖ ≤ (eLpNormEssSup (f j) volume).toReal :=
        (Finset.eventually_all s).2 fun j hj => hbound j (hs j hj)
      filter_upwards [ae_restrict_of_ae h] with x hx
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j hj => ?_
      exact (norm_add_le _ _).trans (by
        rw [norm_one]
        exact add_le_add le_rfl (hx j hj))
  have hint : IntegrableOn (fun x => ∏ j ∈ (hfin K hK).toFinset, (1 + f j x)) K volume :=
    (hprod _ fun j hj => ((hfin K hK).mem_toFinset.1 hj).1).integrable le_top
  refine hint.congr ?_
  filter_upwards [ae_vanish_off_finite h0 K hK.measurableSet] with x hx
  refine (finprod_mem_eq_prod_of_subset (fun j => 1 + f j x) ?_ ?_).symm
  · intro j hj
    refine (hfin K hK).coe_toFinset.symm ▸ hx j hj.1 fun h => hj.2 ?_
    change 1 + f j x = 1
    rw [h, add_zero]
  · intro j hj
    exact ((hfin K hK).mem_toFinset.1 hj).1

/-- The sum of a random countable family of matrix fields, entry by entry. -/
theorem finsum_mem_matrix_apply_ae {S : Set ι} {B : ι → Set (PDE.Vec d)}
    {P : ι → PDE.Vec d → PDE.Mat d}
    (h0 : ∀ j ∈ S, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ B j → P j x = 0)
    (hfin : ∀ K : Set (PDE.Vec d), IsCompact K → {j ∈ S | (K ∩ B j).Nonempty}.Finite) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), {j ∈ S | P j x ≠ 0}.Finite := by
  have h : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ j, j ∈ S → x ∉ B j → P j x = 0 :=
    ae_all_iff.2 fun j => by
      by_cases hj : j ∈ S
      · exact (h0 j hj).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x h => absurd h hj
  filter_upwards [h] with x hx
  refine (hfin {x} isCompact_singleton).subset fun j hj => ⟨hj.1, x, rfl, ?_⟩
  by_contra hxB
  exact hj.2 (hx j hj.1 hxB)

end IsotropicDrift.Proofs.UpdateMeasPatch

end
