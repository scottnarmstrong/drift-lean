/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Proofs.FixedObstacle.Enumeration
import IsotropicDrift.Proofs.Clearing.Localization
import IsotropicDrift.Foundations.GeomGram.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Countable Borel reads of the locally finite retained balls -/

public section

open PDE Set MeasureTheory IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

private def labelTupleEquiv (d : ℕ) : Label d ≃ Vec d × ℝ × ℕ where
  toFun := Label.toTuple
  invFun a := ⟨a.1, a.2.1, a.2.2⟩
  left_inv := by rintro ⟨x, r, k⟩; rfl
  right_inv := by rintro ⟨x, r, k⟩; rfl

private theorem measurable_label_tuple_config (d : ℕ) :
    Measurable[ballsSigma, configSigma (Vec d × ℝ × ℕ)]
      (fun Bs : Set (Label d) => labelTupleEquiv d '' Bs) := by
  let e := labelTupleEquiv d
  rw [measurable_iff_comap_le]
  change (configSigma (Vec d × ℝ × ℕ)).comap (fun Bs : Set (Label d) => e '' Bs) ≤ ballsSigma
  rw [configSigma, MeasurableSpace.comap_iSup]
  refine iSup_le fun E => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hE => ?_
  let S := e ⁻¹' E
  have hS : MeasurableSet S := ⟨E, hE, rfl⟩
  rw [MeasurableSpace.comap_comp]
  have he (Bs : Set (Label d)) : ((e '' Bs) ∩ E).encard = (Bs ∩ S).encard := by
    rw [← image_inter_preimage, e.injective.encard_image]
  change MeasurableSpace.comap (fun Bs : Set (Label d) => ((e '' Bs) ∩ E).encard) _ ≤ ballsSigma
  simp_rw [he]
  exact le_iSup (fun W : {W : Set (Label d) // MeasurableSet W} =>
    MeasurableSpace.comap (fun Bs : Set (Label d) => (Bs ∩ W.val).encard) inferInstance) ⟨S, hS⟩

/-- All the labels of a configuration with locally finite positive-radius
balls can be read measurably by enumerating their centres in bounded
windows. Each window is read without repeated labels. -/
theorem exists_measurable_clearing_labels (d : ℕ) :
    ∃ read : ℕ → ℕ → Set (Label d) → Unit ⊕ (Vec d × ℝ × ℕ),
      (∀ m i, Measurable[ballsSigma, inferInstance] (read m i)) ∧
      ∀ Bs : Set (Label d), LocallyFinite (fun β : Bs => eBall β.val.center β.val.radius) →
        (∀ β ∈ Bs, 0 < β.radius) →
        ∀ m, {a | ∃ i, read m i Bs = .inr a} =
          (Label.toTuple '' Bs) ∩ {a | ‖a.1‖ ≤ (m : ℝ)} := by
  let X := Vec d × ℝ × ℕ
  let C (m : ℕ) : Set X := {a | ‖a.1‖ ≤ (m : ℝ)}
  have hC (m : ℕ) : MeasurableSet (C m) := measurableSet_le measurable_fst.norm measurable_const
  choose f hf hrest using fun m =>
    exists_measurable_finite_enumeration (X := X) (0, 0, 0) (hC m)
  let e := labelTupleEquiv d
  refine ⟨fun m i Bs => f m i (e '' Bs), fun m i =>
    (hf m i).comp (measurable_label_tuple_config d), fun Bs hloc hpos m => ?_⟩
  have hCompact : IsCompact (Metric.closedBall (0 : Vec d) (m : ℝ)) := isCompact_closedBall _ _
  have hfin := hloc.finite_nonempty_inter_compact hCompact
  have hcenters : {i : Bs | ‖i.val.center‖ ≤ (m : ℝ)}.Finite := hfin.subset (by
    intro i hi
    refine ⟨i.val.center, ?_, ?_⟩
    · change vecEuclideanNorm (i.val.center - i.val.center) < i.val.radius
      rw [sub_self, vecEuclideanNorm_zero_vec]
      exact hpos i.val i.property
    · change ‖i.val.center‖ ≤ (m : ℝ) at hi
      exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hi))
  have hEq : (e '' Bs) ∩ C m = (fun i : Bs => e i.val) '' {i : Bs | ‖i.val.center‖ ≤ (m : ℝ)} := by
    ext a
    constructor
    · rintro ⟨⟨β, hβ, rfl⟩, h⟩
      exact ⟨⟨β, hβ⟩, h, rfl⟩
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨mem_image_of_mem _ β.property, hβ⟩
  exact (hrest m (e '' Bs) (hEq ▸ hcenters.image _)).1

end IsotropicDrift.Construction
