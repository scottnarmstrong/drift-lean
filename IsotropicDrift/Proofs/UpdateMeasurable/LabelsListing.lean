/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMeasurable.ConfigEnumeration
public import IsotropicDrift.Frozen.Defs.IsHierarchy
import IsotropicDrift.Foundations.SweepCore.BorelLabels
import Mathlib.MeasureTheory.Function.Floor

/-!
# The labels of a local state are listed by countably many measurable maps

For a state rule local at level `m` (clause (H1)) with labels forming a hierarchy
(`IsHierarchy`, clause (H2): positive radii, locally finite centres), and any family
`g : Ω → RealSpace d Λ` measurable for `F_M(ℝ^d)`, the labels `ℋ_n(g ω)` are the image of a
measurable-membership subset `S ω` of a countable index type under countably many measurable
maps `ℓ i : Ω → Label d`, injectively.  All finite sums over labels and all quantifiers over labels
in the objects of `d.update` (cutoffs `λ_i`, the index sets `I_z`, selected holes) are then
countable operations on measurable random fields.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.UpdateMeasurable

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ} {Lam R : ℝ} {m M n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **The labels of a local state are listed measurably.** -/
theorem exists_labels_listing {st : Realization d → State d} (hst : IsLocalState Lam m R st)
    (hmM : m ≤ M) (hH : ∀ ω : RealSpace d Lam, IsHierarchy n (st ω.1).labels)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) :
    ∃ (ℓ : EnumIdx → Ω → Label d) (S : Ω → Set EnumIdx),
      (∀ i, Measurable (ℓ i)) ∧ (∀ i, MeasurableSet {ω | i ∈ S ω}) ∧
      (∀ ω, InjOn (fun i => ℓ i ω) (S ω)) ∧
      (∀ ω, (fun i => ℓ i ω) '' S ω = (st (g ω).1).labels) := by
  have : Nonempty (Label d) := ⟨⟨0, 0, 0⟩⟩
  obtain ⟨e, he⟩ := exists_fillLabel_real_embedding d
  have hF : @Measurable Ω (Set (Label d)) mΩ (configSigma (Label d))
      (fun ω => (st (g ω).1).labels) :=
    (measurable_labels_configSigma hst hmM (fun ω β hβ => (hH ω).1 β hβ |>.1)).comp hg
  let W : ℕ → Set (Label d) := fun k => (fun β : Label d => ⌊‖β.center‖⌋₊) ⁻¹' {k}
  have hcenter : Measurable (fun β : Label d => β.center) :=
    IsotropicDrift.Foundations.SweepCore.measurable_label_center
  refine exists_measurable_config_listing e he hF (W := W) (fun k => ?_) ?_ ?_ ?_
  · exact (Measurable.nat_floor (measurable_norm.comp hcenter)) (measurableSet_singleton k)
  · intro k k' hne
    refine Set.disjoint_left.2 fun β h h' => hne ?_
    exact h.symm.trans h'
  · exact fun β => ⟨_, rfl⟩
  · intro ω k
    refine (((hH (g ω)).2 (Metric.closedBall 0 ((k : ℝ) + 1)) Metric.isBounded_closedBall).subset ?_)
    rintro β ⟨hβ, hk⟩
    refine ⟨hβ, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ⌊‖β.center‖⌋₊ = k := hk
    have h2 := Nat.lt_floor_add_one ‖β.center‖
    rw [h1] at h2
    exact h2.le

end IsotropicDrift.Proofs.UpdateMeasurable

end
