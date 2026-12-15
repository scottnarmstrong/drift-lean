/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Foundations.Blackwell.Coordinates
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENat

/-!
# The labels of a local state form a measurable random configuration (Section 6)

`IsLocalState` gives measurability of the counts `#(ℋ_n ∩ E)` of labels *meeting a bounded open
set* `U` only.  Exhausting `ℝ^d` by the balls `B_N(0)` (every label has positive radius, so its
ball contains its centre), the full counts `#(ℋ_n ∩ E)` are the suprema of the windowed counts.
Hence the labels are a measurable map into the configuration σ-algebra `configSigma (Label d)`,
the σ-algebra on which every Borel dependence of the kit (obstacles, lifts, fills, sweeps) is
stated.

* `encard_iUnion_of_monotone`: the cardinality of an increasing union is the supremum.
* `measurable_labels_configSigma`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.UpdateMeasurable

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- The cardinality of an increasing union of sets is the supremum of the cardinalities. -/
theorem encard_iUnion_of_monotone {α : Type*} (V : ℕ → Set α) (hV : Monotone V) :
    (⋃ N, V N).encard = ⨆ N, (V N).encard := by
  refine le_antisymm ?_ (iSup_le fun N => encard_mono (subset_iUnion V N))
  by_contra! ha
  set a : ℕ∞ := ⨆ N, (V N).encard with ha_def
  have hatop : a ≠ ⊤ := (ha.trans_le le_top).ne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hatop
  have hm' : (↑(m + 1) : ℕ∞) ≤ (⋃ N, V N).encard := by
    apply (ENat.natCast_add_one_le_iff).mpr
    exact hm ▸ ha
  obtain ⟨T, hTV, hTc⟩ := exists_subset_encard_eq hm'
  have hfin := finite_of_encard_eq_coe hTc
  have hx : ∀ x ∈ T, ∃ N, x ∈ V N := fun x hx => mem_iUnion.1 (hTV hx)
  choose! g hg using hx
  obtain ⟨R, hR⟩ := (hfin.image g).bddAbove
  have hTW : T ⊆ V R := fun x hx => hV (hR ⟨x, hx, rfl⟩) (hg x hx)
  have h := (encard_mono hTW).trans (le_iSup (fun N => (V N).encard) R)
  rw [hTc] at h
  change _ ≤ a at h
  rw [← hm] at h
  exact (by exact_mod_cast (Nat.not_succ_le_self m) : ¬ (↑(m + 1) : ℕ∞) ≤ ↑m) h

/-- A family of configurations whose counts in every measurable set are measurable is measurable
for the configuration σ-algebra. -/
theorem measurable_config_of_count {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Set Y}
    (h : ∀ E : Set Y, MeasurableSet E → Measurable fun x => (f x ∩ E).encard) :
    @Measurable X (Set Y) _ (configSigma Y) f := by
  apply Measurable.of_comap_le
  simp only [configSigma, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro E hE
  rw [MeasurableSpace.comap_comp]
  exact (h E hE).comap_le

/-- The σ-algebra of ball configurations of the kit is the configuration σ-algebra of labels. -/
theorem ballsSigma_eq_configSigma :
    (ballsSigma : MeasurableSpace (Set (Label d))) = configSigma (Label d) := by
  unfold ballsSigma configSigma
  rw [iSup_subtype']

/-- **The labels of a local state are a measurable random configuration.** -/
theorem measurable_labels_configSigma {Lam R : ℝ} {m M : ℕ} {st : Realization d → State d}
    (hst : IsLocalState Lam m R st) (hmM : m ≤ M)
    (hpos : ∀ ω : RealSpace d Lam, ∀ β ∈ (st ω.1).labels, 0 < β.radius) :
    @Measurable (RealSpace d Lam) (Set (Label d)) (realSigmaOn Lam M univ) (configSigma (Label d))
      (fun ω => (st ω.1).labels) := by
  let _ : MeasurableSpace (RealSpace d Lam) := realSigmaOn Lam M univ
  refine measurable_config_of_count fun E hE => ?_
  let U : ℕ → Set (PDE.Vec d) := fun N => Metric.ball 0 ((N : ℝ) + 1)
  have hmeas : ∀ N, Measurable fun ω : RealSpace d Lam =>
      (labelsMeeting (U N) (st ω.1).labels ∩ E).encard := fun N =>
    ((hst (U N) Metric.isOpen_ball Metric.isBounded_ball).2.1 E hE).mono
      (realSigmaOn_le_realSigmaOn hmM (subset_univ _)) le_rfl
  have heq : (fun ω : RealSpace d Lam => ((st ω.1).labels ∩ E).encard) =
      fun ω => ⨆ N, (labelsMeeting (U N) (st ω.1).labels ∩ E).encard := by
    funext ω
    rw [← encard_iUnion_of_monotone]
    · congr 1
      ext β
      simp only [mem_inter_iff, mem_iUnion]
      constructor
      · rintro ⟨hβ, hE'⟩
        obtain ⟨N, hN⟩ := exists_nat_ge ‖β.center‖
        refine ⟨N, ⟨hβ, β.center, ?_, ?_⟩, hE'⟩
        · change PDE.vecEuclideanNorm (β.center - β.center) < β.radius
          rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
          exact hpos ω β hβ
        · rw [Metric.mem_ball, dist_zero_right]
          linarith only [hN]
      · rintro ⟨N, ⟨hβ, _⟩, hE'⟩
        exact ⟨hβ, hE'⟩
    · intro N N' hNN' β hβ
      refine ⟨⟨hβ.1.1, hβ.1.2.mono (inter_subset_inter_right _ ?_)⟩, hβ.2⟩
      intro x hx
      rw [Metric.mem_ball] at hx ⊢
      have : (N : ℝ) ≤ N' := by exact_mod_cast hNN'
      linarith only [hx, this]
  rw [heq]
  let _ : BorelSpace ℕ∞ := ⟨by
    change (⊤ : MeasurableSpace ℕ∞) = borel ℕ∞
    exact borel_eq_top_of_countable.symm⟩
  exact Measurable.iSup hmeas

end IsotropicDrift.Proofs.UpdateMeasurable

end
