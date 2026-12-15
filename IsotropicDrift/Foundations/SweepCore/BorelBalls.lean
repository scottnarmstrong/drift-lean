/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.SweepCore.BorelEnumeration

/-!
# A countable basis for unions of balls

The Borel test of Section 8 runs over the components of a union of
balls. A fixed countable family of small balls, with a rational margin,
describes such unions and their components by countably many counting
tests on the configuration, without choosing an enumeration of it.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {A : Type*} [MeasurableSpace A] {d : ℕ}

/-- The small ball with a dense center and a rational radius. -/
@[expose] def sweepAtom (i : ℕ × ℚ) : Set (Vec d) :=
  eBall (denseSeq (Vec d) i.1) (i.2 : ℝ)

/-- The small ball `i` sits in `B_r(c)` with room to spare. -/
@[expose] def sweepAtomIn (i : ℕ × ℚ) (c : Vec d) (r : ℝ) : Prop :=
  0 < (i.2 : ℝ) ∧ vecEuclideanNorm (denseSeq (Vec d) i.1 - c) + (i.2 : ℝ) < r

/-- A small ball is open. -/
theorem isOpen_sweepAtom (i : ℕ × ℚ) : IsOpen (sweepAtom (d := d) i) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- A small ball is preconnected. -/
theorem isPreconnected_sweepAtom (i : ℕ × ℚ) : IsPreconnected (sweepAtom (d := d) i) := by
  rcases le_or_gt (i.2 : ℝ) 0 with h | h
  · have he : sweepAtom (d := d) i = ∅ :=
      eq_empty_of_forall_notMem fun x hx =>
        (not_lt_of_ge (h.trans (vecEuclideanNorm_nonneg _))) hx
    rw [he]
    exact isPreconnected_empty
  · have he : sweepAtom (d := d) i = euclideanBall (denseSeq (Vec d) i.1) (i.2 : ℝ) := by
      ext x
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt h).symm
    rw [he]
    exact (convex_euclideanBall _ _).isPreconnected

/-- A small ball sitting in a ball is contained in it. -/
theorem sweepAtom_subset {i : ℕ × ℚ} {c : Vec d} {r : ℝ} (h : sweepAtomIn i c r) :
    sweepAtom i ⊆ eBall c r := by
  intro x hx
  change vecEuclideanNorm (x - c) < r
  have ht := vecEuclideanNorm_add_le (x - denseSeq (Vec d) i.1) (denseSeq (Vec d) i.1 - c)
  rw [sub_add_sub_cancel] at ht
  exact lt_of_le_of_lt ht (lt_trans (add_lt_add_left hx _) (by linarith only [h.2]))

/-- Every point of the intersection of two balls lies in a small ball
sitting in both of them. -/
theorem exists_sweepAtom {x c c' : Vec d} {r r' : ℝ} (hx : x ∈ eBall c r)
    (hx' : x ∈ eBall c' r') :
    ∃ i : ℕ × ℚ, x ∈ sweepAtom i ∧ sweepAtomIn i c r ∧ sweepAtomIn i c' r' := by
  change vecEuclideanNorm (x - c) < r at hx
  change vecEuclideanNorm (x - c') < r' at hx'
  let δ := min (r - vecEuclideanNorm (x - c)) (r' - vecEuclideanNorm (x - c'))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hx) (sub_pos.mpr hx')
  have hne : {y : Vec d | vecEuclideanNorm (y - x) < δ / 4}.Nonempty := by
    refine ⟨x, ?_⟩
    change vecEuclideanNorm (x - x) < δ / 4
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    linarith only [hδ]
  have ho : IsOpen {y : Vec d | vecEuclideanNorm (y - x) < δ / 4} :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  obtain ⟨n, hn⟩ := (denseRange_denseSeq (Vec d)).exists_mem_open ho hne
  change vecEuclideanNorm (denseSeq (Vec d) n - x) < δ / 4 at hn
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith only [hδ])
  have hin {c₀ : Vec d} {r₀ : ℝ} (h : δ ≤ r₀ - vecEuclideanNorm (x - c₀)) :
      sweepAtomIn (n, q) c₀ r₀ := by
    refine ⟨show 0 < (q : ℝ) by linarith only [hδ, hq], ?_⟩
    change vecEuclideanNorm (denseSeq (Vec d) n - c₀) + (q : ℝ) < r₀
    have ht := vecEuclideanNorm_add_le (denseSeq (Vec d) n - x) (x - c₀)
    rw [sub_add_sub_cancel] at ht
    linarith only [ht, hn, hq', h, hδ]
  refine ⟨(n, q), ?_, hin (min_le_left _ _), hin (min_le_right _ _)⟩
  change vecEuclideanNorm (x - denseSeq (Vec d) n) < (q : ℝ)
  rw [vecEuclideanNorm_sub_comm]
  exact hn.trans hq

/-- Sitting in a measurably varying ball is a Borel condition. -/
theorem measurableSet_sweepAtomIn (i : ℕ × ℚ) {c : A → Vec d} {r : A → ℝ} (hc : Measurable c)
    (hr : Measurable r) : MeasurableSet {a | sweepAtomIn i (c a) (r a)} := by
  have hn : Measurable fun a => vecEuclideanNorm (denseSeq (Vec d) i.1 - c a) :=
    continuous_vecEuclideanNorm.measurable.comp (measurable_const.sub hc)
  exact (MeasurableSet.const (0 < (i.2 : ℝ))).inter
    (measurableSet_lt (hn.add_const _) hr)

/-- The small balls sitting in some ball of the configuration, among those
balls which meet `B_r(c)`. -/
@[expose] def sweepGoodAtoms (Bs : Set (Label d)) (c : Vec d) (r : ℝ) : Set (ℕ × ℚ) :=
  {i | ∃ β ∈ labelsMeeting (eBall c r) Bs, sweepAtomIn i β.center β.radius}

/-- The union of the balls meeting `B_r(c)` is the union of the good small
balls. -/
theorem ballsSet_labelsMeeting_eq (Bs : Set (Label d)) (c : Vec d) (r : ℝ) :
    ballsSet (labelsMeeting (eBall c r) Bs) =
      ⋃ i ∈ sweepGoodAtoms Bs c r, sweepAtom i := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨β, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hβ, hx⟩ := mem_iUnion.mp hx
    obtain ⟨i, hxi, hi, _⟩ := exists_sweepAtom hx hx
    exact mem_iUnion₂.mpr ⟨i, ⟨β, hβ, hi⟩, hxi⟩
  · intro x hx
    obtain ⟨i, ⟨β, hβ, hi⟩, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨β, hβ, sweepAtom_subset hi hxi⟩

private theorem measurableSet_count_ne_zero {Bs : A → Set (Label d)}
    (hBs : Measurable[inferInstance, ballsSigma] Bs) {E : Set (Label d)} (hE : MeasurableSet E) :
    MeasurableSet {a | ∃ β ∈ Bs a, β ∈ E} := by
  have h : Measurable fun a => (Bs a ∩ E).encard := (measurable_ball_count hE).comp hBs
  have he : {a | ∃ β ∈ Bs a, β ∈ E} = {a | (Bs a ∩ E).encard = 0}ᶜ := by
    ext a
    change (∃ β ∈ Bs a, β ∈ E) ↔ ¬(Bs a ∩ E).encard = 0
    rw [encard_eq_zero, ← ne_eq, ← nonempty_iff_ne_empty]
    rfl
  rw [he]
  exact (h (measurableSet_singleton 0)).compl

private theorem measurableSet_label_atomIn (i : ℕ × ℚ) :
    MeasurableSet {β : Label d | sweepAtomIn i β.center β.radius} := by
  have hm : Measurable (Label.toTuple (d := d)) := Measurable.of_comap_le le_rfl
  exact measurableSet_sweepAtomIn i (measurable_fst.comp hm)
    (measurable_fst.comp (measurable_snd.comp hm))

/-- Goodness of a small ball is a Borel function of the configuration and
the observation ball. -/
theorem measurableSet_sweepGoodAtoms {Bs : A → Set (Label d)}
    (hBs : Measurable[inferInstance, ballsSigma] Bs) {c : A → Vec d} {r : A → ℝ}
    (hc : Measurable c) (hr : Measurable r) (i : ℕ × ℚ) :
    MeasurableSet {a | i ∈ sweepGoodAtoms (Bs a) (c a) (r a)} := by
  have he : {a | i ∈ sweepGoodAtoms (Bs a) (c a) (r a)} = ⋃ m : ℕ × ℚ,
      {a | sweepAtomIn m (c a) (r a)} ∩ {a | ∃ β ∈ Bs a,
        β ∈ {β : Label d | sweepAtomIn i β.center β.radius} ∩
          {β : Label d | sweepAtomIn m β.center β.radius}} := by
    ext a
    rw [mem_iUnion]
    constructor
    · rintro ⟨β, ⟨hβ, y, hy, hy'⟩, hi⟩
      obtain ⟨m, _, hm, hm'⟩ := exists_sweepAtom hy hy'
      exact ⟨m, hm', β, hβ, hi, hm⟩
    · rintro ⟨m, hm, β, hβ, hi, hmβ⟩
      have hne : (sweepAtom (d := d) m).Nonempty := by
        refine ⟨denseSeq (Vec d) m.1, ?_⟩
        change vecEuclideanNorm (denseSeq (Vec d) m.1 - denseSeq (Vec d) m.1) < (m.2 : ℝ)
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact hm.1
      obtain ⟨y, hy⟩ := hne
      exact ⟨β, ⟨hβ, y, sweepAtom_subset hmβ hy, sweepAtom_subset hm hy⟩, hi⟩
  rw [he]
  exact MeasurableSet.iUnion fun m => (measurableSet_sweepAtomIn m hc hr).inter
    (measurableSet_count_ne_zero hBs
      ((measurableSet_label_atomIn i).inter (measurableSet_label_atomIn m)))

/-- The union of all balls of a Borel configuration has a Borel
membership relation. -/
theorem measurableSet_ballsSet_family {Bs : A → Set (Label d)}
    (hBs : Measurable[inferInstance, ballsSigma] Bs) :
    MeasurableSet {q : A × Vec d | q.2 ∈ ballsSet (Bs q.1)} := by
  have he : {q : A × Vec d | q.2 ∈ ballsSet (Bs q.1)} = ⋃ i : ℕ × ℚ,
      (Prod.fst ⁻¹' {a | ∃ β ∈ Bs a, β ∈ {β : Label d | sweepAtomIn i β.center β.radius}}) ∩
        (Prod.snd ⁻¹' sweepAtom i) := by
    ext q
    rw [mem_iUnion]
    constructor
    · intro hq
      obtain ⟨β, hq⟩ := mem_iUnion.mp hq
      obtain ⟨hβ, hq⟩ := mem_iUnion.mp hq
      obtain ⟨i, hxi, hi, _⟩ := exists_sweepAtom hq hq
      exact ⟨i, ⟨β, hβ, hi⟩, hxi⟩
    · rintro ⟨i, ⟨β, hβ, hi⟩, hxi⟩
      exact mem_iUnion₂.mpr ⟨β, hβ, sweepAtom_subset hi hxi⟩
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    ((measurableSet_count_ne_zero hBs (measurableSet_label_atomIn i)).preimage
      measurable_fst).inter ((isOpen_sweepAtom i).measurableSet.preimage measurable_snd)

end IsotropicDrift.Foundations.SweepCore

end
