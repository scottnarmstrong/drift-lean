/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.LocalGradientLp

/-!
# Gradient integrability up to round-domain boundaries

The compact cover by interior and reflected half-ball estimates gives
finite-exponent gradient integrability for Section 4 of an earlier version,
and the ball projection in Section 12 of an earlier version.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

/-- Membership in Lᵖ on two measurable sets gives membership on their union. -/
theorem memLpOn_union {p : ℝ≥0∞} {U V : Set (Vec d)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) {f : Vec d → ℝ}
    (hu : MemLpOn U p f) (hv : MemLpOn V p f) :
    MemLpOn (U ∪ V) p f := by
  have h₁ : MemLp (U.indicator f) p volume := (memLp_indicator_iff_restrict hU).mpr hu
  have h₂ : MemLp ((V \ U).indicator f) p volume :=
    (memLp_indicator_iff_restrict (hV.diff hU)).mpr (memLpOn_mono sdiff_subset hv)
  apply (memLp_indicator_iff_restrict (hU.union hV)).mp
  have he : (U ∪ V).indicator f = U.indicator f + (V \ U).indicator f := by
    funext x
    by_cases hxu : x ∈ U <;> by_cases hxv : x ∈ V <;>
      simp [hxu, hxv, Pi.add_apply]
  rw [he]
  exact h₁.add h₂

private theorem memLpOn_biUnion_finset {ι : Type*} {p : ℝ≥0∞}
    (s : Finset ι) (V : ι → Set (Vec d)) {f : Vec d → ℝ}
    (hV : ∀ i, MeasurableSet (V i)) (hf : ∀ i ∈ s, MemLpOn (V i) p f) :
    MemLpOn (⋃ i ∈ s, V i) p f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
      MemLpOn, volumeOn, Measure.restrict_empty, memLp_measure_zero]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact memLpOn_union (hV a) (MeasurableSet.biUnion s.countable_toSet fun i _ => hV i)
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Local (L^p) membership on neighborhoods of a compact closure
gives global (L^p) membership on the bounded open domain. -/
theorem memLpOn_of_local_on_closure {Ω : Set (Vec d)} {p : ℝ≥0∞}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {f : Vec d → ℝ}
    (h : ∀ x ∈ closure Ω, ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧ MemLpOn (Ω ∩ V) p f) :
    MemLpOn Ω p f := by
  classical
  choose V hO hmem hF using fun x : closure Ω => h x x.2
  obtain ⟨s, hs⟩ := hb.isCompact_closure.elim_finite_subcover V hO
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  refine memLpOn_mono ?_ (memLpOn_biUnion_finset s (fun i => Ω ∩ V i)
    (fun i => (ho.inter (hO i)).measurableSet) (fun i _ => hF i))
  intro x hx
  obtain ⟨i, hi, hxV⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
  exact mem_iUnion₂.mpr ⟨i, hi, hx, hxV⟩

private theorem gradMemLpOn_of_local_on_closure {Ω : Set (Vec d)} {p : ℝ≥0∞}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {G : Vec d → Vec d}
    (h : ∀ x ∈ closure Ω, ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧ GradMemLpOn (Ω ∩ V) p G) :
    GradMemLpOn Ω p G := fun i => memLpOn_of_local_on_closure ho hb fun x hx => by
  obtain ⟨V, hV, hxV, hG⟩ := h x hx
  exact ⟨V, hV, hxV, hG i⟩

private theorem exists_local_gradMemLpOn_at_roundAnnulus_outer
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u : H1Function (roundAnnulus (0 : Vec d) a b)} {F : Vec d → Vec d}
    (hu : IsWeakSolution u 0 F) {p : ℝ} (hp : 2 ≤ p)
    (hF : GradMemLpOn (roundAnnulus 0 a b) (ENNReal.ofReal p) F)
    {x : Vec d} (hx : vecEuclideanNorm x = b) :
    ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧
      GradMemLpOn (roundAnnulus 0 a b ∩ V) (ENNReal.ofReal p) u.grad := by
  have hb := ha.trans hab
  have hbound := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
    hb).isBoundedDomain.isBounded.subset (roundAnnulus_subset_ball 0 a hb)
  refine hu.exists_local_gradMemLpOn_of_sphere_wall hd (isOpen_roundAnnulus ..) hbound
    hp hF hb hab (lt_add_one b) true (fun r hr har hrb _ => ?_) hx
  rw [signedSphereSide_true hr hrb]
  ext y
  change (r < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < b) ↔ _
  change _ ↔ (a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < b) ∧
    (r < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < b ^ 2 / r)
  have hrec : b < b ^ 2 / r := (lt_div_iff₀ hr).2 (by
    nlinarith only [mul_lt_mul_of_pos_left hrb hb])
  exact ⟨fun h => ⟨⟨har.trans h.1, h.2⟩, h.1, h.2.trans hrec⟩,
    fun h => ⟨h.2.1, h.1.2⟩⟩

private theorem exists_local_gradMemLpOn_at_roundAnnulus_inner
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u : H1Function (roundAnnulus (0 : Vec d) a b)} {F : Vec d → Vec d}
    (hu : IsWeakSolution u 0 F) {p : ℝ} (hp : 2 ≤ p)
    (hF : GradMemLpOn (roundAnnulus 0 a b) (ENNReal.ofReal p) F)
    {x : Vec d} (hx : vecEuclideanNorm x = a) :
    ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧
      GradMemLpOn (roundAnnulus 0 a b ∩ V) (ENNReal.ofReal p) u.grad := by
  have hb := ha.trans hab
  have hbound := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
    hb).isBoundedDomain.isBounded.subset (roundAnnulus_subset_ball 0 a hb)
  refine hu.exists_local_gradMemLpOn_of_sphere_wall hd (isOpen_roundAnnulus ..) hbound
    hp hF ha ha hab false (fun r hr _ hra htop => ?_) hx
  rw [signedSphereSide_true hr hra]
  ext y
  change (a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < a ^ 2 / r) ↔ _
  change _ ↔ (a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < b) ∧
    (r < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < a ^ 2 / r)
  exact ⟨fun h => ⟨⟨h.1, h.2.trans htop⟩, hra.trans h.1, h.2⟩,
    fun h => ⟨h.1.1, h.2.2⟩⟩

/-- On a whole centered round annulus, the gradient of the energy Neumann
flux projection lies in Lᵖ, including p = 2d. -/
theorem IsWeakSolution.gradMemLpOn_roundAnnulus_zero (hd : 2 ≤ d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u : H1Function (roundAnnulus (0 : Vec d) a b)} {F : Vec d → Vec d}
    (hu : IsWeakSolution u 0 F) {p : ℝ} (hp : 2 ≤ p)
    (hF : GradMemLpOn (roundAnnulus 0 a b) (ENNReal.ofReal p) F) :
    GradMemLpOn (roundAnnulus 0 a b) (ENNReal.ofReal p) u.grad := by
  let Ω := roundAnnulus (0 : Vec d) a b
  have ho : IsOpen Ω := isOpen_roundAnnulus ..
  have hb := ha.trans hab
  have hbound := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
    hb).isBoundedDomain.isBounded.subset (roundAnnulus_subset_ball 0 a hb)
  have hclosed : closure Ω ⊆ Set.preimage vecEuclideanNorm (Icc a b) := by
    refine closure_minimal ?_ (isClosed_Icc.preimage continuous_vecEuclideanNorm)
    intro x hx
    change a < vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) < b at hx
    rw [sub_zero] at hx
    exact ⟨hx.1.le, hx.2.le⟩
  refine gradMemLpOn_of_local_on_closure ho hbound (fun x hx => ?_)
  have hn : vecEuclideanNorm x ∈ Icc a b := hclosed hx
  rcases hn.1.eq_or_lt with hlow | hlow
  · exact exists_local_gradMemLpOn_at_roundAnnulus_inner hd ha hab hu hp hF hlow.symm
  rcases hn.2.eq_or_lt with hhigh | hhigh
  · exact exists_local_gradMemLpOn_at_roundAnnulus_outer hd ha hab hu hp hF hhigh
  · have hx' : x ∈ Ω := by
      change a < vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) < b
      rw [sub_zero]
      exact ⟨hlow, hhigh⟩
    exact hu.exists_local_gradMemLpOn_of_mem ho hbound hp hF hx'

/-- The round-ball projection has its gradient in Lᵖ up to the outer wall. -/
theorem IsWeakSolution.gradMemLpOn_euclideanBall_zero (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r)
    {u : H1Function (euclideanBall (0 : Vec d) r)} {F : Vec d → Vec d}
    (hu : IsWeakSolution u 0 F) {p : ℝ} (hp : 2 ≤ p)
    (hF : GradMemLpOn (euclideanBall 0 r) (ENNReal.ofReal p) F) :
    GradMemLpOn (euclideanBall 0 r) (ENNReal.ofReal p) u.grad := by
  let Ω := euclideanBall (0 : Vec d) r
  have ho : IsOpen Ω := isOpen_euclideanBall ..
  have hb := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) hr).isBoundedDomain.isBounded
  have hn : closure Ω ⊆ euclideanClosedBall (0 : Vec d) r :=
    closure_minimal (euclideanBall_subset_euclideanClosedBall _ _) (isClosed_euclideanClosedBall ..)
  refine gradMemLpOn_of_local_on_closure ho hb fun x hx => ?_
  have hle := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr.le).mp (hn hx)
  rw [sub_zero] at hle
  rcases hle.eq_or_lt with hwall | hin
  · refine hu.exists_local_gradMemLpOn_of_sphere_wall hd ho hb hp hF hr hr (lt_add_one r)
      true (fun a ha _ har _ => ?_) hwall
    rw [signedSphereSide_true ha har]
    ext y
    change (a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < r) ↔ _
    change _ ↔ y ∈ euclideanBall 0 r ∧
      (a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < r ^ 2 / a)
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
    have hrec : r < r ^ 2 / a := (lt_div_iff₀ ha).2 (by
      nlinarith only [mul_lt_mul_of_pos_left har hr])
    exact ⟨fun h => ⟨h.2, h.1, h.2.trans hrec⟩, fun h => ⟨h.2.1, h.1⟩⟩
  · have hx' : x ∈ Ω := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mpr
      (by simpa only [sub_zero] using hin)
    exact hu.exists_local_gradMemLpOn_of_mem ho hb hp hF hx'

end IsotropicDrift.Foundations.Neumann
