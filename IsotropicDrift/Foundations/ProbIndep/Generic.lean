/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration

/-!
# Mutual independence from pairwise separation (generic)

Assumption (A3) gives pairwise independence of local `σ`-algebras attached to separated sets. The
paper iterates it, testing a set against the union of the earlier ones, to obtain *mutual*
independence of finitely many separated sets. This file proves that step for an abstract family of
`σ`-algebras `F U` and an abstract separation relation `Sep`, and derives the `iIndepFun` and
product-expectation corollaries.

Pattern from CoarseGraining:
`Homogenization.Source.Coarse.iIndep_localSigma_of_pairwise_euclideanUnitSeparated`
(re-proved here for an abstract family).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace IsotropicDrift.Foundations

variable {Ω X ι : Type*} [MeasurableSpace Ω]

/-- Mutual independence of `F (V i)` from the pairwise independence of `F U`, `F V` for `Sep U V`,
monotonicity of `F`, and stability of `Sep` under nonempty finite unions in the second argument. -/
theorem iIndep_of_pairwise_sep (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Set X → MeasurableSpace Ω) (Sep : Set X → Set X → Prop)
    (hmono : ∀ U V, U ⊆ V → F U ≤ F V)
    (hA3 : ∀ U V, Sep U V → Indep (F U) (F V) P)
    (hunion : ∀ (U : Set X) (V : ι → Set X) (s : Finset ι),
      s.Nonempty → (∀ i ∈ s, Sep U (V i)) → Sep U (⋃ i ∈ s, V i))
    (V : ι → Set X) (hV : Pairwise fun i j => Sep (V i) (V j)) :
    iIndep (fun i => F (V i)) P := by
  classical
  rw [iIndep_iff]
  intro s f hf
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    have hsep : Sep (V i) (⋃ j ∈ s, V j) :=
      hunion _ _ _ hne fun j hj => hV (fun h => hi (h ▸ hj))
    have hs_meas : MeasurableSet[F (⋃ j ∈ s, V j)] (⋂ j ∈ s, f j) := by
      refine Finset.measurableSet_biInter s fun j hj => ?_
      exact hmono (V j) _ (Set.subset_biUnion_of_mem hj) _ (hf j (by simp [hj]))
    have h_inter : P (f i ∩ ⋂ j ∈ s, f j) = P (f i) * P (⋂ j ∈ s, f j) :=
      (Indep_iff _ _ P).1 (hA3 _ _ hsep) _ _ (hf i (by simp)) hs_meas
    calc P (⋂ j ∈ insert i s, f j) = P (f i ∩ ⋂ j ∈ s, f j) := by simp
      _ = P (f i) * P (⋂ j ∈ s, f j) := h_inter
      _ = P (f i) * ∏ j ∈ s, P (f j) := by rw [ih fun j hj => hf j (by simp [hj])]
      _ = ∏ j ∈ insert i s, P (f j) := by simp [Finset.prod_insert, hi]

/-- Random variables measurable with respect to `F (V i)` are mutually independent. -/
theorem iIndepFun_of_pairwise_sep (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Set X → MeasurableSpace Ω) (Sep : Set X → Set X → Prop)
    (hmono : ∀ U V, U ⊆ V → F U ≤ F V)
    (hA3 : ∀ U V, Sep U V → Indep (F U) (F V) P)
    (hunion : ∀ (U : Set X) (V : ι → Set X) (s : Finset ι),
      s.Nonempty → (∀ i ∈ s, Sep U (V i)) → Sep U (⋃ i ∈ s, V i))
    (V : ι → Set X) (hV : Pairwise fun i j => Sep (V i) (V j))
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {Y : ∀ i, Ω → β i}
    (hY : ∀ i, Measurable[F (V i)] (Y i)) : iIndepFun Y P := by
  rw [iIndepFun_iff_iIndep, iIndep_iff]
  intro s f hf
  exact (iIndep_iff _ P).1 (iIndep_of_pairwise_sep P F Sep hmono hA3 hunion V hV) s
    (fun i hi => (hY i).comap_le (f i) (hf i hi))

/-- Expectation of a product of real random variables measurable with respect to `F (V i)` over a
finite pairwise separated family. -/
theorem integral_prod_of_pairwise_sep [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Set X → MeasurableSpace Ω) (Sep : Set X → Set X → Prop)
    (hmono : ∀ U V, U ⊆ V → F U ≤ F V) (hle : ∀ U, F U ≤ ‹MeasurableSpace Ω›)
    (hA3 : ∀ U V, Sep U V → Indep (F U) (F V) P)
    (hunion : ∀ (U : Set X) (V : ι → Set X) (s : Finset ι),
      s.Nonempty → (∀ i ∈ s, Sep U (V i)) → Sep U (⋃ i ∈ s, V i))
    (V : ι → Set X) (hV : Pairwise fun i j => Sep (V i) (V j))
    {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable[F (V i)] (Y i)) :
    ∫ ω, ∏ i, Y i ω ∂P = ∏ i, ∫ ω, Y i ω ∂P :=
  (iIndepFun_of_pairwise_sep P F Sep hmono hA3 hunion V hV hY).integral_fun_prod_eq_prod_integral
    fun i => ((hY i).mono (hle _) le_rfl).aestronglyMeasurable
