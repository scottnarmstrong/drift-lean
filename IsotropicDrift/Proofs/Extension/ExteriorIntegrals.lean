/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Proofs.Extension.MeasurableExterior
import IsotropicDrift.Proofs.FixedObstacle.BorelStages
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# Measurable integrals of data off a moving obstacle

Read the input only on fixed bounded Borel sets contained in the open
exterior. The values of a Sobolev representative on the obstacle need
no integrability condition.
-/

public section

open MeasureTheory PDE Set TopologicalSpace Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {A : Type*} [MeasurableSpace A]

private noncomputable def exteriorBasis (d : ℕ) (i : ℕ) : Set (Vec d) :=
  (Encodable.decode (α := countableBasis (Vec d)) i).elim ∅ Subtype.val

private theorem isOpen_exteriorBasis (d : ℕ) (i : ℕ) : IsOpen (exteriorBasis d i) := by
  unfold exteriorBasis
  cases Encodable.decode (α := countableBasis (Vec d)) i with
  | none => exact isOpen_empty
  | some w => exact isOpen_of_mem_countableBasis w.property

private theorem exists_exteriorBasis_subset {E : Set (Vec d)} (hE : IsOpen E)
    {x : Vec d} (hx : x ∈ E) : ∃ i, x ∈ exteriorBasis d i ∧ exteriorBasis d i ⊆ E := by
  obtain ⟨w, hw, hxw, hsub⟩ := (isBasis_countableBasis (Vec d)).exists_subset_of_mem_open hx hE
  let i : countableBasis (Vec d) := ⟨w, hw⟩
  refine ⟨Encodable.encode i, ?_⟩
  simpa only [exteriorBasis, Encodable.encodek, Option.elim_some] using And.intro hxw hsub

/-- The integral of the datum over a bounded Borel window intersected with
the moving exterior is measurable in the balls and the local integrals of
the datum. -/
theorem measurable_integral_exterior {B : A → Set (Label d)}
    (hB : Measurable[inferInstance, ballsSigma] B) {u : A → Vec d → ℝ}
    (hread : ∀ S : BoundedBorel (univ : Set (Vec d)), Measurable fun a => ∫ x in S.val, u a x)
    (hdata : ∀ a (S : BoundedBorel (univ : Set (Vec d))),
      IntegrableOn (u a) (S.val ∩ (obstacleSet (B a))ᶜ)) (S : BoundedBorel (univ : Set (Vec d))) :
    Measurable fun a => ∫ x in S.val ∩ (obstacleSet (B a))ᶜ, u a x := by
  classical
  let E (a : A) := (obstacleSet (B a))ᶜ
  let V (i : ℕ) := exteriorBasis d i
  let W (n : ℕ) (a : A) := S.val ∩ ⋃ i : Fin n, ⋃ (_ : V i.val ⊆ E a), V i.val
  have hm (i : ℕ) : MeasurableSet {a | V i ⊆ E a} :=
    measurableSet_subset_exterior hB (isOpen_exteriorBasis d i)
  have hV (i : ℕ) : MeasurableSet (V i) := (isOpen_exteriorBasis d i).measurableSet
  have hW (n : ℕ) (a : A) : MeasurableSet (W n a) :=
    S.property.1.inter (MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun _ => hV i.val)
  have h_read (n : ℕ) : Measurable fun a => ∫ x in W n a, u a x := by
    let sel (a : A) (i : Fin n) : Bool := decide (V i.val ⊆ E a)
    let F (s : Fin n → Bool) : Set (Vec d) := S.val ∩ ⋃ i : Fin n, ⋃ (_ : s i = true), V i.val
    have hsel (s : Fin n → Bool) : MeasurableSet {a | sel a = s} := by
      have he : {a | sel a = s} = ⋂ i : Fin n, {a | sel a i = s i} := by
        ext a
        simp only [mem_ofPred_eq, mem_iInter, funext_iff]
      rw [he]
      refine MeasurableSet.iInter fun i => ?_
      cases hi : s i with
      | false =>
        have hc : MeasurableSet {a | ¬ V i.val ⊆ E a} := (hm i.val).compl
        simpa only [sel, hi, decide_eq_false_iff_not] using hc
      | true =>
        simpa only [sel, hi, decide_eq_true_eq] using hm i.val
    have hf (s : Fin n → Bool) : Measurable fun a => ∫ x in F s, u a x :=
      hread ⟨F s, S.property.1.inter (MeasurableSet.iUnion fun i =>
        MeasurableSet.iUnion fun _ => hV i.val), S.property.2.1.subset inter_subset_left,
        subset_univ _⟩
    have he (a : A) : W n a = F (sel a) := by
      simp only [W, F, sel, decide_eq_true_eq]
    simp_rw [he]
    exact measurable_by_countable_cases sel hsel hf
  refine measurable_of_tendsto_metrizable h_read (tendsto_pi_nhds.mpr fun a => ?_)
  have hmono : Monotone (fun n => W n a) := by
    intro n m hnm x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.2
    exact ⟨hx.1, mem_iUnion.mpr ⟨Fin.castLE hnm i, hi⟩⟩
  have he : (⋃ n, W n a) = S.val ∩ E a := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hxS, hxW⟩ := mem_iUnion.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxW
      obtain ⟨h, hxV⟩ := mem_iUnion.mp hi
      exact ⟨hxS, h hxV⟩
    · rintro ⟨hxS, hxE⟩
      obtain ⟨i, hxi, hi⟩ := exists_exteriorBasis_subset isClosed_closure.isOpen_compl hxE
      exact mem_iUnion.mpr ⟨i + 1, hxS, mem_iUnion.mpr
        ⟨⟨i, Nat.lt_succ_self i⟩, mem_iUnion.mpr ⟨hi, hxi⟩⟩⟩
  have hI : IntegrableOn (u a) (⋃ n, W n a) := he.symm ▸ hdata a S
  simpa only [he] using tendsto_setIntegral_of_monotone (fun n => hW n a) hmono hI

private theorem measurable_simpleIntegral_exterior {B : A → Set (Label d)} {u : A → Vec d → ℝ}
    (hread : ∀ S : BoundedBorel (univ : Set (Vec d)),
      Measurable fun a => ∫ x in S.val ∩ (obstacleSet (B a))ᶜ, u a x)
    (hdata : ∀ a (S : BoundedBorel (univ : Set (Vec d))),
      IntegrableOn (u a) (S.val ∩ (obstacleSet (B a))ᶜ))
    (S : BoundedBorel (univ : Set (Vec d))) (f : SimpleFunc (Vec d) ℝ) :
    Measurable fun a => ∫ x in S.val ∩ (obstacleSet (B a))ᶜ, f x * u a x := by
  classical
  let T (c : ℝ) := f ⁻¹' {c}
  have hT (c : ℝ) : MeasurableSet (T c) := f.measurable (measurableSet_singleton c)
  have hsum (a : A) (x : Vec d) :
      f x * u a x = ∑ c ∈ f.range, (T c).indicator (fun y => c * u a y) x := by
    rw [Finset.sum_eq_single (f x)]
    · have hx : x ∈ T (f x) := rfl
      rw [indicator_of_mem hx]
    · intro c _ hc
      have hx : x ∉ T c := fun h => hc (Eq.symm h)
      rw [indicator_of_notMem hx]
    · exact fun h => (h (f.mem_range_self x)).elim
  have he (a : A) :
      (∫ x in S.val ∩ (obstacleSet (B a))ᶜ, f x * u a x) =
        ∑ c ∈ f.range, c * ∫ x in (S.val ∩ T c) ∩ (obstacleSet (B a))ᶜ, u a x := by
    simp_rw [hsum a]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro c _
      rw [integral_indicator (hT c), Measure.restrict_restrict (hT c), integral_const_mul]
      rw [← inter_assoc, inter_comm (T c) S.val]
    · intro c _
      exact ((hdata a S).const_mul c).indicator (hT c)
  simp_rw [he]
  refine Finset.measurable_sum _ fun c _ => measurable_const.mul ?_
  exact hread ⟨S.val ∩ T c, S.property.1.inter (hT c),
    S.property.2.1.subset inter_subset_left, subset_univ _⟩

/-- Bounded measurable weights can be integrated against the exterior
datum using the same local integral generators. -/
theorem measurable_integral_mul_exterior {B : A → Set (Label d)} {u : A → Vec d → ℝ}
    (hread : ∀ S : BoundedBorel (univ : Set (Vec d)),
      Measurable fun a => ∫ x in S.val ∩ (obstacleSet (B a))ᶜ, u a x)
    (hdata : ∀ a (S : BoundedBorel (univ : Set (Vec d))),
      IntegrableOn (u a) (S.val ∩ (obstacleSet (B a))ᶜ))
    (S : BoundedBorel (univ : Set (Vec d))) {f : Vec d → ℝ} (hf : Measurable f)
    (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Measurable fun a => ∫ x in S.val ∩ (obstacleSet (B a))ᶜ, f x * u a x := by
  let h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let s (n : ℕ) := SimpleFunc.approxOn f hf (Icc 0 1) 0 h₀ n
  refine measurable_of_tendsto_metrizable
    (fun n => measurable_simpleIntegral_exterior hread hdata S (s n))
    (tendsto_pi_nhds.mpr fun a => ?_)
  have hnorm (n : ℕ) (x : Vec d) : ‖s n x‖ ≤ 1 := by
    have h := SimpleFunc.approxOn_mem hf h₀ n x
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have ha := hdata a S
  apply tendsto_integral_of_dominated_convergence (fun x => ‖u a x‖)
  · intro n
    exact (s n).measurable.aestronglyMeasurable.mul ha.aestronglyMeasurable
  · exact ha.norm
  · intro n
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hnorm n x)
  · exact Eventually.of_forall fun x =>
      (SimpleFunc.tendsto_approxOn hf h₀ (subset_closure (hb x))).mul tendsto_const_nhds

end IsotropicDrift.Construction

end
