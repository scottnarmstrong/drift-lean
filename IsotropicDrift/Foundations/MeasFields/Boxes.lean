/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Rational boxes determine set integrals

The closed boxes with rational corners form a π-system generating the Borel σ-algebra of `ℝ^d`.
Consequently, for a family of integrable functions, measurability in the parameter of the integrals
over rational boxes implies measurability of the integrals over every Borel set.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace IsotropicDrift.Foundations.MeasFields

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The closed box with rational corners `a`, `b`. -/
@[expose] def ratBox (a b : Fin d → ℚ) : Set (PDE.Vec d) :=
  Icc (fun i => (a i : ℝ)) (fun i => (b i : ℝ))

/-- Rational boxes are Borel. -/
theorem measurableSet_ratBox (a b : Fin d → ℚ) : MeasurableSet (ratBox a b) :=
  isClosed_Icc.measurableSet

/-- Rational boxes are compact. -/
theorem isCompact_ratBox (a b : Fin d → ℚ) : IsCompact (ratBox a b) :=
  isCompact_Icc

/-- The intersection of two rational boxes is a rational box. -/
theorem ratBox_inter (a b a' b' : Fin d → ℚ) :
    ratBox a b ∩ ratBox a' b' = ratBox (a ⊔ a') (b ⊓ b') := by
  unfold ratBox
  rw [Set.Icc_inter_Icc]
  congr 1
  · funext i
    simp only [Pi.sup_apply, Rat.cast_max]
  · funext i
    simp only [Pi.inf_apply, Rat.cast_min]

/-- Every point of an open set lies in a rational box contained in the set, and one may require
the point to be interior to the box. -/
theorem exists_ratBox_mem_subset {U : Set (PDE.Vec d)} (hU : IsOpen U) {x : PDE.Vec d}
    (hx : x ∈ U) : ∃ a b : Fin d → ℚ, (∀ i, (a i : ℝ) < x i ∧ x i < (b i : ℝ)) ∧
      ratBox a b ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have ha : ∀ i, ∃ q : ℚ, x i - ε / 2 < (q : ℝ) ∧ (q : ℝ) < x i := fun i =>
    exists_rat_btwn (by linarith)
  have hb : ∀ i, ∃ q : ℚ, x i < (q : ℝ) ∧ (q : ℝ) < x i + ε / 2 := fun i =>
    exists_rat_btwn (by linarith)
  choose a ha1 ha2 using ha
  choose b hb1 hb2 using hb
  refine ⟨a, b, fun i => ⟨ha2 i, hb1 i⟩, fun y hy => hball ?_⟩
  rw [Metric.mem_ball]
  refine (dist_pi_lt_iff hε).2 fun i => ?_
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h1 : (a i : ℝ) ≤ y i := hy.1 i
  have h2 : y i ≤ (b i : ℝ) := hy.2 i
  constructor
  · linarith only [h2, hb2 i, hε]
  · linarith only [h1, ha1 i, hε]

/-- An open set is the union of the countably many rational boxes it contains. -/
theorem eq_iUnion_ratBox {U : Set (PDE.Vec d)} (hU : IsOpen U) :
    U = ⋃ p : {p : (Fin d → ℚ) × (Fin d → ℚ) // ratBox p.1 p.2 ⊆ U}, ratBox p.1.1 p.1.2 := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun p => p.2)
  obtain ⟨a, b, hmem, hsub⟩ := exists_ratBox_mem_subset hU hx
  exact mem_iUnion.2 ⟨⟨(a, b), hsub⟩, fun i => (hmem i).1.le, fun i => (hmem i).2.le⟩

/-- Rational boxes generate the Borel σ-algebra of `ℝ^d`. -/
theorem generateFrom_ratBox :
    (inferInstance : MeasurableSpace (PDE.Vec d)) =
      MeasurableSpace.generateFrom
        {S : Set (PDE.Vec d) | ∃ a b : Fin d → ℚ, S = ratBox a b} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [BorelSpace.measurable_eq (α := PDE.Vec d)]
    refine MeasurableSpace.generateFrom_le fun U (hU : IsOpen U) => ?_
    rw [eq_iUnion_ratBox hU]
    refine MeasurableSet.iUnion fun p => ?_
    exact MeasurableSpace.measurableSet_generateFrom ⟨p.1.1, p.1.2, rfl⟩
  · rintro _ ⟨a, b, rfl⟩
    exact measurableSet_ratBox a b

/-- Rational boxes form a π-system. -/
theorem isPiSystem_ratBox :
    IsPiSystem {S : Set (PDE.Vec d) | ∃ a b : Fin d → ℚ, S = ratBox a b} := by
  rintro _ ⟨a, b, rfl⟩ _ ⟨a', b', rfl⟩ -
  exact ⟨_, _, ratBox_inter a b a' b'⟩

/-- The symmetric box of half-side `n`. -/
private theorem iUnion_ratBox_nat :
    ⋃ n : ℕ, ratBox (d := d) (fun _ => -(n : ℚ)) (fun _ => (n : ℚ)) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  refine mem_iUnion.2 ⟨n, ?_⟩
  have h : ∀ i, |x i| ≤ (n : ℝ) := fun i => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans hn
  refine ⟨fun i => ?_, fun i => ?_⟩
  · push_cast
    exact (abs_le.1 (h i)).1
  · push_cast
    exact (abs_le.1 (h i)).2

/-- **The box criterion.** Let `f ω` be integrable for a measure `ν` on `ℝ^d`. If all integrals
over rational boxes are measurable in `ω`, so are the integrals over all Borel sets. -/
theorem measurable_setIntegral_of_ratBox {ν : Measure (PDE.Vec d)} {f : Ω → PDE.Vec d → ℝ}
    (hf : ∀ ω, Integrable (f ω) ν)
    (h : ∀ a b : Fin d → ℚ, Measurable fun ω => ∫ x in ratBox a b, f ω x ∂ν)
    {E : Set (PDE.Vec d)} (hE : MeasurableSet E) :
    Measurable fun ω => ∫ x in E, f ω x ∂ν := by
  have huniv : Measurable fun ω => ∫ x, f ω x ∂ν := by
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) ω => ∫ x in ratBox (fun _ => -(n : ℚ)) (fun _ => (n : ℚ)), f ω x ∂ν)
      (fun n => h _ _) (tendsto_pi_nhds.2 fun ω => ?_)
    have hmono : Monotone fun n : ℕ => ratBox (d := d) (fun _ => -(n : ℚ)) (fun _ => (n : ℚ)) := by
      intro m n hmn
      refine Icc_subset_Icc (fun i => ?_) (fun i => ?_)
      · push_cast
        exact neg_le_neg (Nat.cast_le.2 hmn)
      · push_cast
        exact Nat.cast_le.2 hmn
    have hlim := tendsto_setIntegral_of_monotone (μ := ν) (f := f ω)
      (fun n : ℕ => measurableSet_ratBox (d := d) (fun _ => -(n : ℚ)) (fun _ => (n : ℚ)))
      hmono (hf ω).integrableOn
    rwa [iUnion_ratBox_nat, setIntegral_univ] at hlim
  induction E, hE using MeasurableSpace.induction_on_inter generateFrom_ratBox
    isPiSystem_ratBox with
  | empty =>
    simp only [Measure.restrict_empty, integral_zero_measure]
    exact measurable_const
  | basic t ht =>
    obtain ⟨a, b, rfl⟩ := ht
    exact h a b
  | compl t htm ih =>
    have heq : (fun ω => ∫ x in tᶜ, f ω x ∂ν) =
        fun ω => (∫ x, f ω x ∂ν) - ∫ x in t, f ω x ∂ν := by
      funext ω
      exact setIntegral_compl htm (hf ω)
    rw [heq]
    exact huniv.sub ih
  | iUnion s hdisj hsm ih =>
    refine measurable_of_tendsto_metrizable
      (f := fun (N : ℕ) ω => ∑ n ∈ Finset.range N, ∫ x in s n, f ω x ∂ν)
      (fun N => Finset.measurable_sum _ fun n _ => ih n) (tendsto_pi_nhds.2 fun ω => ?_)
    exact (hasSum_integral_iUnion hsm hdisj (hf ω).integrableOn).tendsto_sum_nat

end IsotropicDrift.Foundations.MeasFields
