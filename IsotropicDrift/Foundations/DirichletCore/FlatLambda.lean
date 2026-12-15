/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFlat
import IsotropicDrift.Foundations.Flattening.OperatorAssembly
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# The radius weight in the current bound

The paper, Section 8 and
Section 11, used at Section 15.
-/

public section

open Set PDE
open IsotropicDrift.Construction
open IsotropicDrift.Foundations.Flattening

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {Ω : Set (Vec d)} {Ls : Set (Label d)}
variable {ζ : Label d → Vec d → ℝ}

private theorem samplingBall_eq (β : Label d) (hr : 0 < β.radius) :
    eBall β.center β.radius = euclideanBall β.center β.radius := by
  ext x
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm

private noncomputable def samplingFamilyOfFlatHyp (h : FlatHyp Ω Ls ζ) :
    Σ C : ℝ, SamplingFamily d Ls Ω C := by
  classical
  let : Fintype Ls := h.2.1.fintype
  have hr (i : Ls) : 0 < i.val.radius := (h.2.2.1 i.val i.property).1
  choose Li hLi using fun i : Ls => (h.2.2.2.2 i.val i.property).2.1
  let C := ∑ i : Ls, (Li i : ℝ) * i.val.radius
  refine ⟨C, {
    center := fun i => i.val.center
    radius := fun i => i.val.radius
    generation := fun i => i.val.generation
    cutoff := fun i => ζ i.val
    core := fun _ => ∅
    radius_pos := hr
    closure_subset := fun i => ?_
    disjoint_same := fun {i j} hne he => ?_
    cutoff_nonneg := fun i x => ((h.2.2.2.2 i.val i.property).1 x).1
    cutoff_le_one := fun i x => ((h.2.2.2.2 i.val i.property).1 x).2
    support_subset := fun i => ?_
    compact_support := fun i => (h.2.2.2.2 i.val i.property).2.2.1
    core_measurable := fun _ => MeasurableSet.empty
    core_subset := fun _ => empty_subset _
    cutoff_eq_one := fun _ _ hx => hx.elim
    cutoff_lipschitz := fun i x y => ?_
    cutoff_const := fun {i j} hj => ?_ }⟩
  · rw [← samplingBall_eq i.val (hr i)]
    exact (h.2.2.1 i.val i.property).2
  · rw [← samplingBall_eq i.val (hr i), ← samplingBall_eq j.val (hr j)]
    exact h.2.2.2.1 i.val i.property j.val j.property (fun he => hne (Subtype.ext he)) he
  · rw [← samplingBall_eq i.val (hr i)]
    exact (h.2.2.2.2 i.val i.property).2.2.2.1
  · have hi : (Li i : ℝ) ≤ C / i.val.radius := (le_div_iff₀ (hr i)).2
      (Finset.single_le_sum (f := fun j : Ls => (Li j : ℝ) * j.val.radius)
        (fun j _ => mul_nonneg (NNReal.zero_le_coe) (hr j).le) (Finset.mem_univ i))
    have hxy := (hLi i).dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at hxy
    exact hxy.trans ((mul_le_mul_of_nonneg_left (norm_le_vecEuclideanNorm _) NNReal.zero_le_coe).trans
      (mul_le_mul_of_nonneg_right hi (vecEuclideanNorm_nonneg _)))
  · obtain ⟨a, ha⟩ := (h.2.2.2.2 i.val i.property).2.2.2.2.2 j.val j.property hj
    refine ⟨a, fun x hx => ha x ?_⟩
    rwa [samplingBall_eq j.val (hr j)]

private theorem flatOmega_eq_weight (h : FlatHyp Ω Ls ζ) (i : Ls) (x : Vec d)
    [Fintype Ls] :
    flatOmega Ls ζ i.val x = (samplingFamilyOfFlatHyp h).2.weight i x := by
  classical
  unfold flatOmega SamplingFamily.weight
  change ζ i.val x *
    (∏ᶠ j ∈ Ls, ∏ᶠ (_ : i.val.generation < j.generation), (1 - ζ j x)) =
    ζ i.val x * ∏ j ∈ Finset.univ.filter (fun j : Ls => i.val.generation < j.val.generation),
      (1 - ζ j.val x)
  congr 1
  rw [finprod_mem_eq_toFinset_prod, ← Finset.prod_set_coe, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : i.val.generation < j.val.generation
  · let : Unique (i.val.generation < j.val.generation) :=
      ⟨⟨hj⟩, fun _ => Subsingleton.elim _ _⟩
    rw [finprod_unique, ite_eq_left hj]
  · let : IsEmpty (i.val.generation < j.val.generation) := ⟨hj⟩
    rw [finprod_of_isEmpty, ite_eq_right hj]

private theorem flatLambda_eq_radiusWeight (h : FlatHyp Ω Ls ζ) [Fintype Ls] :
    flatLambda Ls ζ = (samplingFamilyOfFlatHyp h).2.radiusWeight := by
  classical
  funext x
  unfold flatLambda SamplingFamily.radiusWeight
  rw [finsum_mem_eq_toFinset_sum, ← Finset.sum_set_coe]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (i.val.radius * ·) (flatOmega_eq_weight h i x)

/-- The radius weight is a continuous multiplier. -/
theorem continuous_flatLambda (h : FlatHyp Ω Ls ζ) : Continuous (flatLambda Ls ζ) := by
  let : Fintype Ls := h.2.1.fintype
  rw [flatLambda_eq_radiusWeight h]
  exact (samplingFamilyOfFlatHyp h).2.radiusWeight_continuous

/-- The radius weight is nonnegative and at most any common upper bound
on the sampling radii, as used for the constitutive estimate at Section 11. -/
theorem flatLambda_nonneg_le (h : FlatHyp Ω Ls ζ) {r : ℝ} (hr : 0 ≤ r)
    (hRad : ∀ β ∈ Ls, β.radius ≤ r) (x : Vec d) :
    0 ≤ flatLambda Ls ζ x ∧ flatLambda Ls ζ x ≤ r := by
  classical
  let : Fintype Ls := h.2.1.fintype
  let A := (samplingFamilyOfFlatHyp h).2
  rw [flatLambda_eq_radiusWeight h]
  change 0 ≤ ∑ i : Ls, i.val.radius * A.weight i x ∧
    (∑ i : Ls, i.val.radius * A.weight i x) ≤ r
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (A.radius_pos i).le (A.weight_nonneg i x), ?_⟩
  have hW : (∑ i : Ls, A.weight i x) ≤ 1 := by
    rw [← A.pi_add_sum_weight x]
    exact le_add_of_nonneg_left (A.pi_nonneg x)
  calc
    _ ≤ ∑ i : Ls, r * A.weight i x :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hRad i.val i.property)
        (A.weight_nonneg i x)
    _ = r * ∑ i : Ls, A.weight i x := (Finset.mul_sum ..).symm
    _ ≤ r := (mul_le_mul_of_nonneg_left hW hr).trans_eq (mul_one r)

end IsotropicDrift.Foundations.DirichletCore
