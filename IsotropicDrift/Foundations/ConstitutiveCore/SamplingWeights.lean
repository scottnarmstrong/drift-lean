/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFlat
import IsotropicDrift.Foundations.Flattening.OperatorAssembly
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The radius multiplier for the current estimate

The averaging weights are nonnegative and have sum at most one. The
multiplier `Λ` is bounded by the largest sampling radius
(Section 8, Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open IsotropicDrift.Construction
open IsotropicDrift.Foundations.Flattening

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {C : Set (Vec d)} {S : Set (Label d)} {ζ : Label d → Vec d → ℝ}

private theorem eBall_eq_sample {s : Label d} (hs : 0 < s.radius) :
    eBall s.center s.radius = euclideanBall s.center s.radius :=
  Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt hs).symm

private theorem eq_radiusWeight [Fintype S] {L : ℝ} (A : SamplingFamily d S C L)
    (hr : A.radius = fun i => i.val.radius) (hg : A.generation = fun i => i.val.generation)
    (hζ : A.cutoff = fun i => ζ i.val) :
    flatLambda S ζ = A.radiusWeight := by
  classical
  funext x
  rw [flatLambda, SamplingFamily.radiusWeight, finsum_mem_eq_toFinset_sum]
  rw [← Finset.sum_set_coe S]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr, SamplingFamily.weight, hζ, hg, flatOmega]
  congr 2
  let T := {j ∈ S | i.val.generation < j.generation}
  have hT : T.Finite := S.toFinite.subset inter_subset_left
  rw [show (∏ᶠ (β' ∈ S) (_ : i.val.generation < β'.generation), (1 - ζ β' x)) =
      ∏ᶠ β' ∈ T, (1 - ζ β' x) by
    simp only [T, finprod_mem_def, Set.mulIndicator, mem_ofPred_eq]
    congr 1
    funext j
    split_ifs <;> simp_all]
  rw [finprod_mem_eq_finite_toFinset_prod _ hT]
  let e : S ↪ Label d := ⟨Subtype.val, Subtype.val_injective⟩
  have he : hT.toFinset = (Finset.univ.filter fun j : S =>
      i.val.generation < j.val.generation).map e := by
    ext j
    constructor
    · intro hj
      have h := hT.mem_toFinset.mp hj
      exact Finset.mem_map.mpr ⟨⟨j, h.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩
    · intro hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      exact hT.mem_toFinset.mpr ⟨k.property, (Finset.mem_filter.mp hk).2⟩
  rw [he, Finset.prod_map]
  rfl

/-- For a valid flattening family the multiplier in the localized bound is
continuous, nonnegative and at most the largest sampling radius (Section 8). -/
theorem flatLambda_continuous_nonneg_le (hFlat : FlatHyp C S ζ) {r : ℝ} (hr : 0 ≤ r)
    (hR : ∀ β ∈ S, β.radius ≤ r) :
    Continuous (flatLambda S ζ) ∧ ∀ x, 0 ≤ flatLambda S ζ x ∧ flatLambda S ζ x ≤ r := by
  classical
  obtain ⟨_, hfin, hB, hd, hcut⟩ := hFlat
  let : Fintype S := hfin.fintype
  have Hlip (i : S) := (hcut i i.property).2.1
  choose K hK using Hlip
  let L : ℝ := ∑ i : S, (K i : ℝ) * i.val.radius
  have hpos (i : S) := (hB i i.property).1
  let A : SamplingFamily d S C L :=
    { center := fun i => i.val.center
      radius := fun i => i.val.radius
      generation := fun i => i.val.generation
      cutoff := fun i => ζ i.val
      core := fun _ => ∅
      radius_pos := hpos
      closure_subset := fun i => eBall_eq_sample (hpos i) ▸ (hB i i.property).2
      disjoint_same := by
        intro i j hne hgen
        rw [← eBall_eq_sample (hpos i), ← eBall_eq_sample (hpos j)]
        exact hd i i.property j j.property (fun h => hne (Subtype.ext h)) hgen
      cutoff_nonneg := fun i x => ((hcut i i.property).1 x).1
      cutoff_le_one := fun i x => ((hcut i i.property).1 x).2
      support_subset := fun i => eBall_eq_sample (hpos i) ▸ (hcut i i.property).2.2.2.1
      compact_support := fun i => (hcut i i.property).2.2.1
      core_measurable := fun _ => MeasurableSet.empty
      core_subset := fun _ => empty_subset _
      cutoff_eq_one := fun _ _ h => False.elim h
      cutoff_lipschitz := by
        intro i x y
        have hi : (K i : ℝ) * i.val.radius ≤ L := Finset.single_le_sum
          (fun j _ => mul_nonneg (K j).coe_nonneg (hpos j).le) (Finset.mem_univ i)
        have hi' : (K i : ℝ) ≤ L / i.val.radius := (le_div_iff₀ (hpos i)).mpr hi
        have h := (hK i).dist_le_mul x y
        rw [Real.dist_eq, dist_eq_norm] at h
        exact h.trans ((mul_le_mul_of_nonneg_left (norm_le_vecEuclideanNorm _) (K i).coe_nonneg).trans
          (mul_le_mul_of_nonneg_right hi' (vecEuclideanNorm_nonneg _)))
      cutoff_const := by
        intro i j hij
        obtain ⟨k, hk⟩ := (hcut i i.property).2.2.2.2.2 j j.property hij
        exact ⟨k, fun x hx => hk x ((eBall_eq_sample (hpos j)).symm ▸ hx)⟩ }
  rw [eq_radiusWeight A rfl rfl rfl]
  refine ⟨A.radiusWeight_continuous, fun x => ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (A.radius_pos i).le (A.weight_nonneg i x)
  calc
    A.radiusWeight x ≤ ∑ i : S, r * A.weight i x := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hR i i.property) (A.weight_nonneg i x)
    _ = r * ∑ i : S, A.weight i x := (Finset.mul_sum _ _ _).symm
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left
      (by linarith only [A.pi_add_sum_weight x, A.pi_nonneg x]) hr
    _ = r := mul_one _

end IsotropicDrift.Foundations.ConstitutiveCore
