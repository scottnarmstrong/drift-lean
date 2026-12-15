/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.Weights
public import PDEFoundation.Sobolev.Ch4.LipschitzH1
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Derivatives of the flattening weights

The higher-generation factors are locally constant on a lower-generation
ball. Consequently, at a point at most one weight gradient is nonzero.
-/

public section

open Filter Function MeasureTheory Set PDE PDE.Ch4Infra
open scoped BigOperators Topology

namespace IsotropicDrift.Foundations.Flattening.SamplingFamily

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ}
variable (A : SamplingFamily d ι Ω C₁)

theorem ball_subset (i : ι) : A.ball i ⊆ Ω :=
  subset_closure.trans (A.closure_subset i)

theorem cutoff_eucLip (i : ι) : EucLip (C₁ / A.radius i) (A.cutoff i) :=
  A.cutoff_lipschitz i

private theorem cutoff_eucLip_nonneg (i : ι) :
    EucLip (max 0 (C₁ / A.radius i)) (A.cutoff i) :=
  (A.cutoff_eucLip i).mono (le_max_right _ _)

/-- The Lipschitz bound implies the manuscript's a.e. Euclidean gradient bound. -/
theorem ae_cutoff_gradient_le (hd : 0 < d) (i : ι) :
    ∀ᵐ x ∂volume, vecEuclideanNorm (classicalGradient (A.cutoff i) x) ≤ C₁ / A.radius i := by
  have hL := (A.cutoff_eucLip i).nonneg hd
  filter_upwards [(A.cutoff_eucLip i).ae_differentiableAt hL] with x hx
  exact (A.cutoff_eucLip i).vecEuclideanNorm_classicalGradient_le hL hx

private theorem cutoff_fderiv_eq_zero_of_eq_zero {i : ι} {x : Vec d}
    (hx : A.cutoff i x = 0) : fderiv ℝ (A.cutoff i) x = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  exact Filter.Eventually.of_forall fun y => hx ▸ A.cutoff_nonneg i y

private theorem cutoff_fderiv_eq_zero_of_eq_one {i : ι} {x : Vec d}
    (hx : A.cutoff i x = 1) : fderiv ℝ (A.cutoff i) x = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  exact Filter.Eventually.of_forall fun y => hx ▸ A.cutoff_le_one i y

private theorem cutoff_fderiv_eq_zero_on_lower_ball {i j : ι} {x : Vec d}
    (hij : A.generation j < A.generation i) (hx : x ∈ A.ball j) :
    fderiv ℝ (A.cutoff i) x = 0 := by
  obtain ⟨c, hc⟩ := A.cutoff_const hij
  have hball : ∀ᶠ y in 𝓝 x, y ∈ A.ball j :=
    (isOpen_euclideanBall (A.center j) (A.radius j)).mem_nhds hx
  have hl : A.cutoff i =ᶠ[𝓝 x] Function.const (Vec d) c := hball.mono hc
  exact hl.fderiv_eq.trans (fderiv_const_apply c)

variable [Fintype ι]

/-- Each average weight is supported inside its corresponding sampling ball. -/
theorem weight_tsupport_subset (i : ι) : tsupport (A.weight i) ⊆ tsupport (A.cutoff i) :=
  closure_mono fun _ hx => fun hz => hx (A.weight_eq_zero_of_cutoff_eq_zero hz)

theorem weight_hasCompactSupport (i : ι) : HasCompactSupport (A.weight i) :=
  (A.compact_support i).of_isClosed_subset isClosed_closure (A.weight_tsupport_subset i)

omit [Fintype ι] in
private theorem prod_cutoff_bounds (S : Finset ι) (x : Vec d) :
    (0 : ℝ) ≤ (∏ i ∈ S, (1 - A.cutoff i x)) ∧ (∏ i ∈ S, (1 - A.cutoff i x)) ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => sub_nonneg.mpr (A.cutoff_le_one i x),
    Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (A.cutoff_le_one i x))
      (fun i _ => sub_le_self _ (A.cutoff_nonneg i x))⟩

/-- Each average weight has magnitude at most one. -/
theorem weight_abs_le_one (i : ι) (x : Vec d) : |A.weight i x| ≤ 1 := by
  rw [abs_of_nonneg (A.weight_nonneg i x), weight]
  exact (mul_le_mul_of_nonneg_right (A.cutoff_le_one i x) (A.prod_cutoff_bounds _ x).1).trans
    (by rw [one_mul]; exact (A.prod_cutoff_bounds _ x).2)

theorem pi_le_one (x : Vec d) : A.pi x ≤ 1 := (A.prod_cutoff_bounds _ x).2

omit [Fintype ι] in
private theorem prod_cutoff_eucLip (S : Finset ι) :
    ∃ L : ℝ, 0 ≤ L ∧ EucLip L (fun x => ∏ i ∈ S, (1 - A.cutoff i x)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simpa only [Finset.prod_empty] using EucLip.const 1⟩
  | insert i S hi ih =>
    obtain ⟨L, hL, h⟩ := ih
    have hfactor := (EucLip.const (1 : ℝ)).sub (A.cutoff_eucLip_nonneg i)
    have hb₁ (x : Vec d) : |1 - A.cutoff i x| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (A.cutoff_le_one i x))]
      exact sub_le_self _ (A.cutoff_nonneg i x)
    have hb₂ (x : Vec d) : |∏ j ∈ S, (1 - A.cutoff j x)| ≤ 1 := by
      rw [abs_of_nonneg (A.prod_cutoff_bounds S x).1]
      exact (A.prod_cutoff_bounds S x).2
    have hm := hfactor.mul h hb₁ hb₂
    exact ⟨1 * L + 1 * (0 + max 0 (C₁ / A.radius i)), by positivity,
      by simpa only [Finset.prod_insert hi] using hm⟩

/-- Each cutoff weight is globally Euclidean Lipschitz. -/
theorem weight_eucLip (i : ι) : ∃ L : ℝ, 0 ≤ L ∧ EucLip L (A.weight i) := by
  obtain ⟨L, hL, h⟩ := A.prod_cutoff_eucLip
    (Finset.univ.filter fun j => A.generation i < A.generation j)
  have hb (x : Vec d) : |∏ j with A.generation i < A.generation j, (1 - A.cutoff j x)| ≤ 1 := by
    rw [abs_of_nonneg (A.prod_cutoff_bounds _ x).1]
    exact (A.prod_cutoff_bounds _ x).2
  exact ⟨_, by positivity, (A.cutoff_eucLip_nonneg i).mul h
    (fun x => (abs_of_nonneg (A.cutoff_nonneg i x)).trans_le (A.cutoff_le_one i x)) hb⟩

/-- On its sampling ball the derivative acts only on the cutoff factor. -/
theorem weight_fderiv (i : ι) (x : Vec d) (hx : DifferentiableAt ℝ (A.cutoff i) x) :
    fderiv ℝ (A.weight i) x =
      (∏ j with A.generation i < A.generation j, (1 - A.cutoff j x)) •
        fderiv ℝ (A.cutoff i) x := by
  by_cases hball : x ∈ A.ball i
  · let S := Finset.univ.filter fun j => A.generation i < A.generation j
    let c := ∏ j ∈ S, (1 - A.cutoff j x)
    have hloc : A.weight i =ᶠ[𝓝 x] fun y => c * A.cutoff i y := by
      filter_upwards [(isOpen_euclideanBall (A.center i) (A.radius i)).mem_nhds hball] with y hy
      rw [weight, mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      obtain ⟨b, hb⟩ := A.cutoff_const (Finset.mem_filter.mp hj).2
      rw [hb x hball, hb y hy]
    rw [hloc.fderiv_eq]
    exact (hx.hasFDerivAt.const_mul c).fderiv
  · rw [fderiv_of_notMem_tsupport ℝ (fun h => hball (A.support_subset i (A.weight_tsupport_subset i h))),
      A.cutoff_fderiv_eq_zero_of_eq_zero (A.cutoff_eq_zero_of_not_mem_ball hball), smul_zero]

omit [Fintype ι] in
private theorem cutoff_fderiv_nonzero_mem_ball {i : ι} {x : Vec d}
    (h : fderiv ℝ (A.cutoff i) x ≠ 0) : x ∈ A.ball i := by
  by_contra hx
  exact h (A.cutoff_fderiv_eq_zero_of_eq_zero (A.cutoff_eq_zero_of_not_mem_ball hx))

omit [Fintype ι] in
/-- At each point only one cutoff can have a nonzero derivative. -/
theorem eq_of_cutoff_fderiv_ne_zero {i j : ι} {x : Vec d}
    (hi : fderiv ℝ (A.cutoff i) x ≠ 0) (hj : fderiv ℝ (A.cutoff j) x ≠ 0) : i = j := by
  have hxi := A.cutoff_fderiv_nonzero_mem_ball hi
  have hxj := A.cutoff_fderiv_nonzero_mem_ball hj
  rcases lt_trichotomy (A.generation i) (A.generation j) with h | h | h
  · exact (hj (A.cutoff_fderiv_eq_zero_on_lower_ball h hxi)).elim
  · by_contra hij
    exact Set.disjoint_left.mp (A.disjoint_same hij h) hxi hxj
  · exact (hi (A.cutoff_fderiv_eq_zero_on_lower_ball h hxj)).elim

/-- All average weight derivatives vanish on the prescribed cores. -/
theorem weight_fderiv_eq_zero_on_core {i j : ι} {x : Vec d} (hx : x ∈ A.core i)
    (hdiff : DifferentiableAt ℝ (A.cutoff j) x) :
    fderiv ℝ (A.weight j) x = 0 := by
  rw [A.weight_fderiv j x hdiff]
  rcases lt_trichotomy (A.generation j) (A.generation i) with h | h | h
  · have hm : i ∈ Finset.univ.filter (fun l => A.generation j < A.generation l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    have hz : 1 - A.cutoff i x = 0 := by rw [A.cutoff_eq_one i x hx, sub_self]
    rw [Finset.prod_eq_zero hm hz, zero_smul]
  · by_cases hij : j = i
    · subst j
      rw [A.cutoff_fderiv_eq_zero_of_eq_one (A.cutoff_eq_one i x hx), smul_zero]
    · have hxb : x ∉ A.ball j := fun hm =>
        Set.disjoint_left.mp (A.disjoint_same hij h) hm (A.core_subset i hx)
      rw [A.cutoff_fderiv_eq_zero_of_eq_zero (A.cutoff_eq_zero_of_not_mem_ball hxb), smul_zero]
  · rw [A.cutoff_fderiv_eq_zero_on_lower_ball h (A.core_subset i hx), smul_zero]

end IsotropicDrift.Foundations.Flattening.SamplingFamily
