/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gluing.RelativeZeroTrace
public import PDEFoundation.Sobolev.W1p.Algebra
public import PDEFoundation.Sobolev.H1.Basic
import PDEFoundation.Sobolev.W1p.Closure

/-!
# Gluing a finite partition with a common trace lift

The finite form of the gluing lemma applies to partitions by flat faces,
spherical walls and Lipschitz walls. The trace datum is a single Sobolev
lift of the interface values, with relative zero trace for each of the
piecewise discrepancies. The value and gradient on each open piece
agree pointwise with its given representatives.
-/

public section

open MeasureTheory Set Function Filter
open scoped ENNReal BigOperators Topology

namespace IsotropicDrift.Foundations.Gluing

open PDE

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

private theorem sum_apply_eq {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (V : ι → Set (Vec d)) (hd : Pairwise (Disjoint on V))
    (f : ι → Vec d → E) {j : ι} {x : Vec d} (hx : x ∈ V j) :
    (∑ i, (V i).indicator (f i) x) = f j x := by
  classical
  rw [Finset.sum_eq_single j, indicator_of_mem hx]
  · intro i _ hij
    exact indicator_of_notMem
      (fun hxi => Set.disjoint_left.mp (hd hij) hxi hx) _
  · simp

/-- Glue finitely many Sobolev pieces with a common trace lift on the target.
Points outside the open pieces take the lift's value and gradient. When
the omitted interface has volume zero this choice is immaterial a.e. -/
noncomputable def glue [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (hU : IsOpen U) (V : ι → Set (Vec d)) (hV : ∀ i, IsOpen (V i))
    (hsub : ∀ i, V i ⊆ U) (u : ∀ i, W1pFunction (V i) p) (lift : W1pFunction U p)
    (htrace : ∀ i, HasRelativeZeroTrace U (u i - lift.restrict (hV i) (hsub i))) :
    W1pFunction U p :=
  lift + ∑ i, extendByZero hU (hV i) (hsub i) _ (htrace i)

private theorem sum_toFun [Fact (1 ≤ p)] {ι : Type*}
    (s : Finset ι) (w : ι → W1pFunction U p) (x : Vec d) :
    (∑ i ∈ s, w i).toFun x = ∑ i ∈ s, (w i).toFun x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, W1pFunction.add_toFun, ih]

private theorem sum_grad [Fact (1 ≤ p)] {ι : Type*}
    (s : Finset ι) (w : ι → W1pFunction U p) (x : Vec d) :
    (∑ i ∈ s, w i).grad x = ∑ i ∈ s, (w i).grad x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, W1pFunction.add_grad, ih]

/-- The glued function and its weak gradient recover the input representatives
on each of the disjoint open pieces. -/
theorem glue_eqOn [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (hU : IsOpen U) (V : ι → Set (Vec d)) (hV : ∀ i, IsOpen (V i))
    (hsub : ∀ i, V i ⊆ U) (hd : Pairwise (Disjoint on V))
    (u : ∀ i, W1pFunction (V i) p) (lift : W1pFunction U p)
    (htrace : ∀ i, HasRelativeZeroTrace U (u i - lift.restrict (hV i) (hsub i)))
    (j : ι) :
    EqOn (glue hU V hV hsub u lift htrace).toFun (u j).toFun (V j) ∧
    EqOn (glue hU V hV hsub u lift htrace).grad (u j).grad (V j) := by
  constructor
  · intro x hx
    simp only [glue, W1pFunction.add_toFun, sum_toFun, extendByZero_toFun]
    rw [sum_apply_eq V hd _ hx]
    simp only [W1pFunction.sub_toFun, W1pFunction.restrict]
    ring
  · intro x hx
    simp only [glue, W1pFunction.add_grad, sum_grad, extendByZero_grad]
    rw [sum_apply_eq V hd _ hx]
    simp only [W1pFunction.sub_grad, W1pFunction.restrict]
    rw [add_comm (lift.grad x), sub_add_cancel]

/-- The H¹ form of finite gluing. The approximation condition is measured
in the W¹,² representative of each difference from the common trace lift. -/
theorem exists_h1_glued {ι : Type*} [Fintype ι]
    (hU : IsOpen U) (V : ι → Set (Vec d)) (hV : ∀ i, IsOpen (V i))
    (hsub : ∀ i, V i ⊆ U) (hd : Pairwise (Disjoint on V))
    (u : ∀ i, H1Function (V i)) (lift : H1Function U)
    (htrace : ∀ i, HasRelativeZeroTrace U
      ((u i).toW1pFunction - lift.toW1pFunction.restrict (hV i) (hsub i))) :
    ∃ w : H1Function U, ∀ i,
      EqOn w.toFun (u i).toFun (V i) ∧ EqOn w.grad (u i).grad (V i) := by
  let w := glue hU V hV hsub (fun i => (u i).toW1pFunction) lift.toW1pFunction htrace
  refine ⟨w.toH1Function, fun i => ?_⟩
  simpa only [w, W1pFunction.toH1Function_toFun, W1pFunction.toH1Function_grad,
    H1Function.toW1pFunction_toFun, H1Function.toW1pFunction_grad] using
    glue_eqOn hU V hV hsub hd (fun j => (u j).toW1pFunction) lift.toW1pFunction htrace i

private theorem memLp_sumIndicators {ι : Type*} [Fintype ι] (V : ι → Set (Vec d))
    (hm : ∀ i, MeasurableSet (V i)) (hs : ∀ i, V i ⊆ U)
    (f : ι → Vec d → ℝ) (hf : ∀ i, MemLpOn (V i) p (f i)) :
    MemLpOn U p (fun x => ∑ i, (V i).indicator (f i) x) := by
  refine memLp_finsetSum Finset.univ fun i _ => (memLp_indicator_iff_restrict (hm i)).2 ?_
  simpa only [volumeOn, Measure.restrict_restrict_of_subset (hs i)] using hf i

private theorem ae_eq_on_partition {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (V : ι → Set (Vec d)) (hU : MeasurableSet U) (hd : Pairwise (Disjoint on V))
    (hn : volume (U \ ⋃ i, V i) = 0) {f : Vec d → E} {g : ι → Vec d → E}
    (he : ∀ i, EqOn f (g i) (V i)) :
    f =ᵐ[volumeOn U] fun x => ∑ i, (V i).indicator (g i) x := by
  have hcover : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U → x ∈ ⋃ i, V i := by
    rw [ae_iff]
    convert hn using 2
    ext x
    exact not_imp
  rw [EventuallyEq, ae_restrict_iff' hU]
  filter_upwards [hcover] with x hx hxU
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hx hxU)
  rw [he i hxi, sum_apply_eq V hd _ hxi]

private theorem tendsto_eLpNorm_sumIndicators {ι : Type*} [Fintype ι] [Fact (1 ≤ p)]
    (V : ι → Set (Vec d)) (hm : ∀ i, MeasurableSet (V i)) (hs : ∀ i, V i ⊆ U)
    (f : ℕ → ι → Vec d → ℝ)
    (hf : ∀ i, Tendsto (fun n => eLpNorm (f n i) p (volumeOn (V i))) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ i, (V i).indicator (f n i) x) p (volumeOn U))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∑ i, eLpNorm (f n i) p (volumeOn (V i))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => hf i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun n => ?_)
  calc
    _ ≤ ∑ i, eLpNorm ((V i).indicator (f n i)) p (volumeOn U) := by
      have he : (fun x => ∑ i, (V i).indicator (f n i) x) = ∑ i, (V i).indicator (f n i) := by
        funext x
        rw [Finset.sum_apply]
      rw [he]
      exact eLpNorm_sum_le Fact.out
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (hm i), volumeOn,
        Measure.restrict_restrict_of_subset (hs i)]

/-- Gluing passes to piecewise strong Sobolev limits when the omitted
interface has zero volume. Each approximating family has a common trace lift;
the lifts themselves need no convergence. This is the limiting form used
in the scalar-wall extension argument. -/
theorem exists_w1p_glued_of_piecewise_approx [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (hU : IsOpen U) (V : ι → Set (Vec d)) (hV : ∀ i, IsOpen (V i))
    (hsub : ∀ i, V i ⊆ U) (hd : Pairwise (Disjoint on V))
    (hnull : volume (U \ ⋃ i, V i) = 0)
    (u : ∀ i, W1pFunction (V i) p) (w : ℕ → ∀ i, W1pFunction (V i) p)
    (lift : ℕ → W1pFunction U p)
    (htrace : ∀ n i, HasRelativeZeroTrace U (w n i - (lift n).restrict (hV i) (hsub i)))
    (hfv : ∀ i, Tendsto (fun n => eLpNorm (fun x => (w n i).toFun x - (u i).toFun x)
      p (volumeOn (V i))) atTop (𝓝 0))
    (hfg : ∀ i j, Tendsto (fun n => eLpNorm (fun x => (w n i).grad x j - (u i).grad x j)
      p (volumeOn (V i))) atTop (𝓝 0)) :
    ∃ z : W1pFunction U p, ∀ i,
      EqOn z.toFun (u i).toFun (V i) ∧ EqOn z.grad (u i).grad (V i) := by
  let f (x : Vec d) : ℝ := ∑ i, (V i).indicator (u i).toFun x
  let g (x : Vec d) : Vec d := ∑ i, (V i).indicator (u i).grad x
  let z (n : ℕ) := glue hU V hV hsub (w n) (lift n) (htrace n)
  have hmeas i := (hV i).measurableSet
  have hf : MemLpOn U p f := memLp_sumIndicators V hmeas hsub _ fun i => (u i).memLp
  have hi (i : ι) (D : Vec d → Vec d) (x : Vec d) (j : Fin d) :
      (V i).indicator D x j = (V i).indicator (fun y => D y j) x := by
    by_cases hx : x ∈ V i <;> simp [hx]
  have hg (j : Fin d) : MemLpOn U p (fun x => g x j) := by
    simpa only [g, Finset.sum_apply, hi] using
      memLp_sumIndicators V hmeas hsub (fun i x => (u i).grad x j)
        (fun i => (u i).gradMemLp j)
  have he (n i) := glue_eqOn hU V hV hsub hd (w n) (lift n) (htrace n) i
  have hfv' (n : ℕ) : (fun x => (z n).toFun x - f x) =ᵐ[volumeOn U]
      fun x => ∑ i, (V i).indicator (fun y => (w n i).toFun y - (u i).toFun y) x :=
    ae_eq_on_partition V hU.measurableSet hd hnull fun i x hx =>
      congrArg₂ (· - ·) ((he n i).1 hx) (sum_apply_eq V hd _ hx)
  have hfg' (n : ℕ) (j : Fin d) : (fun x => (z n).grad x j - g x j) =ᵐ[volumeOn U]
      fun x => ∑ i, (V i).indicator (fun y => (w n i).grad y j - (u i).grad y j) x :=
    ae_eq_on_partition V hU.measurableSet hd hnull fun i x hx =>
      congrArg (fun a : Vec d => a j)
        (congrArg₂ (· - ·) ((he n i).2 hx) (sum_apply_eq V hd _ hx))
  have hweak : HasWeakGradientOn U f g := by
    apply HasWeakGradientOn.of_tendsto_eLpNorm hf hg
      (fun n => (z n).memLp) (fun n => (z n).gradMemLp) (fun n => (z n).hasWeakGradient)
    · simp only [Pi.sub_def, eLpNorm_congr_ae (hfv' _)]
      exact tendsto_eLpNorm_sumIndicators V hmeas hsub _ hfv
    · intro j
      simp only [eLpNorm_congr_ae (hfg' _ j)]
      exact tendsto_eLpNorm_sumIndicators V hmeas hsub _ fun i => hfg i j
  exact ⟨⟨f, g, hf, hg, hweak⟩, fun i =>
    ⟨fun x hx => sum_apply_eq V hd _ hx, fun x hx => sum_apply_eq V hd _ hx⟩⟩

end IsotropicDrift.Foundations.Gluing
