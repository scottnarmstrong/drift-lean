/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
import IsotropicDrift.Foundations.Gauge.Representative
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import PDEFoundation.Sobolev.W1p.Local

/-!
# `W^{1,2d}_loc(ℝ^d)` calculus for the regularity of the linear pair

`LinW2d u Du`: `u` and the components of its weak gradient `Du` are in `L^{2d}_loc` (and the
weak gradient identity holds). Sums, products with continuous `LinW2d` functions, and the
continuous representative (`W^{1,2d}_loc ⊂ C` since `2d > d`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- `u ∈ W^{1,2d}_loc(ℝ^d)` with weak gradient `Du`, at the level of functions. -/
def LinW2d (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  UpdResH1 u Du ∧ MemLpLocOn univ (2 * d : ℕ) u ∧
    ∀ k, MemLpLocOn univ (2 * d : ℕ) (fun x => Du x k)

variable {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d}

theorem linb_memLpLocOn_two_of {q : ℝ≥0∞} (hq : 2 ≤ q) {f : Vec d → ℝ}
    (hf : MemLpLocOn univ q f) : MemLpLocOn univ 2 f := by
  intro K hK h
  have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact (hf K hK h).mono_exponent hq

theorem linb_memLpLocOn_mul_cont {q : ℝ≥0∞} {a g : Vec d → ℝ} (ha : Continuous a)
    (hg : MemLpLocOn univ q g) : MemLpLocOn univ q (fun x => a x * g x) := by
  intro K hK h
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  refine (hg K hK h).of_le_mul (c := C) (ha.aestronglyMeasurable.mono_measure
    (Measure.restrict_le_self)|>.mul (hg K hK h).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun x hx => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

theorem linb_memLpLocOn_of_cont {q : ℝ≥0∞} {a : Vec d → ℝ} (ha : Continuous a) :
    MemLpLocOn univ q a := by
  intro K hK _
  have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  exact MemLp.of_bound (ha.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
    ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall hC))

namespace LinW2d

theorem add (hu : LinW2d u Du) (hv : LinW2d v Dv) :
    LinW2d (fun x => u x + v x) (fun x => Du x + Dv x) :=
  ⟨hu.1.add hv.1, fun K hK h => (hu.2.1 K hK h).add (hv.2.1 K hK h),
    fun k K hK h => (hu.2.2 k K hK h).add (hv.2.2 k K hK h)⟩

theorem zero : LinW2d (fun _ : Vec d => (0 : ℝ)) (fun _ => 0) :=
  ⟨UpdResH1.zero, fun _ _ _ => MemLp.zero, fun _ _ _ _ => MemLp.zero⟩

theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ} {Df : ι → Vec d → Vec d}
    (h : ∀ i ∈ s, LinW2d (f i) (Df i)) :
    LinW2d (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, Df i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem one : LinW2d (fun _ : Vec d => (1 : ℝ)) (fun _ => 0) := by
  refine ⟨?_, linb_memLpLocOn_of_cont continuous_const, fun _ _ _ _ => MemLp.zero⟩
  refine ⟨fun K hK _ => ?_, fun _ _ _ _ => MemLp.zero, ?_⟩
  · have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact memLp_const _
  · have h := HasWeakGradientOn.of_contDiff (U := (univ : Set (Vec d)))
      (f := fun _ : Vec d => (1 : ℝ)) contDiff_const
    refine SobolevAdapt.hasWeakGradientOn_congr_ae h EventuallyEq.rfl
      (Eventually.of_forall fun x => ?_)
    funext j
    simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]

/-- A function equal a.e. to a `LinW2d` function is `LinW2d` with the same gradient. -/
theorem congr (hu : LinW2d u Du) (h : u =ᵐ[volume] v) : LinW2d v Du := by
  refine ⟨⟨fun K hK hh => (hu.1.1 K hK hh).ae_eq (ae_restrict_of_ae h),
    hu.1.2.1, SobolevAdapt.hasWeakGradientOn_congr_ae hu.1.2.2 ?_ EventuallyEq.rfl⟩,
    fun K hK hh => (hu.2.1 K hK hh).ae_eq (ae_restrict_of_ae h), hu.2.2⟩
  rw [volumeOn, Measure.restrict_univ]
  exact h

end LinW2d

theorem linb_w1pLoc_of_locLp {q : ℝ≥0∞} {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : MemLpLocOn univ q f) (hD : ∀ k, MemLpLocOn univ q (fun x => Df x k))
    (hw : HasWeakGradientOn univ f Df) : W1pLoc univ q f := by
  intro U hU hUc _
  refine ⟨⟨f, Df, ?_, fun k => ?_, hw.restrict hU (subset_univ _)⟩, Filter.EventuallyEq.rfl⟩
  · exact (hf (closure U) hUc (subset_univ _)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  · exact (hD k (closure U) hUc (subset_univ _)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)

namespace LinW2d

/-- **Morrey**: a `W^{1,2d}_loc(ℝ^d)` function has a continuous representative (`2d > d`). -/
theorem exists_continuous (hd : 3 ≤ d) (hu : LinW2d u Du) :
    ∃ ũ : Vec d → ℝ, Continuous ũ ∧ ũ =ᵐ[volume] u ∧ LinW2d ũ Du := by
  have hexp : ENNReal.ofReal ((2 * d : ℕ) : ℝ) = ((2 * d : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
  have hW : W1pLoc univ (ENNReal.ofReal ((2 * d : ℕ) : ℝ)) u := by
    rw [hexp]
    exact linb_w1pLoc_of_locLp hu.2.1 hu.2.2 hu.1.2.2
  obtain ⟨ũ, hae, hc⟩ := exists_continuousOn_of_w1pLoc (by omega) isOpen_univ
    (p := ((2 * d : ℕ) : ℝ)) (by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      push_cast
      linarith only [this]) hW
  have hae' : ũ =ᵐ[volume] u := by simpa [volumeOn] using hae
  exact ⟨ũ, continuousOn_univ.mp hc, hae', hu.congr hae'.symm⟩

/-- The product of two continuous `W^{1,2d}_loc` functions. -/
theorem mul (hd : 0 < d) {a : Vec d → ℝ} {Da : Vec d → Vec d} (ha : LinW2d a Da)
    (hu : LinW2d u Du) (hac : Continuous a) (huc : Continuous u) :
    LinW2d (fun x => a x * u x) (fun x => a x • Du x + u x • Da x) := by
  have h2 : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hval := linb_memLpLocOn_mul_cont hac hu.2.1
  have hgrad (k : Fin d) : MemLpLocOn univ (2 * d : ℕ) (fun x => (a x • Du x + u x • Da x) k) :=
    fun K hK h => (linb_memLpLocOn_mul_cont hac (hu.2.2 k) K hK h).add
      (linb_memLpLocOn_mul_cont huc (ha.2.2 k) K hK h)
  exact ⟨⟨linb_memLpLocOn_two_of h2 hval, fun k => linb_memLpLocOn_two_of h2 (hgrad k),
    (UpdResH1.mul ha.1 hu.1).1⟩, hval, hgrad⟩

end LinW2d

end IsotropicDrift.Construction

end
