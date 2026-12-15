/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.SobolevAdapt.LocalProduct

/-!
# Locally bounded `H¹_loc` calculus on `ℝ^d`

The class `UpdResBdd u Du` (`u` locally bounded, `Du` a weak gradient with locally
square-integrable components) is the part of `W^{1,2d}_loc` that the iteration of the
nonlinear step of `d.update` (Section 11) uses: it is closed under products with the product
rule gradient, and `W^{1,2d}(ℝ^d)` functions belong to it (Morrey; `d ≥ 3`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- `u` is locally bounded and has a weak gradient `Du` with locally square-integrable
components. -/
@[expose] def UpdResBdd (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  UpdResH1 u Du ∧ MemLpLocOn univ ∞ u

namespace UpdResBdd

variable {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d}

theorem h1 (h : UpdResBdd u Du) : UpdResH1 u Du := h.1

theorem const (c : ℝ) : UpdResBdd (fun _ : Vec d => c) (fun _ => 0) := by
  refine ⟨?_, fun K hK _ => ?_⟩
  · refine ⟨fun K hK _ => ?_, fun _ _ _ _ => MemLp.zero, ?_⟩
    · have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
      exact memLp_const _
    · have h := HasWeakGradientOn.of_contDiff (U := (univ : Set (Vec d)))
        (f := fun _ : Vec d => c) contDiff_const
      refine SobolevAdapt.hasWeakGradientOn_congr_ae h EventuallyEq.rfl
        (Eventually.of_forall fun x => ?_)
      funext j
      simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]
  · have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact memLp_const _

theorem congr_ae (hu : UpdResBdd u Du) (h : u =ᵐ[volume] v) : UpdResBdd v Du := by
  refine ⟨⟨fun K hK hKU => (hu.1.1 K hK hKU).ae_eq (ae_restrict_of_ae h), hu.1.2.1, ?_⟩,
    fun K hK hKU => (hu.2 K hK hKU).ae_eq (ae_restrict_of_ae h)⟩
  refine SobolevAdapt.hasWeakGradientOn_congr_ae hu.1.weak ?_ EventuallyEq.rfl
  rw [volumeOn, Measure.restrict_univ]
  exact h

theorem add (hu : UpdResBdd u Du) (hv : UpdResBdd v Dv) :
    UpdResBdd (fun x => u x + v x) (fun x => Du x + Dv x) :=
  ⟨hu.1.add hv.1, fun K hK hKU => (hu.2 K hK hKU).add (hv.2 K hK hKU)⟩

theorem mul (hu : UpdResBdd u Du) (hv : UpdResBdd v Dv) :
    UpdResBdd (fun x => u x * v x) (fun x => u x • Dv x + v x • Du x) := by
  have hb {f g : Vec d → ℝ} (hf : MemLpLocOn univ ∞ f) (hg : MemLpLocOn univ ∞ g) :
      MemLpLocOn univ ∞ (fun x => f x * g x) :=
    fun K hK hKU => (hf K hK hKU).fun_mul (hg K hK hKU)
  have h2 {f : Vec d → ℝ} (hf : MemLpLocOn univ ∞ f) : MemLpLocOn univ 2 f := by
    intro K hK hKU
    have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (hf K hK hKU).mono_exponent le_top
  have hmul2 {f g : Vec d → ℝ} (hf : MemLpLocOn univ ∞ f) (hg : MemLpLocOn univ 2 g) :
      MemLpLocOn univ 2 (fun x => f x * g x) :=
    fun K hK hKU => (hf K hK hKU).fun_mul (hg K hK hKU)
  refine ⟨⟨(h2 (hb hu.2 hv.2)), fun i => ?_, (hu.1.mul hv.1).1⟩, hb hu.2 hv.2⟩
  have e : (fun x => (u x • Dv x + v x • Du x) i) =
      fun x => u x * Dv x i + v x * Du x i := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  exact fun K hK hKU => ((hmul2 hu.2 (hv.1.2.1 i)) K hK hKU).add
    ((hmul2 hv.2 (hu.1.2.1 i)) K hK hKU)

/-- A sum which is locally finite up to null sets. -/
theorem finsum_mem {ι : Type*} {I : Set ι} {f : ι → Vec d → ℝ}
    {Df : ι → Vec d → Vec d} (h : ∀ i ∈ I, UpdResBdd (f i) (Df i))
    (hfin : ∀ K : Set (Vec d), IsCompact K → ∃ s : Finset ι, ↑s ⊆ I ∧
      ∀ᵐ x ∂volume, x ∈ K → ∀ i ∈ I, i ∉ s → f i x = 0 ∧ Df i x = 0) :
    UpdResBdd (fun x => ∑ᶠ i ∈ I, f i x) (fun x => ∑ᶠ i ∈ I, Df i x) := by
  refine ⟨UpdResH1.finsum_mem (fun i hi => (h i hi).1) hfin, fun K hK hKU => ?_⟩
  obtain ⟨s, hs, h0⟩ := hfin K hK
  have hsum : MemLp (fun x => ∑ i ∈ s, f i x) ∞ (volumeOn K) :=
    memLp_finsetSum s fun i hi => (h i (hs hi)).2 K hK hKU
  refine hsum.ae_eq ?_
  refine (ae_restrict_iff' hK.measurableSet).mpr (h0.mono fun x hx hxK => ?_)
  refine (finsum_mem_eq_sum_of_subset (fun i => f i x) ?_ hs).symm
  rintro i ⟨hi, hne⟩
  by_contra hn
  exact hne (hx hxK i hi hn).1

end UpdResBdd

/-- **Morrey** (`d ≥ 3`): a function of `W^{1,2d}(ℝ^d)` is locally bounded. -/
theorem updResBdd_of_w1p (hd : 3 ≤ d) {w : Vec d → ℝ} {Dw : Vec d → Vec d}
    (hw : MemLp w (2 * d : ℕ) volume) (hDw : VecMemLp (2 * d : ℕ) univ Dw)
    (hweak : HasWeakGradientOn univ w Dw) : UpdResBdd w Dw := by
  have h2 : (2 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hloc {f : Vec d → ℝ} (hf : MemLp f (2 * d : ℕ) (volume.restrict univ)) :
      MemLpLocOn univ 2 f := by
    rw [Measure.restrict_univ] at hf
    exact updRes_memLpLocOn_of_memLp h2 hf
  refine ⟨⟨updRes_memLpLocOn_of_memLp h2 hw, fun i => hloc (hDw i), hweak⟩, ?_⟩
  have hp : (2 * d : ℕ) = ENNReal.ofReal (2 * d) := by
    have : (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) := by push_cast; ring
    rw [this, ENNReal.ofReal_natCast]
  have hmem : MemW1p univ (ENNReal.ofReal (2 * d)) w := by
    rw [← hp]
    exact ⟨⟨w, Dw, by simpa [MemLpOn, volumeOn] using hw,
      fun i => by simpa [MemLpOn, volumeOn] using hDw i, hweak⟩, rfl⟩
  intro K hK _
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Vec d)
  have hB := SobolevAdapt.memLp_top_of_w1pLoc (by omega : 0 < d) (U := univ) (V := Metric.ball (0 : Vec d) R)
    isOpen_univ Metric.isOpen_ball (Metric.isBounded_ball.isCompact_closure) (subset_univ _)
    (hmem.w1pLoc)
  exact hB.mono_measure (Measure.restrict_mono_set _ hR)

end IsotropicDrift.Construction

end
