/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateGauge.Calculus
import IsotropicDrift.Foundations.SobolevAdapt.LocalProduct

/-!
# Locally bounded `W^{1,2d}_loc` calculus on `ℝ^d`

`NlW1 u Du`: `u` is locally bounded with a weak gradient in `L^{2d}_loc` (`UpdResBdd` with the
exponent `2d` on the gradient). `l.patch` needs `ρ_g, h_g ∈ W^{1,2d}(B_{1.8})`, which is what the
product rule along the generations preserves (Section 11).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- `u` is locally bounded with a weak gradient with components in `L^{2d}_loc`. -/
@[expose] def NlW1 (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  UpdResBdd u Du ∧ ∀ i, MemLpLocOn univ (2 * d : ℕ) (fun x => Du x i)

namespace NlW1

variable {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d}

theorem bdd (h : NlW1 u Du) : UpdResBdd u Du := h.1

theorem const (c : ℝ) : NlW1 (fun _ : Vec d => c) (fun _ => 0) :=
  ⟨UpdResBdd.const c, fun _ _ _ _ => MemLp.zero⟩

theorem congr_ae (hu : NlW1 u Du) (h : u =ᵐ[volume] v) : NlW1 v Du :=
  ⟨hu.1.congr_ae h, hu.2⟩

theorem add (hu : NlW1 u Du) (hv : NlW1 v Dv) :
    NlW1 (fun x => u x + v x) (fun x => Du x + Dv x) :=
  ⟨hu.1.add hv.1, fun i K hK hKU => (hu.2 i K hK hKU).add (hv.2 i K hK hKU)⟩

theorem mul (hu : NlW1 u Du) (hv : NlW1 v Dv) :
    NlW1 (fun x => u x * v x) (fun x => u x • Dv x + v x • Du x) := by
  refine ⟨hu.1.mul hv.1, fun i => ?_⟩
  have e : (fun x => (u x • Dv x + v x • Du x) i) =
      fun x => u x * Dv x i + v x * Du x i := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  have hmul {f g : Vec d → ℝ} (hf : MemLpLocOn univ ∞ f) (hg : MemLpLocOn univ (2 * d : ℕ) g) :
      MemLpLocOn univ (2 * d : ℕ) (fun x => f x * g x) :=
    fun K hK hKU => (hf K hK hKU).fun_mul (hg K hK hKU)
  exact fun K hK hKU => ((hmul hu.1.2 (hv.2 i)) K hK hKU).add ((hmul hv.1.2 (hu.2 i)) K hK hKU)

/-- A sum which is locally finite up to null sets. -/
theorem finsum_mem {ι : Type*} {I : Set ι} {f : ι → Vec d → ℝ}
    {Df : ι → Vec d → Vec d} (h : ∀ i ∈ I, NlW1 (f i) (Df i))
    (hfin : ∀ K : Set (Vec d), IsCompact K → ∃ s : Finset ι, ↑s ⊆ I ∧
      ∀ᵐ x ∂volume, x ∈ K → ∀ i ∈ I, i ∉ s → f i x = 0 ∧ Df i x = 0) :
    NlW1 (fun x => ∑ᶠ i ∈ I, f i x) (fun x => ∑ᶠ i ∈ I, Df i x) := by
  refine ⟨UpdResBdd.finsum_mem (fun i hi => (h i hi).1) hfin, fun k K hK hKU => ?_⟩
  obtain ⟨s, hs, h0⟩ := hfin K hK
  have hsum : MemLp (fun x => ∑ i ∈ s, Df i x k) (2 * d : ℕ) (volumeOn K) :=
    memLp_finsetSum s fun i hi => (h i (hs hi)).2 k K hK hKU
  refine hsum.ae_eq ?_
  refine (ae_restrict_iff' hK.measurableSet).mpr (h0.mono fun x hx hxK => ?_)
  have e2 : ∑ᶠ i ∈ I, Df i x = ∑ i ∈ s, Df i x := by
    refine finsum_mem_eq_sum_of_subset (fun i => Df i x) ?_ hs
    rintro i ⟨hi, hne⟩
    by_contra hn
    exact hne (hx hxK i hi hn).2
  have : (∑ᶠ i ∈ I, Df i x) k = ∑ i ∈ s, Df i x k := by
    rw [e2, Finset.sum_apply]
  exact this.symm

/-- `W^{1,2d}(ℝ^d)` functions (Morrey, `d ≥ 3`). -/
theorem of_w1p (hd : 3 ≤ d) {w : Vec d → ℝ} {Dw : Vec d → Vec d}
    (hw : MemLp w (2 * d : ℕ) volume) (hDw : VecMemLp (2 * d : ℕ) univ Dw)
    (hweak : HasWeakGradientOn univ w Dw) : NlW1 w Dw := by
  refine ⟨updResBdd_of_w1p hd hw hDw hweak, fun i K hK _ => ?_⟩
  have h := hDw i
  rw [Measure.restrict_univ] at h
  exact h.mono_measure Measure.restrict_le_self

end NlW1

end IsotropicDrift.Construction

end
