/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayDerivativeSplit
public import PDEFoundation.Sobolev.Trace.Density.Glue

/-!
# Cutoffs for a ball attachment

On a prescribed compact subset of the union, the cutoff and its
complement live in the two patches. Its derivative lives in their
overlap. These support regions are chosen before the current is given.
-/

public section

open Set Filter
open scoped Topology

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Split a compact subset of two open sets by a smooth cutoff with
gradient supported in the overlap on that compact set. -/
theorem exists_attachment_cutoff {d : ℕ} {K A B : Set (Vec d)} (hK : IsCompact K)
    (hA : IsOpen A) (hB : IsOpen B) (hKU : K ⊆ A ∪ B) :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      K ∩ tsupport χ ⊆ A ∧
      K ∩ tsupport (fun x => 1 - χ x) ⊆ B ∧
      K ∩ tsupport (fderiv ℝ χ) ⊆ A ∩ B := by
  have hS : IsCompact (K ∩ Bᶜ) := hK.inter_right hB.isClosed_compl
  have hSA : K ∩ Bᶜ ⊆ A := fun _ h => (hKU h.1).resolve_right h.2
  obtain ⟨χ, hχ, hχc, hχA, hχone⟩ := TraceLane.exists_cutoff_near_compact hS hA hSA
  have hleft : K ∩ tsupport (fun x => 1 - χ x) ⊆ B := by
    rintro x ⟨hxK, hxc⟩
    by_contra hxB
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      ((hχone x ⟨hxK, hxB⟩).mono fun _ h => by simp only [h, sub_self, Pi.zero_apply])) hxc
  have hgrad : tsupport (fderiv ℝ χ) ⊆ tsupport (fun x => 1 - χ x) := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra h
    apply hx
    have he : χ =ᶠ[𝓝 x] (fun _ => 1) :=
      (notMem_tsupport_iff_eventuallyEq.mp h).mono fun y hy => by
        change 1 - χ y = 0 at hy
        linarith
    rw [he.fderiv_eq]
    exact (hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := (1 : ℝ))).fderiv
  exact ⟨χ, hχ, hχc, inter_subset_right.trans hχA, hleft, fun x hx =>
    ⟨hχA (tsupport_fderiv_subset ℝ hx.2), hleft ⟨hx.1, hgrad hx.2⟩⟩⟩

/-- A sum is supported in the union of two closed support bounds. -/
theorem tsupport_add_subset_closed {E F : Type*} [TopologicalSpace E] [AddGroup F]
    {f g : E → F} {K L : Set E} (hK : IsClosed K) (hL : IsClosed L)
    (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ L) :
    tsupport (fun x => f x + g x) ⊆ K ∪ L := by
  apply closure_minimal _ (hK.union hL)
  intro x hx
  by_contra h
  apply hx
  have hfx := image_eq_zero_of_notMem_tsupport (f := f) (fun hx => h (Or.inl (hf hx)))
  have hgx := image_eq_zero_of_notMem_tsupport (f := g) (fun hx => h (Or.inr (hg hx)))
  change f x + g x = 0
  rw [hfx, hgx, add_zero]

end IsotropicDrift.Foundations.DeRham
