/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.ScalarStep
public import IsotropicDrift.Proofs.Fill.Generation
public import IsotropicDrift.Construction.KitNotation
import PDEFoundation.Sobolev.Ch4.Compact
import PDEFoundation.Sobolev.H1.Algebra

/-!
# Sobolev regularity of the composed scalar fill

Generation updates are represented by a finite sum of Sobolev
corrections. The finished scalar fill has a zero-trace difference
from its input whenever the cutoff supports are compact in the domain.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)}

/-- Scalar fill through the first `j` generations, with the replacement
values supplied by annular averaging or by the cut rule. -/
@[expose] noncomputable def fillScalarThrough (I : Finset (Label d))
    (ξ : Label d → Vec d → ℝ) (mean : Label d → (Vec d → ℝ) → ℝ)
    (j : ℕ) (w : Vec d → ℝ) : Vec d → ℝ :=
  fillThrough I (fun β z => fillScalarStep (ξ β) (mean β z) z) j w

private theorem exists_sum_h1 {ι : Type*} (I : Finset ι) (f : ι → Vec d → ℝ)
    (hf : ∀ i ∈ I, ∃ u : H1Function U, u.toFun = f i) :
    ∃ u : H1Function U, u.toFun = fun x => ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    funext x
    rw [Finset.sum_empty]
    rfl
  | insert i I hi ih =>
    obtain ⟨u, hu⟩ := hf i (Finset.mem_insert_self _ _)
    obtain ⟨v, hv⟩ := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    refine ⟨u + v, ?_⟩
    funext x
    rw [H1Function.add_toFun, hu, hv, Finset.sum_insert hi]

/-- The generation composition preserves `H¹`, and its value agrees with
the input outside all cutoff supports. -/
theorem fillScalarThrough_h1 [IsFiniteMeasure (volumeOn U)] (hU : IsOpen U)
    (I : Finset (Label d)) (ξ : Label d → Vec d → ℝ)
    (mean : Label d → (Vec d → ℝ) → ℝ) (j : ℕ) (w : H1Function U)
    (hLip : ∀ β ∈ I, ∃ L : ℝ, 0 ≤ L ∧ EucLip L (ξ β))
    (hRange : ∀ β ∈ I, ∀ x, ξ β x ∈ Icc (0 : ℝ) 1)
    (hCompact : ∀ β ∈ I, HasCompactSupport (ξ β))
    (hInside : ∀ β ∈ I, tsupport (ξ β) ⊆ U) :
    ∃ v : H1Function U, v.toFun = fillScalarThrough I ξ mean j w ∧
      IsW10pIn 2 U (fun x => v x - w x) (fun x => v.grad x - w.grad x) ∧
      ∀ x, (∀ β ∈ I, x ∉ tsupport (ξ β)) → v x = w x := by
  let step := fun (β : Label d) (z : Vec d → ℝ) => fillScalarStep (ξ β) (mean β z) z
  have hex (i : ℕ) : ∃ v : H1Function U, v.toFun = fillThrough I step i w := by
    induction i with
    | zero => exact ⟨w, rfl⟩
    | succ i ih =>
      obtain ⟨u, hu⟩ := ih
      let J := I.filter (fun β => β.generation = i)
      have hcor (β : Label d) (hβ : β ∈ J) :
          ∃ c : H1Function U, c.toFun = (fun x => step β u x - u x) := by
        have hmem := (Finset.mem_filter.mp hβ).1
        obtain ⟨L, hL, hlip⟩ := hLip β hmem
        obtain ⟨v, hv, _, c, hc, _⟩ := fillScalarStep_h1 hU u (mean β u)
          hlip hL (hRange β hmem) (hCompact β hmem) (hInside β hmem)
        refine ⟨c.toH1Function, ?_⟩
        rw [hc]
        funext x
        rw [hv]
      obtain ⟨c, hc⟩ := exists_sum_h1 J (fun β x => step β u x - u x) hcor
      refine ⟨u + c, ?_⟩
      rw [H1Function.add_toFun, hc, fillThrough, ← hu]
      rfl
  obtain ⟨v, hv⟩ := hex j
  have hval (x : Vec d) (hx : ∀ β ∈ I, x ∉ tsupport (ξ β)) : v x = w x := by
    rw [hv]
    exact fillThrough_eq_self_off_samples I step (fun β => tsupport (ξ β))
      (fun _ _ _ _ h => fillScalarStep_eq_of_cutoff_eq_zero (image_eq_zero_of_notMem_tsupport h))
      j w x hx
  let K := ⋃ β ∈ I, tsupport (ξ β)
  have hK : IsCompact K := I.isCompact_biUnion hCompact
  have hKU : K ⊆ U := iUnion₂_subset hInside
  let c := toH10OfCompact hU (v - w) hKU hK (by
    intro x _ hx
    rw [H1Function.sub_toFun]
    change v x - w x = 0
    rw [hval x (fun β hβ hz => hx (mem_iUnion₂.mpr ⟨β, hβ, hz⟩)), sub_self])
  refine ⟨v, hv, ⟨c.toH1Function.toW1pFunction, c.hasSupportedSmoothApproximation, ?_, ?_⟩, hval⟩
  · change (v - w).toFun =ᵐ[volumeOn U] (fun x => v x - w x)
    rw [H1Function.sub_toFun]
  · change (v - w).grad =ᵐ[volumeOn U] (fun x => v.grad x - w.grad x)
    rw [H1Function.sub_grad]

end IsotropicDrift.Construction

end
