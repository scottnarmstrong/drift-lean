/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.Generation
public import PDEFoundation.Sobolev.H1.Algebra
import IsotropicDrift.Construction.KitNotation

/-!
# Compatibility of the scalar and vector compositions

At each generation, the scalar and vector corrections are summed
using the same incoming field. This gives a Sobolev representative
whose chosen gradient is the literal vector composition.
-/

public section

open Set MeasureTheory PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)}

private theorem exists_sum_h1 {ι : Type*} (I : Finset ι)
    (f : ι → Vec d → ℝ) (F : ι → Vec d → Vec d)
    (hf : ∀ i ∈ I, ∃ u : H1Function U, u.toFun = f i ∧ u.grad = F i) :
    ∃ u : H1Function U, u.toFun = (fun x => ∑ i ∈ I, f i x) ∧
      u.grad = (fun x => ∑ i ∈ I, F i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, ?_⟩
    · funext x
      rw [Finset.sum_empty]
      rfl
    · funext x
      rw [Finset.sum_empty]
      rfl
  | insert i I hi ih =>
    obtain ⟨u, hu, hU⟩ := hf i (Finset.mem_insert_self _ _)
    obtain ⟨v, hv, hV⟩ := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    refine ⟨u + v, ?_, ?_⟩
    · funext x
      rw [H1Function.add_toFun, hu, hv, Finset.sum_insert hi]
    · funext x
      rw [H1Function.add_grad, hU, hV, Finset.sum_insert hi]

/-- The scalar composition has the vector composition for its weak
gradient when each local step has this compatibility on the incoming
Sobolev data of its generation. -/
theorem fillThrough_gradient
    (I : Finset (Label d)) (S : Label d → (Vec d → ℝ) → Vec d → ℝ)
    (L : Label d → (Vec d → Vec d) → Vec d → Vec d)
    (w : H1Function U)
    (hlocal : ∀ j : ℕ, ∀ β ∈ I, β.generation = j →
      ∀ u : H1Function U, u.toFun = fillThrough I S j w →
        ∃ v : H1Function U, v.toFun = S β u ∧ v.grad = L β u.grad)
    (j : ℕ) :
    ∃ v : H1Function U, v.toFun = fillThrough I S j w ∧ v.grad = fillThrough I L j w.grad := by
  induction j with
  | zero => exact ⟨w, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨u, hu, hDu⟩ := ih
    let J := I.filter (fun β => β.generation = j)
    let f := fun (β : Label d) x => S β u x - u x
    let F := fun (β : Label d) x => L β u.grad x - u.grad x
    have hcor (β : Label d) (hβ : β ∈ J) :
        ∃ c : H1Function U, c.toFun = f β ∧ c.grad = F β := by
      obtain ⟨hI, hj⟩ := Finset.mem_filter.mp hβ
      obtain ⟨v, hv, hDv⟩ := hlocal j β hI hj u hu
      refine ⟨v - u, ?_, ?_⟩
      · rw [H1Function.sub_toFun, hv]
      · rw [H1Function.sub_grad, hDv]
    obtain ⟨c, hc, hDc⟩ := exists_sum_h1 J f F hcor
    refine ⟨u + c, ?_, ?_⟩
    · rw [H1Function.add_toFun, hc, fillThrough, ← hu]
      rfl
    · rw [H1Function.add_grad, hDc, fillThrough, ← hDu]
      rfl

end IsotropicDrift.Construction

end
