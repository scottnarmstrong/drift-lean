/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Defs
import IsotropicDrift.Proofs.UpdateMeasPatch.RandomFinite

/-!
# The cutoff products of `e.patch` are measurable

The list `I = {D' ≠ D : D' meets B_{1.4}}` of the formula (e.patch) (Section 11) is a random
finite set; it is given by a listing `Dl i ω` of holes over the indices `i ∈ S ω` (injective, with
image `I`), measurable membership events, and measurable root centres and generations.  If the
cutoffs `ζ_{D'}` are jointly measurable in `(ω, x)`, then `Π_D`, `ω_i`, the coefficients
`patchCoef` and the factors `χ(x_i)` are jointly measurable functions.
-/

public section

open MeasureTheory Set
open IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA PDE

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {Ω : Type*} {ι : Type*}
  {p : ConstructionParams d} {H : Ω → Set (Label d)} {D : Ω → Hole d}
  {Dl : ι → Ω → Hole d} {S : Ω → Set ι}

/-- A product over a conditional image index set, in terms of the indices. -/
theorem finprod_cond_image {α β : Type*} (g : β → α) (s : Set β) (hg : InjOn g s)
    (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    ∏ᶠ (a ∈ g '' s) (_ : P a), f a = ∏ᶠ j ∈ s, (if P (g j) then f (g j) else 1) := by
  have h : ∀ a, (∏ᶠ (_ : P a), f a) = if P a then f a else 1 := fun a => finprod_eq_if
  calc ∏ᶠ (a ∈ g '' s) (_ : P a), f a = ∏ᶠ a ∈ g '' s, (if P a then f a else 1) :=
        finprod_mem_congr rfl (fun a _ => h a)
    _ = _ := finprod_mem_image hg

/-- `Π_D` as a product over the indices of the listing. -/
theorem patchPi_eq_finprod (hinj : ∀ ω, InjOn (fun i => Dl i ω) (S ω))
    (himg : ∀ ω, (fun i => Dl i ω) '' S ω = patchI p (H ω) (D ω)) (ω : Ω) (x : Vec d) :
    patchPi p (H ω) (D ω) x = ∏ᶠ i ∈ S ω, (1 - holeCutoff p (H ω) (Dl i ω) x) := by
  unfold patchPi
  rw [← himg ω, finprod_mem_image (hinj ω)]

/-- `ω_i` as a product over the indices of the listing. -/
theorem patchOmega_eq_finprod (hinj : ∀ ω, InjOn (fun i => Dl i ω) (S ω))
    (himg : ∀ ω, (fun i => Dl i ω) '' S ω = patchI p (H ω) (D ω)) (ω : Ω) (i : ι) (x : Vec d) :
    patchOmega p (H ω) (D ω) (Dl i ω) x = holeCutoff p (H ω) (Dl i ω) x *
      ∏ᶠ j ∈ S ω, (if holeGen p (H ω) (Dl i ω) < holeGen p (H ω) (Dl j ω)
        then 1 - holeCutoff p (H ω) (Dl j ω) x else 1) := by
  unfold patchOmega
  rw [← himg ω, finprod_cond_image _ _ (hinj ω)
    (fun D'' => holeGen p (H ω) (Dl i ω) < holeGen p (H ω) D'')
    (fun D'' => 1 - holeCutoff p (H ω) D'' x)]

/-- The constant factor of `ω_i` as a product over the indices of the listing. -/
theorem patchCoef_eq_finprod (hinj : ∀ ω, InjOn (fun i => Dl i ω) (S ω))
    (himg : ∀ ω, (fun i => Dl i ω) '' S ω = patchI p (H ω) (D ω)) (ω : Ω) (i : ι) :
    patchCoef p (H ω) (D ω) (Dl i ω) =
      ∏ᶠ j ∈ S ω, (if holeGen p (H ω) (Dl i ω) < holeGen p (H ω) (Dl j ω)
        then 1 - holeCutoff p (H ω) (Dl j ω) (Dl i ω).rootCenter else 1) := by
  unfold patchCoef
  rw [← himg ω, finprod_cond_image _ _ (hinj ω)
    (fun D'' => holeGen p (H ω) (Dl i ω) < holeGen p (H ω) D'')
    (fun D'' => 1 - holeCutoff p (H ω) D'' (Dl i ω).rootCenter)]

variable [MeasurableSpace Ω] [Countable ι]

/-- `Π_D` is jointly measurable. -/
theorem measurable_patchPi (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hinj : ∀ ω, InjOn (fun i => Dl i ω) (S ω))
    (himg : ∀ ω, (fun i => Dl i ω) '' S ω = patchI p (H ω) (D ω))
    (hfin : ∀ ω, (S ω).Finite)
    (hχl : ∀ i, Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (Dl i q.1) q.2) :
    Measurable fun q : Ω × Vec d => patchPi p (H q.1) (D q.1) q.2 := by
  have h : (fun q : Ω × Vec d => patchPi p (H q.1) (D q.1) q.2) =
      fun q => ∏ᶠ i ∈ S q.1, (1 - holeCutoff p (H q.1) (Dl i q.1) q.2) :=
    funext fun q => patchPi_eq_finprod hinj himg q.1 q.2
  rw [h]
  exact measurable_finprod_mem_random (S := fun q : Ω × Vec d => S q.1)
    (fun i => measurable_fst (hS i)) (fun q => hfin q.1) fun i => measurable_const.sub (hχl i)

/-- `ω_i` is jointly measurable. -/
theorem measurable_patchOmega (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hinj : ∀ ω, InjOn (fun i => Dl i ω) (S ω))
    (himg : ∀ ω, (fun i => Dl i ω) '' S ω = patchI p (H ω) (D ω))
    (hfin : ∀ ω, (S ω).Finite)
    (hgen : ∀ i, Measurable fun ω => holeGen p (H ω) (Dl i ω))
    (hχl : ∀ i, Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (Dl i q.1) q.2) (i : ι) :
    Measurable fun q : Ω × Vec d => patchOmega p (H q.1) (D q.1) (Dl i q.1) q.2 := by
  have h : (fun q : Ω × Vec d => patchOmega p (H q.1) (D q.1) (Dl i q.1) q.2) =
      fun q => holeCutoff p (H q.1) (Dl i q.1) q.2 * ∏ᶠ j ∈ S q.1,
        (if holeGen p (H q.1) (Dl i q.1) < holeGen p (H q.1) (Dl j q.1)
          then 1 - holeCutoff p (H q.1) (Dl j q.1) q.2 else 1) :=
    funext fun q => patchOmega_eq_finprod hinj himg q.1 i q.2
  rw [h]
  refine (hχl i).mul (measurable_finprod_mem_random (S := fun q : Ω × Vec d => S q.1)
    (fun j => measurable_fst (hS j)) (fun q => hfin q.1) fun j => ?_)
  refine Measurable.ite ?_ (measurable_const.sub (hχl j)) measurable_const
  exact measurableSet_lt ((hgen i).comp measurable_fst) ((hgen j).comp measurable_fst)

/-- The constant factor `patchCoef` of `ω_i` is measurable in the parameter. -/
theorem measurable_patchCoef (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hinj : ∀ ω, InjOn (fun i => Dl i ω) (S ω))
    (himg : ∀ ω, (fun i => Dl i ω) '' S ω = patchI p (H ω) (D ω))
    (hfin : ∀ ω, (S ω).Finite)
    (hgen : ∀ i, Measurable fun ω => holeGen p (H ω) (Dl i ω))
    (hlc : ∀ i, Measurable fun ω => (Dl i ω).rootCenter)
    (hχl : ∀ i, Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (Dl i q.1) q.2) (i : ι) :
    Measurable fun ω => patchCoef p (H ω) (D ω) (Dl i ω) := by
  have h : (fun ω => patchCoef p (H ω) (D ω) (Dl i ω)) = fun ω => ∏ᶠ j ∈ S ω,
      (if holeGen p (H ω) (Dl i ω) < holeGen p (H ω) (Dl j ω)
        then 1 - holeCutoff p (H ω) (Dl j ω) (Dl i ω).rootCenter else 1) :=
    funext fun ω => patchCoef_eq_finprod hinj himg ω i
  rw [h]
  refine measurable_finprod_mem_random hS hfin fun j => ?_
  have hj : Measurable fun ω => holeCutoff p (H ω) (Dl j ω) (Dl i ω).rootCenter :=
    Measurable.comp (g := fun q : Ω × Vec d => holeCutoff p (H q.1) (Dl j q.1) q.2)
      (f := fun ω => (ω, (Dl i ω).rootCenter)) (hχl j) (measurable_id.prodMk (hlc i))
  exact Measurable.ite (measurableSet_lt (hgen i) (hgen j)) (measurable_const.sub hj)
    measurable_const

/-- The factor `χ(x_i)` is measurable in the parameter. -/
theorem measurable_cutoff_center {χ : Ω → Vec d → ℝ}
    (hχ : Measurable fun q : Ω × Vec d => χ q.1 q.2) {c : Ω → Vec d} (hc : Measurable c) :
    Measurable fun ω => χ ω (c ω) :=
  hχ.comp (measurable_id.prodMk hc)

end IsotropicDrift.Proofs.UpdateMeasPatch

end
