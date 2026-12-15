/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Clearing.AnnularOperator
import IsotropicDrift.Foundations.Clearing.AnnularLinearity
import IsotropicDrift.Foundations.Clearing.RemovalLinearity

/-! # Reindexing and linearity of the finite annular formula

The processed balls of Section 8 may be indexed by any finite type, and the
equations of Section 8 are linear in the datum, as used for the linear map
`L_A` of Section 8. -/

public section

open PDE Set MeasureTheory IsotropicDrift.Foundations
open IsotropicDrift.Foundations.Clearing IsotropicDrift.Foundations.Poincare

namespace IsotropicDrift.Construction

variable {d k : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']

private theorem sum_filter_equiv {M : Type*} [AddCommMonoid M] (e : ι' ≃ ι) (q : ι → Prop)
    [DecidablePred q] (g : ι → M) :
    ∑ i ∈ Finset.univ.filter (fun i => q (e i)), g (e i) =
      ∑ i ∈ Finset.univ.filter q, g i := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact e.sum_comp (fun i => if q i then g i else 0)

/-- Renaming the finite index set does not change the recursive current. -/
theorem incomingCurrent_reindex (e : ι' ≃ ι) (date : ι → ℕ) (ζ : ι → Vec d → ℝ)
    (G : Vec d → Vec d) (h : ι → Vec d → Vec d) (j m : ℕ) :
    incomingCurrent (fun i => date (e i)) (fun i => ζ (e i)) G (fun i => h (e i)) j m =
      incomingCurrent date ζ G h j m := by
  classical
  have hθ : generationCutoff (fun i => date (e i)) (fun i => ζ (e i)) =
      generationCutoff date ζ := by
    funext l x
    unfold generationCutoff
    rw [← sum_filter_equiv (M := ℝ) e (fun i => date i = l) (fun i => ζ i x)]
  funext x
  unfold incomingCurrent
  rw [hθ]
  dsimp only
  have hs (l : ℕ) : ∑ i ∈ Finset.univ.filter (fun i => date (e i) = l), h (e i) x =
      ∑ i ∈ Finset.univ.filter (fun i => date i = l), h i x :=
    sum_filter_equiv (M := Vec d) e (fun i => date i = l) (fun i => h i x)
  simp only [hs]

/-- Renaming the finite index set preserves the crescent equations. -/
theorem removalTuple_reindex (e : ι' ≃ ι) {date : ι → Fin k} {W : ι → Set (Vec d)}
    {ζ : ι → Vec d → ℝ} {f : Vec d → ℝ} {G : Vec d → Vec d} {h : ι → Vec d → Vec d}
    (hh : IsRemovalTuple date W ζ f G h) :
    IsRemovalTuple (fun i => date (e i)) (fun i => W (e i)) (fun i => ζ (e i)) f G
      (fun i => h (e i)) := by
  intro i
  obtain ⟨u, hu, hs⟩ := hh (e i)
  refine ⟨u, hu, ?_⟩
  rw [incomingCurrent_reindex e (fun l => (date l).val) ζ G h]
  exact hs

private theorem incomingCurrent_const_smul (date : ι → ℕ) (ζ : ι → Vec d → ℝ)
    (G : Vec d → Vec d) (h : ι → Vec d → Vec d) (j m : ℕ) (c : ℝ) :
    incomingCurrent date ζ (c • G) (fun i => c • h i) j m =
      c • incomingCurrent date ζ G h j m := by
  funext x
  simp only [incomingCurrent, Pi.smul_apply, smul_add, Finset.smul_sum]
  rw [smul_comm _ c (G x)]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  exact Finset.sum_congr rfl fun i _ => smul_comm _ c (h i x)

private theorem isWeakSolution_const_smul {W : Set (Vec d)} {u : H1Function W}
    {f : Vec d → ℝ} (hu : Neumann.IsWeakSolution u f 0) (c : ℝ) :
    Neumann.IsWeakSolution (c • u) (c • f) 0 := by
  refine ⟨hu.1.const_smul c, hu.2.1, fun v => ?_⟩
  have hv := hu.2.2 v
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero,
    add_zero] at hv ⊢
  simp only [H1Function.smul_grad, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, integral_const_mul]
  exact congrArg (c * ·) hv

/-- The solutions of the finite annular formula form a linear relation. -/
theorem HasAnnularCurrentFormula.add_const_mul {F : Finset (Label d)} {x : Vec d} {R : ℝ}
    {m : ℕ} {f f' : Vec d → ℝ} {G G' : Vec d → Vec d} (c : ℝ)
    (hG : HasAnnularCurrentFormula F x R m f G)
    (hG' : HasAnnularCurrentFormula F x R m f' G') :
    HasAnnularCurrentFormula F x R m (fun y => f y + c * f' y)
      (fun y => G y + c • G' y) := by
  classical
  let P := annularProcessed F x R m
  let : Fintype P := Fintype.ofFinite P
  obtain ⟨u, h, hu, hT, rfl⟩ := hG
  obtain ⟨v, l, hv, hT', rfl⟩ := hG'
  have hfe : (fun y => f y + c * f' y) = f - (-c) • f' := by
    funext y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sub_neg_eq_add]
  have hJ : (clearA x R).indicator (u - (-c) • v).grad =
      (clearA x R).indicator u.grad - (-c) • (clearA x R).indicator v.grad := by
    funext y
    by_cases hy : y ∈ clearA x R
    · simp only [indicator_of_mem hy, Pi.sub_apply, Pi.smul_apply, H1Function.sub_grad,
        H1Function.smul_grad]
    · simp only [indicator_of_notMem hy, Pi.sub_apply, Pi.smul_apply, smul_zero, sub_zero]
  have hSol := isWeakSolution_sub_zeroFlux hu (isWeakSolution_const_smul hv (-c))
  have hTup := hT.sub (hT'.smul (-c))
  refine ⟨u - (-c) • v, fun i => h i - (-c) • l i, ?_⟩
  dsimp only
  rw [hfe, hJ]
  refine ⟨hSol, hTup, ?_⟩
  rw [incomingCurrent_sub, incomingCurrent_const_smul]
  funext y
  simp only [Pi.sub_apply, Pi.smul_apply, neg_smul, Pi.neg_apply, sub_neg_eq_add]

end IsotropicDrift.Construction
