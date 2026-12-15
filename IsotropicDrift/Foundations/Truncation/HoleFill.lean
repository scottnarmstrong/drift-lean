/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.HoleCorrection
public import IsotropicDrift.Foundations.Truncation.SobolevConstant
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# Filling the Sobolev tests in finitely many holes

The corrections from the separate collars have disjoint supports.
Filling preserves the zero trace, leaves values and gradients unchanged
on the exterior, and kills the gradient in the holes.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Truncation

private theorem sum_toFun {d m : ℕ} {U : Set (Vec d)} (p : Fin m → H1Function U)
    (I : Finset (Fin m)) (x : Vec d) :
    (∑ j ∈ I, p j).toFun x = ∑ j ∈ I, (p j).toFun x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, H1Function.zero_toFun, Pi.zero_apply]
  | insert j I hj ih =>
    simp only [Finset.sum_insert hj, H1Function.add_toFun, ih]

private theorem sum_grad {d m : ℕ} {U : Set (Vec d)} (p : Fin m → H1Function U)
    (I : Finset (Fin m)) (x : Vec d) :
    (∑ j ∈ I, p j).grad x = ∑ j ∈ I, (p j).grad x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, H1Function.zero_grad, Pi.zero_apply]
  | insert j I hj ih =>
    simp only [Finset.sum_insert hj, H1Function.add_grad, ih]

private theorem exists_hole_neighborhood {d m : ℕ} {U : Set (Vec d)} {H : Fin m → Set (Vec d)}
    (hU : IsOpen U) (hH : ∀ i, IsCompact (H i)) (hHU : ∀ i, H i ⊆ U)
    (hdisj : Pairwise fun i j => Disjoint (H i) (H j)) (j : Fin m)
    {V : Set (Vec d)} (hV : IsOpen V) (hfront : frontier (H j) ⊆ V) :
    ∃ O : Set (Vec d), IsOpen O ∧ H j ⊆ O ∧ O ⊆ U ∧ O \ H j ⊆ V ∧
      ∀ i ≠ j, Disjoint O (H i) := by
  classical
  let K := ⋃ i, if i = j then ∅ else H i
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i => by
    by_cases hi : i = j
    · simp only [ite_eq_left hi, isClosed_empty]
    · simp only [ite_eq_right hi, (hH i).isClosed]
  let O := (interior (H j) ∪ V) ∩ (U \ K)
  refine ⟨O, (isOpen_interior.union hV).inter (hU.sdiff hK), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : x ∈ interior (H j) ∪ V := by
      by_cases hxi : x ∈ interior (H j)
      · exact Or.inl hxi
      · exact Or.inr (hfront ⟨subset_closure hx, hxi⟩)
    refine ⟨h1, hHU j hx, ?_⟩
    intro hxK
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxK
    by_cases hij : i = j
    · simp only [ite_eq_left hij, mem_empty_iff_false] at hi
    · rw [ite_eq_right hij] at hi
      exact Set.disjoint_left.mp (hdisj hij) hi hx
  · exact fun _ hx => hx.2.1
  · rintro x ⟨⟨hxi, _⟩, hxH⟩
    exact hxi.elim (fun hi => (hxH (interior_subset hi)).elim) id
  · intro i hij
    exact Set.disjoint_left.mpr fun x hxO hxH =>
      hxO.2.2 (mem_iUnion.mpr ⟨i, by simpa only [ite_eq_right hij] using hxH⟩)

/-- A zero-trace test constant on a collar of each hole boundary can be filled
in all the holes with those constants. -/
theorem exists_filled_test {d m : ℕ} {U : Set (Vec d)} {H : Fin m → Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hH : ∀ j, IsCompact (H j))
    (hHU : ∀ j, H j ⊆ U) (hdisj : Pairwise fun i j => Disjoint (H i) (H j))
    (u : H10Function U) (c : Fin m → ℝ)
    (hcollar : ∀ j, ∃ V : Set (Vec d), IsOpen V ∧ frontier (H j) ⊆ V ∧
      EqOn u.toFun (fun _ => c j) V) :
    ∃ w : H10Function U, IsConstantNearHoles U H w.toFun ∧
      EqOn w.toFun u.toFun (exterior U H) ∧
      w.grad =ᵐ[volume.restrict U] (exterior U H).indicator u.grad := by
  classical
  let K := ⋃ j, H j
  have hK : IsCompact K := isCompact_iUnion fun j => hH j
  have hKU : K ⊆ U := iUnion_subset hHU
  have hdata (j : Fin m) : ∃ (p : H10Function U) (V : Set (Vec d)),
      IsOpen V ∧ H j ⊆ V ∧ V ⊆ U ∧
      (∀ i ≠ j, Disjoint V (H i)) ∧
      EqOn (fun x => u x + p.toFun x) (fun _ => c j) V ∧
      p.toFun = (H j).indicator (fun x => c j - u x) ∧
      (∀ᵐ x ∂volume.restrict U, p.grad x = - (H j).indicator u.grad x) := by
    obtain ⟨V, hV, hJV, heq⟩ := hcollar j
    obtain ⟨O, hO, hHO, hOU, hOV, hdisjO⟩ :=
      exists_hole_neighborhood hU.1 hH hHU hdisj j hV hJV
    obtain ⟨p, W, hW, hHW, hWO, hvalue, hv, hg⟩ :=
      exists_hole_correction hU (hH j) hO hHO hOU u.toH1Function (c j) (heq.mono hOV)
    exact ⟨p, W, hW, hHW, hWO.trans hOU, fun i hi =>
      Disjoint.mono_left hWO (hdisjO i hi), hvalue, hv, hg⟩
  choose p V hV hHV hVU hdisjV hvalue hp hgrad using hdata
  let q : H1Function U := ∑ j, (p j).toH1Function
  have hq0 (x : Vec d) (hx : x ∉ K) : q x = 0 := by
    change (∑ j, (p j).toH1Function).toFun x = 0
    rw [sum_toFun]
    apply Finset.sum_eq_zero
    intro j _
    change (p j).toFun x = 0
    rw [hp j, indicator_of_notMem (fun hj => hx (mem_iUnion.mpr ⟨j, hj⟩))]
  have hqs : tsupport q.toFun ⊆ K :=
    closure_minimal (fun x hx => by
      by_contra hn
      exact hx (hq0 x hn)) hK.isClosed
  let q₀ := toH10OfCompact hU.1 q (hqs.trans hKU) (hK.of_isClosed_subset isClosed_closure hqs)
    (fun _ _ hx => image_eq_zero_of_notMem_tsupport hx)
  let w := h10Sub u (h10Sub (h10Sub q₀ q₀) q₀)
  have hw (x : Vec d) : w.toFun x = u x + q x := by
    change u x - ((q x - q x) - q x) = _
    abel
  refine ⟨w, ?_, ?_, ?_⟩
  · intro j
    refine ⟨V j, hV j, hHV j, hVU j, c j, ae_restrict_of_forall_mem (hV j).measurableSet ?_⟩
    intro x hx
    rw [hw]
    change u x + (∑ i, (p i).toH1Function).toFun x = c j
    rw [sum_toFun, Finset.sum_eq_single j]
    · exact hvalue j hx
    · intro i _ hij
      have hi : x ∉ H i := fun hxi => Set.disjoint_left.mp (hdisjV j i hij) hx hxi
      change (p i).toFun x = 0
      rw [hp i, indicator_of_notMem hi]
    · simp
  · intro x hx
    exact (hw x).trans (by rw [hq0 x hx.2, add_zero])
  · filter_upwards [ae_all_iff.mpr hgrad, ae_restrict_mem hU.1.measurableSet] with x hx hxU
    have hwgrad : w.grad x = u.grad x + q.grad x := by
      change u.grad x - ((q.grad x - q.grad x) - q.grad x) = _
      abel
    rw [hwgrad]
    change u.grad x + (∑ j, (p j).toH1Function).grad x = _
    rw [sum_grad]
    by_cases hxK : x ∈ K
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hxK
      rw [indicator_of_notMem (show x ∉ exterior U H from fun h => h.2 hxK)]
      rw [Finset.sum_eq_single j, hx j, indicator_of_mem hj, add_neg_cancel]
      · intro i _ hij
        rw [hx i, indicator_of_notMem (fun hi => Set.disjoint_left.mp (hdisj hij) hi hj),
          neg_zero]
      · simp
    · rw [indicator_of_mem (show x ∈ exterior U H from ⟨hxU, hxK⟩)]
      have hs : (∑ j, (p j).toH1Function.grad x) = 0 := Finset.sum_eq_zero fun j _ => by
        rw [hx j, indicator_of_notMem (fun hj => hxK (mem_iUnion.mpr ⟨j, hj⟩)), neg_zero]
      rw [hs, add_zero]

end IsotropicDrift.Foundations.Truncation
