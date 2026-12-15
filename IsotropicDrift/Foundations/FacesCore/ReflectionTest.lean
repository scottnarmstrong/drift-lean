/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.Tiles
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.FacesCore.ReflectedSobolev
import IsotropicDrift.Foundations.Gluing.ContinuousTrace
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.Ch4.Compact
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.H1.Smooth
import PDEFoundation.Sobolev.H1.ZeroBoundaryLimit

/-!
# Parity sums of reflected tests

The unsigned sum is in `H¹(Q)` and the signed sum in `H¹₀(Q)` as
used in Section 8.
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped BigOperators ENNReal Topology

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

private theorem memH10_of_frontier_zero {V : Set (Vec d)} (hV : IsOpen V)
    (hcompact : IsCompact (closure V)) (u : H1Function V)
    (hc : Continuous u.toFun) (hz : ∀ x ∈ frontier V, u x = 0) : MemH10 V u.toFun := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨w, hw, hval, hgrad⟩ := Gluing.hasRelativeZeroTrace_of_frontier_tendsto (U := univ)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hV u.toW1pFunction (fun x hx => by
      have ht := (hc.continuousWithinAt (s := V) (x := x)).tendsto
      rw [hz x hx.2] at ht
      exact ht)
  let v (n : ℕ) := (w n).toH1Function
  have hs (n : ℕ) : tsupport (v n).toFun ⊆ V := by
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp (hw n) ⟨mem_univ _, hn⟩ hx
  refine memH10_of_tendsto_H1 hV u v (fun n => ?_) ?_ (fun i => ?_)
  · apply (v n).memH10_of_hasSupportedSmoothApproximation
    exact Ch4Infra.nonempty_supportedSmoothApproximation_of_compact hV (v n) (hs n)
      (hcompact.of_isClosed_subset (isClosed_tsupport _) ((hs n).trans subset_closure))
      (fun _ _ hx => image_eq_zero_of_notMem_tsupport hx)
  · exact hval.congr fun n => eLpNorm_sub_swap (v n).toFun u.toFun
  · exact (hgrad i).congr fun n => eLpNorm_sub_swap (fun x => (v n).grad x i) (fun x => u.grad x i)

private theorem exists_face_of_mem_frontier (y : Vec d) {h : ℝ} (x : Vec d)
    (hx : x ∈ frontier (cube y h)) : ∃ i, x i = y i - h / 2 ∨ x i = y i + h / 2 := by
  let B : Set (Vec d) := univ.pi fun i => Icc (y i - h / 2) (y i + h / 2)
  have hsub : cube y h ⊆ B := by
    intro z hz i hi
    exact ⟨(hz i hi).1.le, (hz i hi).2.le⟩
  have hB : IsClosed B := isClosed_set_pi fun _ _ => isClosed_Icc
  have hxb : x ∈ B := closure_minimal hsub hB hx.1
  have hxn : x ∉ cube y h := by
    rw [(PoincareForms.isOpen_cube y h).frontier_eq] at hx
    exact hx.2
  by_contra hn
  apply hxn
  intro i hi
  have hb := hxb i hi
  exact ⟨lt_of_le_of_ne hb.1 (fun he => hn ⟨i, Or.inl he.symm⟩),
    lt_of_le_of_ne hb.2 (fun he => hn ⟨i, Or.inr he⟩)⟩

private theorem parity_split_at (i : Fin d) (s : SignType)
    (b : {j : Fin d // j ≠ i} → SignType) :
    let e := (Equiv.funSplitAt i SignType).symm (s, b)
    faceTileParity e = (∏ j ∈ Finset.univ.erase i,
      faceTileSign ((Equiv.funSplitAt i SignType).symm (0, b)) j) * (if s = 0 then 1 else -1) := by
  let E := Equiv.funSplitAt i SignType
  change faceTileParity (E.symm (s, b)) = _
  have he := E.apply_symm_apply (s, b)
  have h0 := E.apply_symm_apply (0, b)
  have hi : E.symm (s, b) i = s := congrArg Prod.fst he
  have hj (j : Fin d) (hj : j ≠ i) : E.symm (s, b) j = E.symm (0, b) j :=
    (congrFun (congrArg Prod.snd he) ⟨j, hj⟩).trans (congrFun (congrArg Prod.snd h0) ⟨j, hj⟩).symm
  rw [faceTileParity, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hm
    change faceTileSign (E.symm (s, b)) j = faceTileSign (E.symm (0, b)) j
    simp only [faceTileSign, hj j (Finset.ne_of_mem_erase hm)]
  · rw [faceTileSign, hi]

private theorem reflectPoint_split_at_eq (y : Vec d) (h : ℝ) (i : Fin d) (x : Vec d)
    (s : SignType) (hx : x i = y i + (s : ℝ) * h / 2)
    (b : {j : Fin d // j ≠ i} → SignType) :
    reflectPoint y h ((Equiv.funSplitAt i SignType).symm (s, b)) x =
      reflectPoint y h ((Equiv.funSplitAt i SignType).symm (0, b)) x := by
  let E := Equiv.funSplitAt i SignType
  have he := E.apply_symm_apply (s, b)
  have h0 := E.apply_symm_apply (0, b)
  ext j
  by_cases hj : j = i
  · subst j
    have hs : E.symm (s, b) i = s := congrArg Prod.fst he
    have hz : E.symm (0, b) i = 0 := congrArg Prod.fst h0
    change (if E.symm (s, b) i = 0 then x i else 2 * y i + (E.symm (s, b) i : ℝ) * h - x i) =
      (if E.symm (0, b) i = 0 then x i else 2 * y i + (E.symm (0, b) i : ℝ) * h - x i)
    rw [hs, hz, ite_eq_left rfl]
    split_ifs
    · rfl
    · rw [hx]
      ring
  · have hs : E.symm (s, b) j = E.symm (0, b) j :=
      (congrFun (congrArg Prod.snd he) ⟨j, hj⟩).trans (congrFun (congrArg Prod.snd h0) ⟨j, hj⟩).symm
    change (if E.symm (s, b) j = 0 then x j else 2 * y j + (E.symm (s, b) j : ℝ) * h - x j) =
      (if E.symm (0, b) j = 0 then x j else 2 * y j + (E.symm (0, b) j : ℝ) * h - x j)
    rw [hs]

private theorem outside_other_face (y : Vec d) {h : ℝ} (i : Fin d) (x : Vec d)
    (s : SignType) (hs : s ≠ 0) (hx : x i = y i + (s : ℝ) * h / 2)
    (b : {j : Fin d // j ≠ i} → SignType) :
    reflectPoint y h ((Equiv.funSplitAt i SignType).symm (-s, b)) x ∉ cube y (3 * h) := by
  let E := Equiv.funSplitAt i SignType
  have he : E.symm (-s, b) i = -s := congrArg Prod.fst (E.apply_symm_apply (-s, b))
  intro hn
  have hi := hn i (mem_univ i)
  change y i - (3 * h) / 2 < reflectPoint y h (E.symm (-s, b)) x i ∧
    reflectPoint y h (E.symm (-s, b)) x i < y i + (3 * h) / 2 at hi
  have hR : reflectPoint y h (E.symm (-s, b)) x i = y i - (s : ℝ) * (3 * h / 2) := by
    simp only [reflectPoint, he, SignType.coe_neg]
    have hne : -s ≠ 0 := by
      intro hh
      have hh' := congrArg Neg.neg hh
      exact hs (by simpa only [neg_neg, neg_zero] using hh')
    rw [ite_eq_right hne, hx]
    ring
  rw [hR] at hi
  cases s with
  | zero => exact hs rfl
  | neg => norm_num at hi
  | pos => norm_num at hi

private theorem parity_test_zero_on_frontier (y : Vec d) {h : ℝ}
    (φ : WeakTestFunction (cube y (3 * h))) (x : Vec d) (hx : x ∈ frontier (cube y h)) :
    (∑ ε : Fin d → SignType, faceTileParity ε * φ (reflectPoint y h ε x)) = 0 := by
  obtain ⟨i, hi⟩ := exists_face_of_mem_frontier y x hx
  obtain ⟨s, hs, hx'⟩ : ∃ s : SignType, s ≠ 0 ∧ x i = y i + (s : ℝ) * h / 2 := by
    rcases hi with hl | hu
    · exact ⟨-1, by decide, by simpa only [SignType.coe_neg, SignType.coe_one, neg_one_mul, neg_div, sub_eq_add_neg] using hl⟩
    · exact ⟨1, by decide, by simpa only [SignType.coe_one, one_mul] using hu⟩
  let E := Equiv.funSplitAt i SignType
  rw [← E.symm.sum_comp (fun ε => faceTileParity ε * φ (reflectPoint y h ε x)), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  have hzero : φ (reflectPoint y h (E.symm (-s, b)) x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => outside_other_face y i x s hs hx' b (φ.tsupport_subset hm))
  have href := reflectPoint_split_at_eq y h i x s hx' b
  have hpar (t : SignType) := parity_split_at i t b
  change (∑ t : SignType, faceTileParity (E.symm (t, b)) * φ (reflectPoint y h (E.symm (t, b)) x)) = 0
  rw [SignType.univ_eq]
  have hsum (f : SignType → ℝ) : (∑ t ∈ ({0, -1, 1} : Finset SignType), f t) = f 0 + f (-1) + f 1 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum]
  have hf0 := hpar 0
  have hfs := hpar s
  dsimp only at hf0 hfs
  rw [ite_eq_left rfl, mul_one] at hf0
  rw [ite_eq_right hs, mul_neg_one] at hfs
  change faceTileParity (E.symm (0, b)) = _ at hf0
  change faceTileParity (E.symm (s, b)) = _ at hfs
  change reflectPoint y h (E.symm (s, b)) x = _ at href
  rw [hf0]
  cases s with
  | zero => exact (hs rfl).elim
  | neg => rw [show SignType.neg = (-1 : SignType) from rfl] at hfs href hzero
           rw [show -(-1 : SignType) = 1 from rfl] at hzero
           rw [hfs, href, hzero]; ring
  | pos => rw [show SignType.pos = (1 : SignType) from rfl] at hfs href hzero
           rw [hfs, href, hzero]; ring

private theorem exists_faceTest_sum (y : Vec d) (h : ℝ)
    (φ : WeakTestFunction (cube y (3 * h))) (b : (Fin d → SignType) → ℝ) :
    ∃ ψ : H1Function (cube y h), Continuous ψ.toFun ∧
      (∀ x, ψ x = ∑ ε, b ε * φ (reflectPoint y h ε x)) ∧
      ∀ x, ψ.grad x = ∑ ε, b ε • (faceTileMatrix ε *ᵥ φ.grad (reflectPoint y h ε x)) := by
  let f (ε : Fin d → SignType) (x : Vec d) := b ε * φ (reflectPoint y h ε x)
  have hcomp (ε : Fin d → SignType) : ContDiff ℝ (⊤ : ℕ∞) (fun x => φ (reflectPoint y h ε x)) :=
    φ.contDiff.comp (reflectPoint_contDiff y h ε)
  have hf (ε : Fin d → SignType) : ContDiff ℝ (⊤ : ℕ∞) (f ε) := contDiff_const.mul (hcomp ε)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑ ε, f ε x) := ContDiff.sum fun ε _ => hf ε
  let hQ := PoincareForms.isOpenBoundedConvexDomain_cube y h
  let ψ := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ (hsmooth.of_le (by simp))
  refine ⟨ψ, hsmooth.continuous, fun _ => rfl, ?_⟩
  intro x
  change classicalGradient (fun x => ∑ ε, f ε x) x = _
  ext j
  rw [classicalGradient_apply, fderiv_fun_sum (fun ε _ => (hf ε).differentiable (by simp) x),
    _root_.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro ε _
  change fderiv ℝ (fun z => b ε * φ (reflectPoint y h ε z)) x (basisVec j) = _
  rw [fderiv_const_mul ((hcomp ε).differentiable (by simp) x), _root_.smul_apply, smul_eq_mul,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  have hΦ := classicalGradient_reflectPoint_comp y h ε x (φ.contDiff.differentiable (by simp) _)
  exact congrFun hΦ j

/-- The sum of the reflected tests over all tiles, with its gradient. -/
theorem exists_faceTest_unsigned (y : Vec d) (h : ℝ) (φ : WeakTestFunction (cube y (3 * h))) :
    ∃ ψ : H1Function (cube y h), (∀ x, ψ x = ∑ ε, φ (reflectPoint y h ε x)) ∧
      ∀ x, ψ.grad x = ∑ ε, faceTileMatrix ε *ᵥ φ.grad (reflectPoint y h ε x) := by
  obtain ⟨ψ, _, hval, hgrad⟩ := exists_faceTest_sum y h φ (fun _ => 1)
  refine ⟨ψ, ?_, ?_⟩
  · simpa only [one_mul] using hval
  · simpa only [one_smul] using hgrad

/-- The signed sum of the reflected tests has zero trace on the original cube. -/
theorem exists_faceTest_signed (y : Vec d) {h : ℝ} (hh : 0 < h)
    (φ : WeakTestFunction (cube y (3 * h))) :
    ∃ ψ : H10Function (cube y h),
      (∀ x, ψ x = ∑ ε, faceTileParity ε * φ (reflectPoint y h ε x)) ∧
      ∀ x, ψ.grad x = ∑ ε, faceTileParity ε • (faceTileMatrix ε *ᵥ φ.grad (reflectPoint y h ε x)) := by
  obtain ⟨ψ, hcont, hval, hgrad⟩ := exists_faceTest_sum y h φ faceTileParity
  have hQ := PoincareForms.isOpen_cube y h
  have hc : IsCompact (closure (cube y h)) := by
    rw [PoincareForms.cube_eq_metric_ball y hh]
    exact Metric.isBounded_ball.isCompact_closure
  have hm := memH10_of_frontier_zero hQ hc ψ hcont fun x hx =>
    (hval x).trans (parity_test_zero_on_frontier y φ x hx)
  let ψ₀ := Ch4Infra.ofMemH10 hQ ψ hm
  exact ⟨ψ₀, hval, hgrad⟩

end IsotropicDrift.Foundations.FacesCore
