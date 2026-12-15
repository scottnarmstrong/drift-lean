/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GraphNodesB.s_holes_signature
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange

/-!
# Hermite's theorem on root counting

Support for the proof step `s.holes#measurability` (Section 7).  For a nonzero real
polynomial `R` and a real polynomial `Q`, the signature of the Hankel matrix
`H_{jk} = ∑_{R(α) = 0} Q(α) α^{j+k}` (complex roots with multiplicity) equals the sum of the
signs of `Q` over the distinct real roots of `R`.
-/

public section

open Matrix Polynomial Complex
open scoped ComplexConjugate

namespace IsotropicDrift.GraphNodesB

/-- The Hermite form of the pair `(R, Q)`, of size `m`. -/
@[expose] noncomputable def graphNodeBHermite (m : ℕ) (R Q : ℝ[X]) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k =>
    (((R.map (algebraMap ℝ ℂ)).roots.map fun α => aeval α Q * α ^ (j.val + k.val)).sum).re

/-- The Tarski query: the sum of the signs of `Q` over the distinct real roots of `R`. -/
@[expose] noncomputable def graphNodeBTaQ (R Q : ℝ[X]) : ℤ :=
  ∑ r ∈ R.roots.toFinset, (SignType.sign (Q.eval r) : ℤ)

private theorem graphNodeB_aeval_conj (Q : ℝ[X]) (α : ℂ) :
    aeval (conj α) Q = conj (aeval α Q) :=
  aeval_algHom_apply Complex.conjAe.toAlgHom α Q

private theorem graphNodeB_count_conj (R : ℝ[X]) (α : ℂ) :
    (R.map (algebraMap ℝ ℂ)).roots.count (conj α) =
      (R.map (algebraMap ℝ ℂ)).roots.count α := by
  set P := R.map (algebraMap ℝ ℂ) with hP
  have h1 : P.map (starRingEnd ℂ) = P := by
    rw [hP, Polynomial.map_map]
    congr 1
    ext r
    simp
  have h2 : P.roots.map (starRingEnd ℂ) = P.roots := by
    have h := roots_map_of_injective_of_card_eq_natDegree (p := P)
      (f := starRingEnd ℂ) (starRingEnd ℂ).injective
      (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
    rwa [h1] at h
  conv_lhs => rw [← h2]
  exact Multiset.count_map_eq_count' _ _ (starRingEnd ℂ).injective α

/-- A sum over a conjugation-invariant finite set of a conjugation-equivariant function splits
into its real points and twice the real parts over the upper half plane. -/
private theorem graphNodeB_sum_conj_split (S : Finset ℂ) (hS : ∀ α ∈ S, conj α ∈ S)
    (g : ℂ → ℂ) (hg : ∀ α, g (conj α) = conj (g α)) :
    (∑ α ∈ S, g α).re = ∑ α ∈ S.filter (fun α => α.im = 0), (g α).re +
      ∑ α ∈ S.filter (fun α => 0 < α.im), 2 * (g α).re := by
  have h1 : ∑ α ∈ S.filter (fun α => α.im < 0), (g α).re =
      ∑ α ∈ S.filter (fun α => 0 < α.im), (g α).re := by
    refine Finset.sum_bij' (fun α _ => conj α) (fun α _ => conj α) ?_ ?_ ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_filter] at hα ⊢
      exact ⟨hS α hα.1, by simpa using hα.2⟩
    · intro α hα
      rw [Finset.mem_filter] at hα ⊢
      exact ⟨hS α hα.1, by simpa using hα.2⟩
    · intro α _
      exact Complex.conj_conj α
    · intro α _
      exact Complex.conj_conj α
    · intro α _
      rw [hg, Complex.conj_re]
  have h2 : S.filter (fun α => ¬α.im = 0) =
      S.filter (fun α => α.im < 0) ∪ S.filter (fun α => 0 < α.im) := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr fun α _ => ne_iff_lt_or_gt
  have h3 : Disjoint (S.filter (fun α => α.im < 0)) (S.filter (fun α => 0 < α.im)) :=
    Finset.disjoint_filter.mpr fun α _ h => not_lt.mpr h.le
  rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not S (fun α => α.im = 0), h2,
    Finset.sum_union h3, h1, ← Finset.mul_sum, two_mul]

/-- Real-coefficient interpolation at a conjugation-invariant set of nodes. -/
private theorem graphNodeB_real_interpolate {m : ℕ} (S : Finset ℂ)
    (hS : ∀ α ∈ S, conj α ∈ S) (hm : S.card ≤ m) (v : ℂ → ℂ)
    (hv : ∀ α ∈ S, v (conj α) = conj (v α)) :
    ∃ c : Fin m → ℝ, ∀ α ∈ S, ∑ j, (c j : ℂ) * α ^ (j : ℕ) = v α := by
  classical
  set p : ℂ[X] := Lagrange.interpolate S id v with hp
  have hdeg : p.degree < S.card :=
    Lagrange.degree_interpolate_lt v Function.injective_id.injOn
  have heval (α : ℂ) (hα : α ∈ S) : p.eval α = v α :=
    Lagrange.eval_interpolate_at_node v Function.injective_id.injOn hα
  have hconj : p.map (starRingEnd ℂ) = p := by
    refine eq_of_degrees_lt_of_eval_index_eq (v := id) S Function.injective_id.injOn
      (lt_of_le_of_lt degree_map_le hdeg) hdeg fun α hα => ?_
    have h1 : (p.map (starRingEnd ℂ)).eval α = conj (p.eval (conj α)) := by
      conv_lhs => rw [← Complex.conj_conj α]
      exact eval_map_apply _ _
    rw [id_eq, h1, heval _ (hS α hα), hv α hα, Complex.conj_conj, heval α hα]
  have hreal (j : ℕ) : ((p.coeff j).re : ℂ) = p.coeff j := by
    refine Complex.conj_eq_iff_re.mp ?_
    conv_rhs => rw [← hconj]
    rw [coeff_map]
  refine ⟨fun j => (p.coeff j).re, fun α hα => ?_⟩
  have hdm : p.degree < m := lt_of_lt_of_le hdeg (Nat.cast_le.mpr hm)
  rw [← heval α hα]
  simp only [hreal]
  by_cases h0 : p = 0
  · simp [h0]
  · rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).mpr hdm),
      Fin.sum_univ_eq_sum_range fun j => p.coeff j * α ^ j]

/-- **Hermite's theorem.** -/
theorem graphNodeB_hermite {m : ℕ} {R : ℝ[X]} (Q : ℝ[X]) (hR : R ≠ 0)
    (hm : R.natDegree ≤ m) :
    (graphNodeBPosIndex (graphNodeBHermite m R Q) : ℤ) -
      graphNodeBPosIndex (-graphNodeBHermite m R Q) = graphNodeBTaQ R Q := by
  classical
  set P := R.map (algebraMap ℝ ℂ) with hP
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hR
  set S := P.roots.toFinset with hSdef
  set μ : ℂ → ℕ := fun α => P.roots.count α with hμ
  have hSc (α : ℂ) (hα : α ∈ S) : conj α ∈ S := by
    rw [hSdef, Multiset.mem_toFinset, ← Multiset.count_pos] at hα ⊢
    rwa [graphNodeB_count_conj]
  have hμ0 (α : ℂ) (hα : α ∈ S) : 0 < μ α :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hα)
  have hSm : S.card ≤ m :=
    (Multiset.toFinset_card_le _).trans ((card_roots' P).trans
      ((natDegree_map_le).trans hm))
  set S0 := S.filter (fun α => α.im = 0 ∧ aeval α Q ≠ 0) with hS0
  set S1 := S.filter (fun α => 0 < α.im ∧ aeval α Q ≠ 0) with hS1
  have hsq (α : ℂ) : ∃ s : ℂ, s ^ 2 = (μ α : ℂ) * aeval α Q :=
    IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose s hs using hsq
  have hs0 (α : ℂ) (hα : α ∈ S1) : s α ≠ 0 := by
    intro h
    have h1 := hs α
    rw [h, zero_pow two_ne_zero] at h1
    rw [hS1, Finset.mem_filter] at hα
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr (hμ0 α hα.1).ne') hα.2.2) h1.symm
  have hQreal (α : ℂ) (hα : α.im = 0) : (aeval α Q).im = 0 := by
    have h : conj α = α := Complex.conj_eq_iff_im.mpr hα
    refine Complex.conj_eq_iff_im.mp ?_
    rw [← graphNodeB_aeval_conj, h]
  let f (c : Fin m → ℝ) (α : ℂ) : ℂ := ∑ j, (c j : ℂ) * α ^ (j : ℕ)
  have hfconj (c : Fin m → ℝ) (α : ℂ) : f c (conj α) = conj (f c α) := by
    simp [f, map_sum]
  have hfreal (c : Fin m → ℝ) (α : ℂ) (hα : α.im = 0) : (f c α).im = 0 := by
    have h : conj α = α := Complex.conj_eq_iff_im.mpr hα
    refine Complex.conj_eq_iff_im.mp ?_
    rw [← hfconj, h]
  let w : S0 ⊕ (S1 × Bool) → ℝ := Sum.elim
    (fun r => μ r.1 * (aeval r.1 Q).re) (fun a => if a.2 then 2 else -2)
  let L : (Fin m → ℝ) →ₗ[ℝ] (S0 ⊕ (S1 × Bool) → ℝ) :=
    { toFun := fun c => Sum.elim (fun r => (f c r.1).re)
        (fun a => if a.2 then (s a.1.1 * f c a.1.1).re else (s a.1.1 * f c a.1.1).im)
      map_add' := fun c c' => by
        have h (α : ℂ) : f (c + c') α = f c α + f c' α := by
          simp [f, add_mul, Finset.sum_add_distrib]
        funext j
        rcases j with r | ⟨a, b⟩
        · simp [h]
        · cases b <;> simp [h, mul_add]
      map_smul' := fun t c => by
        have h (α : ℂ) : f (t • c) α = (t : ℂ) * f c α := by
          simp [f, Finset.mul_sum, mul_assoc]
        funext j
        rcases j with r | ⟨a, b⟩
        · simp [h]
        · cases b <;>
          · simp [h, Complex.mul_re, Complex.mul_im]
            ring }
  have hform (c : Fin m → ℝ) : c ⬝ᵥ (graphNodeBHermite m R Q *ᵥ c) =
      ∑ j, w j * L c j ^ 2 := by
    set g : ℂ → ℂ := fun α => (μ α : ℂ) * (aeval α Q * f c α ^ 2) with hg
    have h1 : c ⬝ᵥ (graphNodeBHermite m R Q *ᵥ c) = (∑ α ∈ S, g α).re := by
      have h2 : ∑ α ∈ S, g α = ∑ j : Fin m, ∑ k : Fin m,
          (c j : ℂ) * ((c k : ℂ) *
            (P.roots.map fun α => aeval α Q * α ^ (j.val + k.val)).sum) := by
        have h3 (j k : Fin m) :
            (P.roots.map fun α => aeval α Q * α ^ (j.val + k.val)).sum =
              ∑ α ∈ S, (μ α : ℂ) * (aeval α Q * α ^ (j.val + k.val)) := by
          rw [Finset.sum_multiset_map_count]
          simp only [nsmul_eq_mul]
          rfl
        have h4 (α : ℂ) : g α = ∑ j : Fin m, ∑ k : Fin m,
            (c j : ℂ) * ((c k : ℂ) * ((μ α : ℂ) * (aeval α Q * α ^ (j.val + k.val)))) := by
          have hf2 : f c α ^ 2 = ∑ j : Fin m, ∑ k : Fin m,
              ((c j : ℂ) * α ^ (j : ℕ)) * ((c k : ℂ) * α ^ (k : ℕ)) := by
            rw [sq, Finset.sum_mul_sum]
          simp only [hg]
          rw [hf2]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          ring
        simp only [h3, h4, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [h2, Complex.re_sum]
      unfold dotProduct mulVec dotProduct
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      change c j * (((P.roots.map fun α => aeval α Q * α ^ (j.val + k.val)).sum).re * c k) = _
      ring
    have hgc (α : ℂ) : g (conj α) = conj (g α) := by
      have h : μ (conj α) = μ α := graphNodeB_count_conj R α
      simp only [hg, h, graphNodeB_aeval_conj, hfconj, map_mul, map_pow, map_natCast]
    rw [h1, graphNodeB_sum_conj_split S hSc g hgc, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    congr 1
    · have h2 : ∑ α ∈ S.filter (fun α => α.im = 0), (g α).re = ∑ α ∈ S0, (g α).re := by
        symm
        refine Finset.sum_subset (fun α hα => ?_) fun α hα hn => ?_
        · rw [hS0, Finset.mem_filter] at hα
          exact Finset.mem_filter.mpr ⟨hα.1, hα.2.1⟩
        · rw [Finset.mem_filter] at hα
          have h0 : aeval α Q = 0 := by
            by_contra h
            exact hn (Finset.mem_filter.mpr ⟨hα.1, hα.2, h⟩)
          simp [hg, h0]
      rw [h2, ← Finset.sum_coe_sort S0]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr := (Finset.mem_filter.mp r.2).2.1
      have e1 : f c r.1 = ((f c r.1).re : ℂ) :=
        Complex.ext rfl (by simp [hfreal c r.1 hr])
      have e2 : aeval r.1 Q = ((aeval r.1 Q).re : ℂ) :=
        Complex.ext rfl (by simp [hQreal r.1 hr])
      change (g r.1).re = μ r.1 * (aeval r.1 Q).re * (f c r.1).re ^ 2
      have e3 : g r.1 = ((μ r.1 * (aeval r.1 Q).re * (f c r.1).re ^ 2 : ℝ) : ℂ) := by
        simp only [hg]
        conv_lhs => rw [e1, e2]
        push_cast
        ring
      rw [e3, Complex.ofReal_re]
    · have h2 : ∑ α ∈ S.filter (fun α => 0 < α.im), 2 * (g α).re =
          ∑ α ∈ S1, 2 * (g α).re := by
        symm
        refine Finset.sum_subset (fun α hα => ?_) fun α hα hn => ?_
        · rw [hS1, Finset.mem_filter] at hα
          exact Finset.mem_filter.mpr ⟨hα.1, hα.2.1⟩
        · rw [Finset.mem_filter] at hα
          have h0 : aeval α Q = 0 := by
            by_contra h
            exact hn (Finset.mem_filter.mpr ⟨hα.1, hα.2, h⟩)
          simp [hg, h0]
      rw [h2, ← Finset.sum_coe_sort S1]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e : g a.1 = (s a.1 * f c a.1) ^ 2 := by
        simp only [hg]
        rw [mul_pow, hs, mul_assoc]
      rw [Fintype.sum_bool]
      change 2 * (g a.1).re =
        2 * (s a.1 * f c a.1).re ^ 2 + -2 * (s a.1 * f c a.1).im ^ 2
      rw [e, sq (s a.1 * f c a.1), Complex.mul_re]
      ring
  have hsurj : Function.Surjective L := by
    intro t
    let u (α : ℂ) : ℂ :=
      if h : α ∈ S0 then (t (Sum.inl ⟨α, h⟩) : ℂ)
      else if h : α ∈ S1 then
        ((t (Sum.inr (⟨α, h⟩, true)) : ℂ) + t (Sum.inr (⟨α, h⟩, false)) * I) / s α
      else 0
    let v (α : ℂ) : ℂ := if α.im < 0 then conj (u (conj α)) else u α
    have hv (α : ℂ) (_ : α ∈ S) : v (conj α) = conj (v α) := by
      rcases lt_trichotomy α.im 0 with h | h | h
      · have h1 : ¬(conj α).im < 0 := by simpa using h.le
        simp only [v, ite_eq_left h, ite_eq_right h1, Complex.conj_conj]
      · have h1 : conj α = α := Complex.conj_eq_iff_im.mpr h
        have h2 : ¬α.im < 0 := by simp [h]
        have h3 : conj (u α) = u α := by
          by_cases h4 : α ∈ S0
          · simp [u, h4]
          · have h5 : α ∉ S1 := fun h5 => by
              have h6 := (Finset.mem_filter.mp h5).2.1
              rw [h] at h6
              exact lt_irrefl _ h6
            simp [u, h4, h5]
        rw [h1]
        simp only [v, ite_eq_right h2, h3]
      · have h1 : (conj α).im < 0 := by simpa using h
        have h2 : ¬α.im < 0 := not_lt.mpr h.le
        simp only [v, ite_eq_left h1, ite_eq_right h2, Complex.conj_conj]
    obtain ⟨c, hc⟩ := graphNodeB_real_interpolate S hSc hSm v hv
    refine ⟨c, funext fun j => ?_⟩
    rcases j with r | ⟨a, b⟩
    · have hr := Finset.mem_filter.mp r.2
      have h : f c r.1 = t (Sum.inl r) := by
        have h1 : ¬r.1.im < 0 := by simp [hr.2.1]
        have h2 : v r.1 = t (Sum.inl r) := by
          simp only [v, ite_eq_right h1, u, dite_eq_left r.2]
        exact (hc _ hr.1).trans h2
      change (f c r.1).re = t (Sum.inl r)
      rw [h, Complex.ofReal_re]
    · have ha := Finset.mem_filter.mp a.2
      have h : s a.1 * f c a.1 =
          (t (Sum.inr (a, true)) : ℂ) + t (Sum.inr (a, false)) * I := by
        have h1 : ¬a.1.im < 0 := not_lt.mpr ha.2.1.le
        have h2 : a.1 ∉ S0 := fun h2 => by
          have h3 := (Finset.mem_filter.mp h2).2.1
          exact ha.2.1.ne' h3
        have h4 : v a.1 =
            ((t (Sum.inr (a, true)) : ℂ) + t (Sum.inr (a, false)) * I) / s a.1 := by
          simp only [v, ite_eq_right h1, u, dite_eq_right h2, dite_eq_left a.2]
        rw [show f c a.1 = v a.1 from hc _ ha.1, h4, mul_div_cancel₀ _ (hs0 _ a.2)]
      cases b
      · change (s a.1 * f c a.1).im = t (Sum.inr (a, false))
        rw [h]
        simp
      · change (s a.1 * f c a.1).re = t (Sum.inr (a, true))
        rw [h]
        simp
  have hrep : GraphNodeBRep (graphNodeBHermite m R Q) w L := ⟨hsurj, hform⟩
  have hrep' : GraphNodeBRep (-graphNodeBHermite m R Q) (-w) L := by
    refine ⟨hsurj, fun c => ?_⟩
    rw [neg_mulVec, dotProduct_neg, hform, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.neg_apply, neg_mul]
  rw [graphNodeB_posIndex_of_rep hrep, graphNodeB_posIndex_of_rep hrep',
    Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hpair : ∑ a : S1 × Bool, (if 0 < w (Sum.inr a) then 1 else 0) =
      ∑ a : S1 × Bool, (if 0 < (-w) (Sum.inr a) then 1 else 0) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]
    norm_num [w]
  rw [hpair]
  push_cast
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  have hterm (r : S0) :
      ((if 0 < w (Sum.inl r) then (1 : ℤ) else 0) -
        if 0 < (-w) (Sum.inl r) then 1 else 0) =
      (SignType.sign (Q.eval r.1.re) : ℤ) := by
    have hr := Finset.mem_filter.mp r.2
    have e : r.1 = (r.1.re : ℂ) := Complex.ext rfl (by simp [hr.2.1])
    have e2 : (aeval r.1 Q).re = Q.eval r.1.re := by
      conv_lhs => rw [e]
      rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, Complex.coe_algebraMap,
        Complex.ofReal_re, coe_aeval_eq_eval]
    have hμpos : (0 : ℝ) < μ r.1 := Nat.cast_pos.mpr (hμ0 _ hr.1)
    have h1 : (0 < w (Sum.inl r)) ↔ 0 < Q.eval r.1.re := by
      change 0 < μ r.1 * (aeval r.1 Q).re ↔ _
      rw [e2, mul_pos_iff_of_pos_left hμpos]
    have h2 : (0 < (-w) (Sum.inl r)) ↔ Q.eval r.1.re < 0 := by
      change 0 < -(μ r.1 * (aeval r.1 Q).re) ↔ _
      rw [e2, neg_pos, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hμpos, neg_pos]
    simp only [h1, h2]
    rcases lt_trichotomy (Q.eval r.1.re) 0 with h | h | h
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, sign_neg h]
      rfl
    · simp [h]
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), sign_pos h]
      rfl
  rw [Finset.sum_congr rfl fun r _ => hterm r]
  unfold graphNodeBTaQ
  rw [← Finset.sum_filter_of_ne (s := R.roots.toFinset) (p := fun r => Q.eval r ≠ 0)
    (fun r _ h h0 => h (by rw [h0, sign_zero]; rfl))]
  have haeval (r : ℝ) : aeval (r : ℂ) Q = ((Q.eval r : ℝ) : ℂ) := by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have hroot (r : ℝ) : (r : ℂ) ∈ S ↔ r ∈ R.roots.toFinset := by
    rw [hSdef, Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots hP0, mem_roots hR,
      IsRoot.def, IsRoot.def, hP, ← Complex.coe_algebraMap, eval_map_apply,
      Complex.coe_algebraMap, Complex.ofReal_eq_zero]
  refine Finset.sum_bij' (fun r _ => r.1.re)
    (fun r hr => (⟨(r : ℂ), ?_⟩ : S0)) ?_ (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rw [Finset.mem_filter] at hr
    refine Finset.mem_filter.mpr ⟨(hroot r).mpr hr.1, Complex.ofReal_im r, ?_⟩
    rw [haeval]
    exact Complex.ofReal_ne_zero.mpr hr.2
  · intro r _
    have hr := Finset.mem_filter.mp r.2
    have e : (r.1.re : ℂ) = r.1 := Complex.ext rfl (by simp [hr.2.1])
    refine Finset.mem_filter.mpr ⟨(hroot _).mp (by rw [e]; exact hr.1), fun h => hr.2.2 ?_⟩
    rw [← e, haeval, h, Complex.ofReal_zero]
  · intro r _
    have hr := Finset.mem_filter.mp r.2
    exact Subtype.ext (Complex.ext rfl (by simp [hr.2.1]))
  · intro r _
    exact Complex.ofReal_re r
  · intro r _
    rfl

end IsotropicDrift.GraphNodesB

end
