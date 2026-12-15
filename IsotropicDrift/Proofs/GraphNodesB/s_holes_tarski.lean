/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GraphNodesB.s_holes_hermite

/-!
# Tarski queries depend semialgebraically on the coefficients

Support for the proof step `s.holes#measurability` (Section 7).  For polynomials in one
variable whose coefficients are polynomials in parameters `x`, the Tarski query of the pair is a
semialgebraically measurable function of `x`: the power sums of the roots are rational in the
coefficients, and Hermite's theorem reads the query from a signature.
-/

public section

open Matrix Polynomial Finset

namespace IsotropicDrift.GraphNodesB

/-- The power sums of the complex roots of a real polynomial. -/
private noncomputable def graphNodeBPowerSum (P : ℝ[X]) (j : ℕ) : ℂ :=
  ((P.map (algebraMap ℝ ℂ)).roots.map fun α => α ^ j).sum

private theorem graphNodeB_multiset_sum_comm (s : Multiset ℂ) (t : Finset ℕ) (c : ℕ → ℂ)
    (e : ℕ → ℕ) :
    (s.map fun a => ∑ i ∈ t, c i * a ^ e i).sum =
      ∑ i ∈ t, c i * (s.map fun a => a ^ e i).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih, mul_add, sum_add_distrib]

/-- The recursion for high power sums: the roots satisfy the polynomial. -/
private theorem graphNodeB_powerSum_high {P : ℝ[X]} {m : ℕ} (j : ℕ) (hP : P.natDegree ≤ m) :
    ∑ i ∈ range (m + 1), (P.coeff i : ℂ) * graphNodeBPowerSum P (i + (j - m)) = 0 := by
  unfold graphNodeBPowerSum
  rw [← graphNodeB_multiset_sum_comm]
  refine Multiset.sum_eq_zero fun y hy => ?_
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
  have h0 : (P.map (algebraMap ℝ ℂ)).eval α = 0 := (mem_roots'.mp hα).2
  rw [eval_eq_sum_range' (n := m + 1)
    (Nat.lt_succ_of_le (natDegree_map_le.trans hP))] at h0
  calc ∑ i ∈ range (m + 1), (P.coeff i : ℂ) * α ^ (i + (j - m))
      = (∑ i ∈ range (m + 1), (P.map (algebraMap ℝ ℂ)).coeff i * α ^ i) * α ^ (j - m) := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [coeff_map, pow_add, mul_assoc]
        rfl
    _ = 0 := by rw [h0, zero_mul]

/-- The recursion for low power sums: compare coefficients in `P' = ∑_α P/(X − α)`. -/
private theorem graphNodeB_powerSum_low {P : ℝ[X]} {m j : ℕ} (hP : P.natDegree = m)
    (hj : j < m) :
    ∑ t ∈ range (j + 1), (P.coeff (m - j + t) : ℂ) * graphNodeBPowerSum P t =
      ((m - j : ℕ) : ℂ) * (P.coeff (m - j) : ℂ) := by
  classical
  set F := P.map (algebraMap ℝ ℂ) with hF
  have hdeg : F.natDegree = m := by rw [hF, natDegree_map, hP]
  have hsplit : F.Splits := IsAlgClosed.splits F
  have hder : derivative F = (F.roots.map fun α => F /ₘ (X - C α)).sum := by
    conv_lhs => rw [hsplit.eq_prod_roots]
    rw [derivative_C_mul, derivative_prod, ← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun α hα => ?_)
    have h1 : F = (X - C α) *
        (C F.leadingCoeff * ((F.roots.erase α).map fun a => X - C a).prod) := by
      conv_lhs => rw [hsplit.eq_prod_roots]
      rw [← Multiset.prod_map_erase (f := fun a => X - C a) hα]
      ring
    rw [derivative_X_sub_C, mul_one]
    conv_rhs => rw [h1]
    rw [mul_divByMonic_cancel_left _ (monic_X_sub_C α)]
  have hk := congrArg (fun p => p.coeff (m - j - 1)) hder
  have h1 : m - j - 1 + 1 = m - j := by omega
  have hL : (derivative F).coeff (m - j - 1) =
      ((m - j : ℕ) : ℂ) * (P.coeff (m - j) : ℂ) := by
    rw [coeff_derivative, h1, hF, coeff_map, mul_comm, ← Nat.cast_add_one, h1]
    rfl
  have hR : ((F.roots.map fun α => F /ₘ (X - C α)).sum).coeff (m - j - 1) =
      (F.roots.map fun α => ∑ t ∈ range (j + 1),
        (P.coeff (m - j + t) : ℂ) * α ^ t).sum := by
    rw [← lcoeff_apply, map_multiset_sum, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun α _ => ?_)
    rw [Function.comp_apply, lcoeff_apply, coeff_divByMonic_X_sub_C, h1, hdeg,
      ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
      show m + 1 - (m - j) = j + 1 by omega]
    refine sum_congr rfl fun t _ => ?_
    rw [Nat.add_sub_cancel_left, hF, coeff_map, mul_comm]
    rfl
  rw [show (derivative F).coeff (m - j - 1) = _ from hL] at hk
  rw [hk, hR, graphNodeB_multiset_sum_comm]
  rfl

variable {n : ℕ}

/-- A sequence solving a triangular recursion with leading coefficient `a` becomes polynomial
after multiplication by a power of `a`. -/
private theorem graphNodeB_triangular {G : Set (Fin n → ℝ)} (a : MvPolynomial (Fin n) ℝ)
    (p : ℕ → (Fin n → ℝ) → ℂ) (c : ℕ → MvPolynomial (Fin n) ℝ)
    (d : ℕ → ℕ → MvPolynomial (Fin n) ℝ)
    (h : ∀ j, ∀ x ∈ G, (MvPolynomial.eval x a : ℂ) * p j x =
      (MvPolynomial.eval x (c j) : ℂ) -
        ∑ t ∈ range j, (MvPolynomial.eval x (d j t) : ℂ) * p t x) (j : ℕ) :
    ∃ W : MvPolynomial (Fin n) ℝ, ∀ x ∈ G,
      (MvPolynomial.eval x a : ℂ) ^ (j + 1) * p j x = (MvPolynomial.eval x W : ℂ) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have ih' : ∀ t, ∃ W : MvPolynomial (Fin n) ℝ, t < j → ∀ x ∈ G,
        (MvPolynomial.eval x a : ℂ) ^ (t + 1) * p t x = (MvPolynomial.eval x W : ℂ) := by
      intro t
      by_cases ht : t < j
      · obtain ⟨W, hW⟩ := ih t ht
        exact ⟨W, fun _ => hW⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose W hW using ih'
    refine ⟨a ^ j * c j - ∑ t ∈ range j, d j t * a ^ (j - (t + 1)) * W t, fun x hx => ?_⟩
    have e : (MvPolynomial.eval x a : ℂ) ^ (j + 1) * p j x =
        (MvPolynomial.eval x a : ℂ) ^ j * ((MvPolynomial.eval x a : ℂ) * p j x) := by
      rw [pow_succ, mul_assoc]
    rw [e, h j x hx, mul_sub, mul_sum]
    simp only [map_sub, map_sum, map_mul, map_pow, Complex.ofReal_sub, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    have htj : t < j := mem_range.mp ht
    rw [← hW t htj x hx]
    have e2 : (MvPolynomial.eval x a : ℂ) ^ j =
        (MvPolynomial.eval x a : ℂ) ^ (j - (t + 1)) *
          (MvPolynomial.eval x a : ℂ) ^ (t + 1) := by
      rw [← pow_add, Nat.sub_add_cancel htj]
    rw [e2]
    ring

/-- The power sums of the roots are polynomial in the coefficients after multiplication by a
power of the leading coefficient. -/
private theorem graphNodeB_powerSum_poly (R : (MvPolynomial (Fin n) ℝ)[X]) (m j : ℕ) :
    ∃ W : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ,
      MvPolynomial.eval x (R.coeff m) ≠ 0 → (R.map (MvPolynomial.eval x)).natDegree ≤ m →
      (MvPolynomial.eval x (R.coeff m) : ℂ) ^ (j + 1) *
        graphNodeBPowerSum (R.map (MvPolynomial.eval x)) j = (MvPolynomial.eval x W : ℂ) := by
  let G : Set (Fin n → ℝ) := {x | MvPolynomial.eval x (R.coeff m) ≠ 0 ∧
    (R.map (MvPolynomial.eval x)).natDegree ≤ m}
  let c (j : ℕ) : MvPolynomial (Fin n) ℝ :=
    if j < m then ((m - j : ℕ) : MvPolynomial (Fin n) ℝ) * R.coeff (m - j) else 0
  let d (j t : ℕ) : MvPolynomial (Fin n) ℝ :=
    if j < m then R.coeff (m - j + t)
    else if j - m ≤ t then R.coeff (t - (j - m)) else 0
  have h := graphNodeB_triangular (G := G) (R.coeff m)
    (fun j x => graphNodeBPowerSum (R.map (MvPolynomial.eval x)) j) c d ?_ j
  · obtain ⟨W, hW⟩ := h
    exact ⟨W, fun x h1 h2 => hW x ⟨h1, h2⟩⟩
  intro j x hx
  set P := R.map (MvPolynomial.eval x) with hP
  have hco (i : ℕ) : P.coeff i = MvPolynomial.eval x (R.coeff i) := coeff_map _ _
  have hdeg : P.natDegree = m :=
    le_antisymm hx.2 (le_natDegree_of_ne_zero (by rw [hco]; exact hx.1))
  change (MvPolynomial.eval x (R.coeff m) : ℂ) * graphNodeBPowerSum P j = _
  by_cases hj : j < m
  · have h := graphNodeB_powerSum_low hdeg hj
    rw [sum_range_succ, Nat.sub_add_cancel hj.le] at h
    simp only [hco] at h
    simp only [c, d, ite_eq_left hj, map_mul, map_natCast, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    rw [← h]
    ring
  · have hmj : m ≤ j := not_lt.mp hj
    have h := graphNodeB_powerSum_high j hx.2
    rw [sum_range_succ, Nat.add_sub_cancel' hmj] at h
    simp only [← hP, hco] at h
    simp only [c, d, ite_eq_right hj, map_zero, Complex.ofReal_zero, zero_sub]
    have hs : ∑ t ∈ range j, (MvPolynomial.eval x
          (if j - m ≤ t then R.coeff (t - (j - m)) else 0) : ℂ) * graphNodeBPowerSum P t =
        ∑ i ∈ range m, (MvPolynomial.eval x (R.coeff i) : ℂ) *
          graphNodeBPowerSum P (i + (j - m)) := by
      conv_lhs => rw [show range j = range ((j - m) + m) by rw [Nat.sub_add_cancel hmj]]
      rw [sum_range_add]
      have h0 : ∑ t ∈ range (j - m), (MvPolynomial.eval x
          (if j - m ≤ t then R.coeff (t - (j - m)) else 0) : ℂ) *
            graphNodeBPowerSum P t = 0 := by
        refine sum_eq_zero fun t ht => ?_
        rw [ite_eq_right (not_le.mpr (mem_range.mp ht)), map_zero, Complex.ofReal_zero,
          zero_mul]
      rw [h0, zero_add]
      refine sum_congr rfl fun i _ => ?_
      rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, add_comm (j - m)]
    rw [hs]
    linear_combination h

/-- The Hermite signature is semialgebraically measurable where the leading coefficient does not
vanish. -/
private theorem graphNodeB_saFun_taQ_lead (R Q : (MvPolynomial (Fin n) ℝ)[X]) (m : ℕ) :
    ∃ g : (Fin n → ℝ) → ℤ, GraphNodeBSAFun g ∧ ∀ x : Fin n → ℝ,
      MvPolynomial.eval x (R.coeff m) ≠ 0 → (R.map (MvPolynomial.eval x)).natDegree ≤ m →
      graphNodeBTaQ (R.map (MvPolynomial.eval x)) (Q.map (MvPolynomial.eval x)) = g x := by
  classical
  set a := R.coeff m with ha
  set N := Q.natDegree + 1 with hN
  set D := 2 * (N + 2 * m + 1) with hD
  choose V hV using graphNodeB_powerSum_poly R m
  let w (s : ℕ) : MvPolynomial (Fin n) ℝ :=
    ∑ i ∈ range N, Q.coeff i * a ^ (D - (i + s + 1)) * V (i + s)
  let W : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ) :=
    Matrix.of fun j k => w (j.val + k.val)
  have hW : Wᵀ = W := by
    ext1 j k
    simp only [W, transpose_apply, of_apply, add_comm k.val]
  have hW' : (-W)ᵀ = -W := by rw [transpose_neg, hW]
  refine ⟨fun x => (graphNodeBPosIndex (W.map (MvPolynomial.eval x)) : ℤ) -
    graphNodeBPosIndex ((-W).map (MvPolynomial.eval x)), ?_, fun x hax hdeg => ?_⟩
  · exact graphNodeB_saFun_comp (graphNodeB_saFun_prod (graphNodeB_saFun_posIndex m W hW)
      (graphNodeB_saFun_posIndex m (-W) hW')) fun v => (v.1 : ℤ) - v.2
  set P := R.map (MvPolynomial.eval x) with hP
  set q := Q.map (MvPolynomial.eval x) with hq
  have hP0 : P ≠ 0 := fun h => hax (by
    have h1 : P.coeff m = MvPolynomial.eval x a := coeff_map _ _
    rw [← h1, h, coeff_zero])
  set t : ℝ := MvPolynomial.eval x a ^ D with ht
  have htpos : 0 < t := by
    rw [ht, hD, pow_mul]
    exact pow_pos (by positivity) _
  have hentry : W.map (MvPolynomial.eval x) = t • graphNodeBHermite m P q := by
    ext j k
    set s := j.val + k.val with hs
    have hsm : s + 2 ≤ 2 * m := by omega
    have hqN : q.natDegree < N := Nat.lt_succ_of_le natDegree_map_le
    have hsum : ((P.map (algebraMap ℝ ℂ)).roots.map fun α => aeval α q * α ^ s).sum =
        ∑ i ∈ range N, (q.coeff i : ℂ) * graphNodeBPowerSum P (i + s) := by
      unfold graphNodeBPowerSum
      rw [← graphNodeB_multiset_sum_comm]
      refine congrArg _ (Multiset.map_congr rfl fun α _ => ?_)
      rw [aeval_eq_sum_range' hqN, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Complex.real_smul, pow_add α i s, mul_assoc]
    have hcomplex : (MvPolynomial.eval x (w s) : ℂ) =
        (t : ℂ) * ((P.map (algebraMap ℝ ℂ)).roots.map fun α => aeval α q * α ^ s).sum := by
      rw [hsum, mul_sum]
      simp only [w, map_sum, map_mul, map_pow, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_pow]
      refine sum_congr rfl fun i hi => ?_
      have hiN : i < N := mem_range.mp hi
      have hqc : q.coeff i = MvPolynomial.eval x (Q.coeff i) := coeff_map _ _
      rw [← hV (i + s) x hax hdeg, hqc, ht]
      push_cast
      have e : (MvPolynomial.eval x a : ℂ) ^ D =
          (MvPolynomial.eval x a : ℂ) ^ (D - (i + s + 1)) *
            (MvPolynomial.eval x a : ℂ) ^ (i + s + 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [e]
      ring
    have h := congrArg Complex.re hcomplex
    rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h
    exact h
  have hneg : (-W).map (MvPolynomial.eval x) = t • -graphNodeBHermite m P q := by
    have h : (-W).map (MvPolynomial.eval x) = -(W.map (MvPolynomial.eval x)) := by
      ext j k
      simp
    rw [h, hentry, smul_neg]
  change graphNodeBTaQ P q = (graphNodeBPosIndex (W.map (MvPolynomial.eval x)) : ℤ) -
    graphNodeBPosIndex ((-W).map (MvPolynomial.eval x))
  rw [hentry, hneg, graphNodeB_posIndex_smul _ htpos, graphNodeB_posIndex_smul _ htpos,
    graphNodeB_hermite q hP0 hdeg]

/-- **Tarski queries are semialgebraically measurable in the coefficients.** -/
theorem graphNodeB_saFun_taQ (R Q : (MvPolynomial (Fin n) ℝ)[X]) :
    GraphNodeBSAFun fun x =>
      graphNodeBTaQ (R.map (MvPolynomial.eval x)) (Q.map (MvPolynomial.eval x)) := by
  classical
  let κ (x : Fin n → ℝ) (i : Fin (R.natDegree + 1)) : Bool :=
    decide (MvPolynomial.eval x (R.coeff i) = 0)
  have hκ : GraphNodeBSAFun κ :=
    graphNodeB_saFun_pi fun i => graphNodeB_saFun_isZero (R.coeff i)
  refine graphNodeB_saFun_cases hκ fun k _ => ?_
  by_cases hk : ∃ i, k i = false
  · set I := univ.filter fun i => k i = false with hI
    have hIne : I.Nonempty := by
      obtain ⟨i, hi⟩ := hk
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    set M := I.max' hIne with hM
    have hkM : k M = false := (mem_filter.mp (I.max'_mem hIne)).2
    obtain ⟨g, hg, he⟩ := graphNodeB_saFun_taQ_lead R Q M.val
    refine ⟨g, hg, fun x hx => he x ?_ ?_⟩
    · intro h0
      have h1 : κ x M = false := by rw [hx]; exact hkM
      simp [κ, h0] at h1
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      rw [coeff_map]
      by_cases hiR : i < R.natDegree + 1
      · have hki : k ⟨i, hiR⟩ = true := by
          rcases Bool.eq_false_or_eq_true (k ⟨i, hiR⟩) with h | h
          · exact h
          · have h1 : (⟨i, hiR⟩ : Fin _) ≤ M :=
              I.le_max' _ (mem_filter.mpr ⟨mem_univ _, h⟩)
            exact absurd (Fin.le_def.mp h1) (not_le.mpr hi)
        have h1 : κ x ⟨i, hiR⟩ = true := by rw [hx]; exact hki
        simpa [κ] using h1
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · refine ⟨fun _ => 0, graphNodeB_saFun_const 0, fun x hx => ?_⟩
    have h0 : R.map (MvPolynomial.eval x) = 0 := by
      ext i
      rw [coeff_map, coeff_zero]
      by_cases hiR : i < R.natDegree + 1
      · have hki : k ⟨i, hiR⟩ = true := by
          rcases Bool.eq_false_or_eq_true (k ⟨i, hiR⟩) with h | h
          · exact h
          · exact absurd ⟨_, h⟩ hk
        have h1 : κ x ⟨i, hiR⟩ = true := by rw [hx]; exact hki
        simpa [κ] using h1
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    simp [h0, graphNodeBTaQ]

end IsotropicDrift.GraphNodesB

end
