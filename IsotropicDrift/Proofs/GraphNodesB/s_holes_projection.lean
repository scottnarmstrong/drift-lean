/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GraphNodesB.s_holes_tarski
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Tarski–Seidenberg theorem: projections of semialgebraic sets

Support for the proof step `s.holes#measurability` (Section 7).  The sign vectors that a
finite family of one-variable polynomials realizes on the line are those realized at the roots of
`Π Π'`, where `Π` is the product of the nonzero members, together with the two signs at infinity.
Counting the former by Tarski queries shows that they depend semialgebraically on parameters, so
the projection of a semialgebraic set is semialgebraic.
-/

public section

open Set Polynomial MeasureTheory

namespace IsotropicDrift.GraphNodesB

variable {n : ℕ}

private theorem graphNodeB_saFun_factor {β γ : Type*} {κ : (Fin n → ℝ) → γ}
    (hκ : GraphNodeBSAFun κ) {f : (Fin n → ℝ) → β} (h : ∀ x y, κ x = κ y → f x = f y) :
    GraphNodeBSAFun f := by
  refine graphNodeB_saFun_cases hκ ?_
  rintro k ⟨y, rfl⟩
  exact ⟨fun _ => f y, graphNodeB_saFun_const _, fun x hx => h x y hx⟩

/-- Whether a parametrized polynomial vanishes, and the sign of its leading coefficient, are
semialgebraically measurable. -/
private theorem graphNodeB_saFun_zero_lead (q : (MvPolynomial (Fin n) ℝ)[X]) :
    GraphNodeBSAFun fun x => (decide (q.map (MvPolynomial.eval x) = 0),
      SignType.sign (q.map (MvPolynomial.eval x)).leadingCoeff) := by
  have hκ : GraphNodeBSAFun fun x (i : Fin (q.natDegree + 1)) =>
      SignType.sign (MvPolynomial.eval x (q.coeff i)) :=
    graphNodeB_saFun_pi fun i => graphNodeB_saFun_sign (q.coeff i)
  refine graphNodeB_saFun_factor hκ fun x y h => ?_
  have hs (i : ℕ) : SignType.sign ((q.map (MvPolynomial.eval x)).coeff i) =
      SignType.sign ((q.map (MvPolynomial.eval y)).coeff i) := by
    rw [coeff_map, coeff_map]
    by_cases hi : i < q.natDegree + 1
    · exact congrFun h ⟨i, hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), (MvPolynomial.eval x).map_zero,
        (MvPolynomial.eval y).map_zero]
  have hz (i : ℕ) : (q.map (MvPolynomial.eval x)).coeff i = 0 ↔
      (q.map (MvPolynomial.eval y)).coeff i = 0 := by
    rw [← sign_eq_zero_iff, hs, sign_eq_zero_iff]
  have h0 : q.map (MvPolynomial.eval x) = 0 ↔ q.map (MvPolynomial.eval y) = 0 := by
    simp only [Polynomial.ext_iff, coeff_zero, hz]
  have hdeg : (q.map (MvPolynomial.eval x)).natDegree =
      (q.map (MvPolynomial.eval y)).natDegree := by
    refine natDegree_eq_of_degree_eq (le_antisymm ?_ ?_)
    · refine (degree_le_iff_coeff_zero _ _).mpr fun m hm => (hz m).mpr ?_
      exact coeff_eq_zero_of_degree_lt hm
    · refine (degree_le_iff_coeff_zero _ _).mpr fun m hm => (hz m).mp ?_
      exact coeff_eq_zero_of_degree_lt hm
  refine Prod.ext (decide_eq_decide.mpr h0) ?_
  change SignType.sign (coeff _ _) = SignType.sign (coeff _ _)
  rw [hdeg]
  exact hs _

/-- A polynomial without roots on an interval has the same sign at its ends. -/
private theorem graphNodeB_sign_eq_of_noroot (q : ℝ[X]) (u v : ℝ)
    (h : ∀ w ∈ uIcc u v, q.eval w ≠ 0) :
    SignType.sign (q.eval u) = SignType.sign (q.eval v) := by
  by_contra hne
  have hu := h u left_mem_uIcc
  have hv := h v right_mem_uIcc
  have h0 : (0 : ℝ) ∈ uIcc (q.eval u) (q.eval v) := by
    rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
    · exact absurd (by rw [sign_neg hu', sign_neg hv']) hne
    · exact mem_uIcc_of_le hu'.le hv'.le
    · exact mem_uIcc_of_ge hv'.le hu'.le
    · exact absurd (by rw [sign_pos hu', sign_pos hv']) hne
  obtain ⟨w, hw, e⟩ := intermediate_value_uIcc (f := fun w => q.eval w)
    q.continuous.continuousOn h0
  exact h w hw e

private theorem graphNodeB_sign_atTop (q : ℝ[X]) (t : ℝ) (h : ∀ u, t ≤ u → q.eval u ≠ 0) :
    SignType.sign (q.eval t) = SignType.sign q.leadingCoeff := by
  have hpos (r : ℝ[X]) (hr : ∀ u, t ≤ u → r.eval u ≠ 0) (hd : 0 < r.degree)
      (hl : 0 ≤ r.leadingCoeff) : SignType.sign (r.eval t) = 1 := by
    have h1 := r.tendsto_atTop_of_leadingCoeff_nonneg hd hl
    obtain ⟨u, hu1, hu2⟩ := ((h1.eventually_gt_atTop 0).and
      (Filter.eventually_ge_atTop t)).exists
    rw [graphNodeB_sign_eq_of_noroot r t u fun w hw => hr w ?_, sign_pos hu1]
    rw [uIcc_of_le hu2] at hw
    exact hw.1
  by_cases hd : q.natDegree = 0
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hd
    rw [← hc, eval_C, leadingCoeff_C]
  have hdeg : 0 < q.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
  have hl : q.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt hdeg)
  rcases lt_or_gt_of_ne hl with hl' | hl'
  · have h1 := hpos (-q) (fun u hu => by simpa using h u hu) (by rwa [degree_neg])
      (by rw [leadingCoeff_neg]; exact neg_nonneg.mpr hl'.le)
    rw [eval_neg, Left.sign_neg] at h1
    rw [sign_neg hl', ← h1, neg_neg]
  · rw [hpos q h hdeg hl'.le, sign_pos hl']

private theorem graphNodeB_sign_atBot (q : ℝ[X]) (t : ℝ) (h : ∀ u, u ≤ t → q.eval u ≠ 0) :
    SignType.sign (q.eval t) = SignType.sign (q.comp (-X)).leadingCoeff := by
  have e (u : ℝ) : (q.comp (-X)).eval u = q.eval (-u) := by rw [eval_comp, eval_neg, eval_X]
  have h1 := graphNodeB_sign_atTop (q.comp (-X)) (-t) fun u hu => by
    rw [e]
    exact h _ (neg_le.mp hu)
  rwa [e, neg_neg] at h1

/-- Every finite set of reals is bounded above and below. -/
private theorem graphNodeB_exists_far {s : ℕ} (q : Fin s → ℝ[X]) :
    (∃ t, ∀ i, SignType.sign ((q i).eval t) = SignType.sign (q i).leadingCoeff) ∧
      ∃ t, ∀ i, SignType.sign ((q i).eval t) =
        SignType.sign ((q i).comp (-X)).leadingCoeff := by
  classical
  set Z := Finset.univ.biUnion fun i => (q i).roots.toFinset with hZ
  have hmem (i : Fin s) (h0 : q i ≠ 0) (u : ℝ) (hu : (q i).eval u = 0) : u ∈ Z :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((mem_roots h0).mpr hu)⟩
  obtain ⟨b, hb⟩ := Z.bddAbove
  obtain ⟨a, ha⟩ := Z.bddBelow
  refine ⟨⟨b + 1, fun i => ?_⟩, ⟨a - 1, fun i => ?_⟩⟩
  · by_cases h0 : q i = 0
    · simp [h0]
    refine graphNodeB_sign_atTop _ _ fun u hu he => ?_
    have h1 : u ≤ b := hb (hmem i h0 u he)
    linarith only [h1, hu]
  · by_cases h0 : q i = 0
    · simp [h0]
    refine graphNodeB_sign_atBot _ _ fun u hu he => ?_
    have h1 : a ≤ u := ha (hmem i h0 u he)
    linarith only [h1, hu]

/-- **Sampling**: the sign vectors realized on the line. -/
private theorem graphNodeB_realized_iff {s : ℕ} (q : Fin s → ℝ[X]) (I : Finset (Fin s))
    (hI : ∀ i, i ∈ I ↔ q i ≠ 0) (σ : Fin s → SignType) :
    (∃ t, ∀ i, SignType.sign ((q i).eval t) = σ i) ↔
      (∃ r ∈ ((∏ i ∈ I, q i) * derivative (∏ i ∈ I, q i)).roots.toFinset,
        ∀ i, SignType.sign ((q i).eval r) = σ i) ∨
      (∀ i, SignType.sign (q i).leadingCoeff = σ i) ∨
      (∀ i, SignType.sign ((q i).comp (-X)).leadingCoeff = σ i) := by
  classical
  set P := ∏ i ∈ I, q i with hP
  set R := P * derivative P with hR
  constructor
  swap
  · rintro (⟨r, _, h⟩ | h | h)
    · exact ⟨r, h⟩
    · obtain ⟨t, ht⟩ := (graphNodeB_exists_far q).1
      exact ⟨t, fun i => (ht i).trans (h i)⟩
    · obtain ⟨t, ht⟩ := (graphNodeB_exists_far q).2
      exact ⟨t, fun i => (ht i).trans (h i)⟩
  rintro ⟨t, ht⟩
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => (hI i).mp hi
  have hzero (i : Fin s) (hi : i ∉ I) : q i = 0 := by
    by_contra h
    exact hi ((hI i).mpr h)
  have hdvd (i : Fin s) (hi : i ∈ I) (u : ℝ) (hu : (q i).eval u = 0) : P.eval u = 0 := by
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero hi hu
  by_cases hP' : derivative P = 0
  · refine Or.inr (Or.inl fun i => ?_)
    rw [← ht i]
    by_cases hi : i ∈ I
    · have h1 : (q i).natDegree = 0 := by
        have h2 : P.natDegree = 0 := derivative_eq_zero.mp hP'
        rw [hP, natDegree_prod _ _ fun j hj => (hI j).mp hj, Finset.sum_eq_zero_iff] at h2
        exact h2 i hi
      obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h1
      rw [← hc, eval_C, leadingCoeff_C]
    · simp [hzero i hi]
  have hR0 : R ≠ 0 := mul_ne_zero hP0 hP'
  have hmem (u : ℝ) : u ∈ R.roots.toFinset ↔ R.eval u = 0 := by
    rw [Multiset.mem_toFinset, mem_roots hR0, IsRoot.def]
  have hRP (u : ℝ) (hu : P.eval u = 0) : u ∈ R.roots.toFinset := by
    rw [hmem, hR, eval_mul, hu, zero_mul]
  by_cases hRt : R.eval t = 0
  · exact Or.inl ⟨t, (hmem t).mpr hRt, ht⟩
  have hPt : P.eval t ≠ 0 := fun h => hRt (by rw [hR, eval_mul, h, zero_mul])
  set A := R.roots.toFinset.filter (· < t) with hA
  set B := R.roots.toFinset.filter (t < ·) with hB
  have hsplit (u : ℝ) (hu : u ∈ R.roots.toFinset) : u ∈ A ∨ u ∈ B := by
    rcases lt_trichotomy u t with h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hu, h⟩)
    · exact absurd ((hmem u).mp hu) (h ▸ hRt)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hu, h⟩)
  by_cases hBne : B.Nonempty
  swap
  · refine Or.inr (Or.inl fun i => ?_)
    rw [← ht i]
    by_cases hi : i ∈ I
    swap
    · simp [hzero i hi]
    refine (graphNodeB_sign_atTop _ _ fun u hu he => ?_).symm
    have h1 := hdvd i hi u he
    rcases hsplit u (hRP u h1) with h | h
    · exact absurd (Finset.mem_filter.mp h).2 (not_lt.mpr hu)
    · exact hBne ⟨u, h⟩
  by_cases hAne : A.Nonempty
  swap
  · refine Or.inr (Or.inr fun i => ?_)
    rw [← ht i]
    by_cases hi : i ∈ I
    swap
    · simp [hzero i hi]
    refine (graphNodeB_sign_atBot _ _ fun u hu he => ?_).symm
    have h1 := hdvd i hi u he
    rcases hsplit u (hRP u h1) with h | h
    · exact hAne ⟨u, h⟩
    · exact absurd (Finset.mem_filter.mp h).2 (not_lt.mpr hu)
  refine Or.inl ?_
  set a := A.max' hAne with ha
  set b := B.min' hBne with hb
  have haA := Finset.mem_filter.mp (A.max'_mem hAne)
  have hbB := Finset.mem_filter.mp (B.min'_mem hBne)
  have hat : a < t := haA.2
  have htb : t < b := hbB.2
  have hgap (u : ℝ) (h1 : a < u) (h2 : u < b) : u ∉ R.roots.toFinset := by
    intro hu
    rcases hsplit u hu with h | h
    · exact absurd (A.le_max' u h) (not_le.mpr h1)
    · exact absurd (B.min'_le u h) (not_le.mpr h2)
  have htrans (r : ℝ) (hr : r ∈ R.roots.toFinset) (hPr : P.eval r ≠ 0)
      (hbetween : ∀ w ∈ uIcc r t, w ≠ r → a < w ∧ w < b) :
      ∃ r ∈ R.roots.toFinset, ∀ i, SignType.sign ((q i).eval r) = σ i := by
    refine ⟨r, hr, fun i => ?_⟩
    rw [← ht i]
    by_cases hi : i ∈ I
    swap
    · simp [hzero i hi]
    refine graphNodeB_sign_eq_of_noroot _ _ _ fun w hw he => ?_
    have h1 := hdvd i hi w he
    by_cases hwr : w = r
    · exact hPr (hwr ▸ h1)
    obtain ⟨h2, h3⟩ := hbetween w hw hwr
    exact hgap w h2 h3 (hRP w h1)
  by_cases hPa : P.eval a = 0
  swap
  · refine htrans a haA.1 hPa fun w hw hwa => ?_
    rw [uIcc_of_le hat.le] at hw
    exact ⟨lt_of_le_of_ne hw.1 (Ne.symm hwa), hw.2.trans_lt htb⟩
  by_cases hPb : P.eval b = 0
  swap
  · refine htrans b hbB.1 hPb fun w hw hwb => ?_
    rw [uIcc_of_ge htb.le] at hw
    exact ⟨hat.trans_le hw.1, lt_of_le_of_ne hw.2 hwb⟩
  obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero (f := fun w => P.eval w) (hat.trans htb)
    P.continuous.continuousOn (by rw [hPa, hPb])
  rw [Polynomial.deriv] at hc0
  exact absurd ((hmem c).mpr (by rw [hR, eval_mul, hc0, mul_zero])) (hgap c hc.1 hc.2)

/-- The coefficients of the indicator of a sign in the powers `1, s, s²`. -/
private def graphNodeBIndicator : SignType → Fin 3 → ℚ
  | .zero => ![1, 0, -1]
  | .pos => ![0, 1 / 2, 1 / 2]
  | .neg => ![0, -(1 / 2), 1 / 2]

private theorem graphNodeB_indicator (a b : SignType) :
    ∑ e : Fin 3, graphNodeBIndicator a e * (((b : ℤ) : ℚ)) ^ (e : ℕ) =
      if b = a then 1 else 0 := by
  cases a <;> cases b <;> norm_num [graphNodeBIndicator, Fin.sum_univ_three]

/-- **Counting roots with a prescribed sign vector** by Tarski queries. -/
private theorem graphNodeB_count_signs {s : ℕ} (R : ℝ[X]) (q : Fin s → ℝ[X])
    (σ : Fin s → SignType) :
    ((R.roots.toFinset.filter fun r => ∀ i, SignType.sign ((q i).eval r) = σ i).card : ℚ) =
      ∑ e : Fin s → Fin 3, (∏ i, graphNodeBIndicator (σ i) (e i)) *
        (graphNodeBTaQ R (∏ i, q i ^ (e i : ℕ)) : ℚ) := by
  classical
  have hsign (r : ℝ) (e : Fin s → Fin 3) :
      (((SignType.sign ((∏ i, q i ^ (e i : ℕ)).eval r) : SignType) : ℤ) : ℚ) =
        ∏ i, (((SignType.sign ((q i).eval r) : SignType) : ℤ) : ℚ) ^ (e i : ℕ) := by
    let φ : ℝ →*₀ ℚ :=
      { toFun := fun x => (((SignType.sign x : SignType) : ℤ) : ℚ)
        map_zero' := by simp
        map_one' := by simp
        map_mul' := fun x y => by
          rw [sign_mul]
          cases SignType.sign x <;> cases SignType.sign y <;> norm_num }
    change φ _ = ∏ i, φ ((q i).eval r) ^ (e i : ℕ)
    rw [eval_prod, map_prod]
    simp only [eval_pow, map_pow]
  have hind (r : ℝ) : (if ∀ i, SignType.sign ((q i).eval r) = σ i then (1 : ℚ) else 0) =
      ∑ e : Fin s → Fin 3, (∏ i, graphNodeBIndicator (σ i) (e i)) *
        (((SignType.sign ((∏ i, q i ^ (e i : ℕ)).eval r) : SignType) : ℤ) : ℚ) := by
    have h1 : (if ∀ i, SignType.sign ((q i).eval r) = σ i then (1 : ℚ) else 0) =
        ∏ i, ∑ e : Fin 3, graphNodeBIndicator (σ i) e *
          (((SignType.sign ((q i).eval r) : SignType) : ℤ) : ℚ) ^ (e : ℕ) := by
      simp only [graphNodeB_indicator]
      rw [Fintype.prod_boole]
      split_ifs <;> rfl
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib, hsign]
  rw [Finset.card_filter]
  push_cast
  simp only [hind]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold graphNodeBTaQ
  push_cast
  rfl

/-- **The realized sign vectors depend semialgebraically on the parameters.** -/
theorem graphNodeB_saFun_realized {s : ℕ} (p : Fin s → (MvPolynomial (Fin n) ℝ)[X])
    (σ : Fin s → SignType) :
    {x : Fin n → ℝ | ∃ t : ℝ, ∀ i,
      SignType.sign (((p i).map (MvPolynomial.eval x)).eval t) = σ i} ∈ graphNodeBSemialg n := by
  classical
  let κ (x : Fin n → ℝ) (i : Fin s) : Bool × SignType :=
    (decide ((p i).map (MvPolynomial.eval x) = 0),
      SignType.sign ((p i).map (MvPolynomial.eval x)).leadingCoeff)
  have hκ : GraphNodeBSAFun κ := graphNodeB_saFun_pi fun i => graphNodeB_saFun_zero_lead (p i)
  let ν (x : Fin n → ℝ) (i : Fin s) : SignType :=
    SignType.sign (((p i).comp (-X)).map (MvPolynomial.eval x)).leadingCoeff
  have hν : GraphNodeBSAFun ν := graphNodeB_saFun_pi fun i =>
    graphNodeB_saFun_comp (graphNodeB_saFun_zero_lead ((p i).comp (-X))) Prod.snd
  have hmain : GraphNodeBSAFun fun x => decide (∃ t : ℝ, ∀ i,
      SignType.sign (((p i).map (MvPolynomial.eval x)).eval t) = σ i) := by
    refine graphNodeB_saFun_cases hκ fun k _ => ?_
    set I := Finset.univ.filter fun i => (k i).1 = false with hI
    set P := ∏ i ∈ I, p i with hP
    set R := P * derivative P with hR
    let τ (x : Fin n → ℝ) (e : Fin s → Fin 3) : ℤ :=
      graphNodeBTaQ (R.map (MvPolynomial.eval x))
        ((∏ i, p i ^ (e i : ℕ)).map (MvPolynomial.eval x))
    have hτ : GraphNodeBSAFun τ := graphNodeB_saFun_pi fun e => graphNodeB_saFun_taQ R _
    refine ⟨fun x => decide (0 < ∑ e : Fin s → Fin 3,
          (∏ i, graphNodeBIndicator (σ i) (e i)) * (τ x e : ℚ) ∨
        (∀ i, (k i).2 = σ i) ∨ ∀ i, ν x i = σ i), ?_, fun x hx => ?_⟩
    · exact graphNodeB_saFun_comp (graphNodeB_saFun_prod hτ hν) fun v => decide
        (0 < ∑ e : Fin s → Fin 3, (∏ i, graphNodeBIndicator (σ i) (e i)) * (v.1 e : ℚ) ∨
          (∀ i, (k i).2 = σ i) ∨ ∀ i, v.2 i = σ i)
    refine decide_eq_decide.mpr ?_
    set q : Fin s → ℝ[X] := fun i => (p i).map (MvPolynomial.eval x) with hq
    have hIq (i : Fin s) : i ∈ I ↔ q i ≠ 0 := by
      have h : (k i).1 = decide (q i = 0) := by rw [← hx]
      rw [hI, Finset.mem_filter, h]
      simp
    have hRq : R.map (MvPolynomial.eval x) =
        (∏ i ∈ I, q i) * derivative (∏ i ∈ I, q i) := by
      rw [hR, Polynomial.map_mul, ← derivative_map, hP, Polynomial.map_prod]
    have hQq (e : Fin s → Fin 3) : (∏ i, p i ^ (e i : ℕ)).map (MvPolynomial.eval x) =
        ∏ i, q i ^ (e i : ℕ) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_pow, hq]
    have hlead (i : Fin s) : SignType.sign (q i).leadingCoeff = (k i).2 := by rw [← hx]
    have hbot (i : Fin s) : SignType.sign ((q i).comp (-X)).leadingCoeff = ν x i := by
      simp only [ν, hq, Polynomial.map_comp, Polynomial.map_neg, map_X]
    rw [graphNodeB_realized_iff q I hIq σ]
    refine or_congr ?_ (or_congr (forall_congr' fun i => by rw [hlead])
      (forall_congr' fun i => by rw [hbot]))
    rw [← hRq]
    simp only [τ, hQq]
    rw [← graphNodeB_count_signs, Nat.cast_pos, Finset.card_pos, Finset.filter_nonempty_iff]
  have h := hmain.2 true
  have e : (fun x => decide (∃ t : ℝ, ∀ i,
      SignType.sign (((p i).map (MvPolynomial.eval x)).eval t) = σ i)) ⁻¹' {true} =
      {x : Fin n → ℝ | ∃ t : ℝ, ∀ i,
        SignType.sign (((p i).map (MvPolynomial.eval x)).eval t) = σ i} := by
    ext x
    simp
  rwa [e] at h

/-- A semialgebraic set is determined by the signs of finitely many polynomials. -/
theorem graphNodeB_semialg_signs {S : Set (Fin n → ℝ)} (hS : S ∈ graphNodeBSemialg n) :
    ∃ F : Finset (MvPolynomial (Fin n) ℝ), ∀ x y : Fin n → ℝ,
      (∀ P ∈ F, SignType.sign (MvPolynomial.eval x P) =
        SignType.sign (MvPolynomial.eval y P)) → (x ∈ S ↔ y ∈ S) := by
  classical
  unfold graphNodeBSemialg at hS
  induction hS using generateSetAlgebra_induction with
  | base s hs =>
    obtain ⟨P, rfl⟩ := hs
    refine ⟨{P}, fun x y h => ?_⟩
    have h1 := h P (Finset.mem_singleton_self P)
    rw [mem_ofPred_eq, mem_ofPred_eq, ← sign_eq_one_iff, h1, sign_eq_one_iff]
  | empty => exact ⟨∅, fun x y _ => Iff.rfl⟩
  | compl s _ ih =>
    obtain ⟨F, hF⟩ := ih
    exact ⟨F, fun x y h => not_congr (hF x y h)⟩
  | union s t _ _ ihs iht =>
    obtain ⟨F, hF⟩ := ihs
    obtain ⟨G, hG⟩ := iht
    exact ⟨F ∪ G, fun x y h => or_congr
      (hF x y fun P hP => h P (Finset.mem_union_left _ hP))
      (hG x y fun P hP => h P (Finset.mem_union_right _ hP))⟩

/-- **Tarski–Seidenberg**: the projection of a semialgebraic set is semialgebraic. -/
theorem graphNodeB_semialg_projection {S : Set (Fin (n + 1) → ℝ)}
    (hS : S ∈ graphNodeBSemialg (n + 1)) :
    {x : Fin n → ℝ | ∃ t : ℝ, (Fin.cons t x : Fin (n + 1) → ℝ) ∈ S} ∈ graphNodeBSemialg n := by
  classical
  obtain ⟨F, hF⟩ := graphNodeB_semialg_signs hS
  let e := F.equivFin
  let p (i : Fin F.card) : (MvPolynomial (Fin n) ℝ)[X] :=
    MvPolynomial.finSuccEquiv ℝ n (e.symm i).1
  have hp (x : Fin n → ℝ) (t : ℝ) (i : Fin F.card) :
      ((p i).map (MvPolynomial.eval x)).eval t =
        MvPolynomial.eval (Fin.cons t x : Fin (n + 1) → ℝ) (e.symm i).1 :=
    (MvPolynomial.eval_eq_eval_mv_eval' x t _).symm
  let T : Finset (Fin F.card → SignType) := Finset.univ.filter fun σ =>
    ∃ z ∈ S, ∀ i, SignType.sign (MvPolynomial.eval z (e.symm i).1) = σ i
  have h : {x : Fin n → ℝ | ∃ t : ℝ, (Fin.cons t x : Fin (n + 1) → ℝ) ∈ S} =
      ⋃ σ ∈ T, {x : Fin n → ℝ | ∃ t : ℝ, ∀ i,
        SignType.sign (((p i).map (MvPolynomial.eval x)).eval t) = σ i} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, hp]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨fun i => SignType.sign (MvPolynomial.eval (Fin.cons t x : Fin (n + 1) → ℝ)
        (e.symm i).1), ?_, t, fun _ => rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, ht, fun _ => rfl⟩
    · rintro ⟨σ, hσ, t, ht⟩
      obtain ⟨z, hz, hzσ⟩ := (Finset.mem_filter.mp hσ).2
      refine ⟨t, (hF _ z fun P hP => ?_).mpr hz⟩
      have h1 := (ht (e ⟨P, hP⟩)).trans (hzσ (e ⟨P, hP⟩)).symm
      simpa only [Equiv.symm_apply_apply] using h1
  rw [h]
  exact graphNodeB_semialg_biUnion _ fun σ _ => graphNodeB_saFun_realized p σ

end IsotropicDrift.GraphNodesB

end
