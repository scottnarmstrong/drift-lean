/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.Multiplicative
import IsotropicDrift.Foundations.UnitCore.TraceAnchor

/-!
# Part (i) from the annular Harnack bounds

Convert the logarithmic oscillation bound of multiplicative truncation into
the pointwise bounds of Section 13. The trace anchors the
oscillation at zero and each core contributes at most one shell logarithm.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open Truncation

variable {d : ℕ} {U : Set (Vec d)}

private theorem volume_boundaryLogInterval_le {u : Vec d → ℝ} {H : Set (Vec d)} {S : ℝ}
    (hH : IsCompact H) (hu : ContinuousOn u H) (hS : 1 ≤ S)
    (hpos : ∀ x ∈ frontier H, 0 < u x)
    (hratio : ∀ x ∈ frontier H, ∀ y ∈ frontier H, u x ≤ S * u y) :
    volume (boundaryLogInterval u H) ≤ ENNReal.ofReal (Real.log S) := by
  by_cases h : (frontier H).Nonempty
  · have hsub : frontier H ⊆ H := by
      intro x hx
      have hc := frontier_subset_closure hx
      rwa [hH.isClosed.closure_eq] at hc
    have hlog : ContinuousOn (Real.log ∘ u) (frontier H) :=
      Real.continuousOn_log.comp (hu.mono hsub) fun x hx => (hpos x hx).ne'
    obtain ⟨x, hx, y, hy, _, _, he⟩ := exists_boundaryLogInterval_endpoints
      (hH.of_isClosed_subset isClosed_frontier hsub) h hlog
    have hlogle := Real.log_le_log (hpos y hy) (hratio y hy x hx)
    rw [Real.log_mul (zero_lt_one.trans_le hS).ne' (hpos x hx).ne'] at hlogle
    rw [he, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hlogle])
  · rw [boundaryLogInterval, ite_eq_right h, measure_empty]
    exact bot_le

private theorem volume_unit_and_shells_le {m : ℕ} {H : Fin m → Set (Vec d)} {u : Vec d → ℝ}
    {S : ℝ} (hS : 1 ≤ S)
    (hH : ∀ j, IsCompact (H j)) (hu : ∀ j, ContinuousOn u (H j))
    (hpos : ∀ j, ∀ x ∈ frontier (H j), 0 < u x)
    (hratio : ∀ j, ∀ x ∈ frontier (H j), ∀ y ∈ frontier (H j), u x ≤ S * u y) :
    (volume ({0} ∪ ⋃ j, boundaryLogInterval u (H j))).toReal ≤ m * Real.log S := by
  have h : volume ({0} ∪ ⋃ j, boundaryLogInterval u (H j)) ≤
      ENNReal.ofReal ((m : ℝ) * Real.log S) := by
    calc
      _ ≤ volume ({0} : Set ℝ) + volume (⋃ j, boundaryLogInterval u (H j)) := measure_union_le _ _
      _ ≤ ∑ j, ENNReal.ofReal (Real.log S) := by
        rw [measure_singleton, zero_add]
        refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype]
        exact Finset.sum_le_sum fun j _ => volume_boundaryLogInterval_le
          (hH j) (hu j) hS (hpos j) (hratio j)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hS)))

private theorem abs_log_le_of_exterior_oscillation (hd : 3 ≤ d) {K : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ∞) (hvol : volume U ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U) (u : H1Function U)
    (htrace : MemH10 U (fun x => u x - 1))
    (hrange : ∃ l k : ℝ, 0 < l ∧ ∀ x ∈ U, l ≤ u x ∧ u x ≤ k) {X : ℝ}
    (hosc : sSup ((Real.log ∘ u.toFun) '' (U \ K)) -
      sInf ((Real.log ∘ u.toFun) '' (U \ K)) ≤ X) :
    ∀ x ∈ U \ K, |Real.log (u x)| ≤ X := by
  obtain ⟨l, k, hl, hbounds⟩ := hrange
  let f := Real.log ∘ u.toFun
  let V := f '' (U \ K)
  have hlo : BddBelow V := ⟨Real.log l, by
    rintro _ ⟨y, hy, rfl⟩
    exact Real.log_le_log hl (hbounds y hy.1).1⟩
  have hup : BddAbove V := ⟨Real.log k, by
    rintro _ ⟨y, hy, rfl⟩
    exact Real.log_le_log (hl.trans_le (hbounds y hy.1).1) (hbounds y hy.1).2⟩
  intro x hx
  have hxV : f x ∈ V := ⟨x, hx, rfl⟩
  have hx₁ := le_csSup hup hxV
  have hx₂ := csInf_le hlo hxV
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_log (x := 1) one_ne_zero) ε hε
  obtain ⟨y, hy, hyδ⟩ := exists_exterior_value_near_one hd hU hfin hvol hK hKU u htrace hδ
  have hyabs : |f y| < ε := by
    simpa only [f, Function.comp_apply, Real.dist_eq, Real.log_one, sub_zero] using
      hclose (x := u y) (by simpa only [Real.dist_eq] using hyδ)
  have hyV : f y ∈ V := ⟨y, hy, rfl⟩
  have hy₁ := le_csSup hup hyV
  have hy₂ := csInf_le hlo hyV
  obtain ⟨hyl, hyu⟩ := abs_lt.mp hyabs
  change sSup V - sInf V ≤ X at hosc
  change |f x| ≤ X + ε
  exact abs_le.mpr ⟨by linarith only [hx₂, hy₁, hyl, hosc],
    by linarith only [hx₁, hy₂, hyu, hosc]⟩

/-- The shell ratios from the paper and the weighted drift budget in the paper
give part (i) of Lemma l.unit. The Sobolev assumption is the estimate
restricted to the exterior and applied to tests constant near the cores. -/
theorem exterior_unit_trace_bounds (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ), 0 < m →
    ∀ (U : Set (Vec d)) (H : Fin m → Set (Vec d)),
      IsOpen U → Bornology.IsBounded U → volume U ≠ 0 →
      (∃ x : Vec d, ∃ r > 0, U = euclideanBall x r) →
      (∀ j, IsCompact (H j)) → (∀ j, H j ⊆ U) →
      (Pairwise fun i j => Disjoint (H i) (H j)) →
    ∀ Z : Set (Vec d), MeasurableSet Z → Z ⊆ exterior U H →
    ∀ (a : Vec d → Mat d) (c Λ S : ℝ), 0 < c → 2 ≤ S →
      AEMeasurable a (volume.restrict U) →
      (∃ B : ℝ, ∀ᵐ x ∂volume.restrict U, ∀ v,
        vecEuclideanNorm (matVecMul (a x) v) ≤ B * vecEuclideanNorm v) →
      (∀ᵐ x ∂volume.restrict U, ∀ v,
        c * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
      (∀ᵐ x ∂volume.restrict Z, ∀ v,
        (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
      (∀ w : H10Function U, IsConstantNearHoles U H w.toFun →
        (eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict Z)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict Z)).toReal) →
    ∀ D : Vec d → Vec d, AEStronglyMeasurable D (volume.restrict U) →
      MemLp (fun x => vecEuclideanNorm (D x)) (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict (exterior U H \ Z), D x = 0) →
      C * Λ * (Real.sqrt (1 / 2))⁻¹ * (volume Z).toReal ^ (1 / (2 * (d : ℝ))) *
        (eLpNorm (fun x => fluxMagnitude (a x) (D x)) (ENNReal.ofReal (2 * (d : ℝ)))
          (volume.restrict Z)).toReal ≤ Real.log 2 →
    ∀ u : H1Function U, ContinuousOn u.toFun U →
      (∃ l k : ℝ, 0 < l ∧ ∀ x ∈ U, l ≤ u x ∧ u x ≤ k) →
      MemH10 U (fun x => u x - 1) →
      IsWeakDivergenceFormH10SolutionOn a U u 0 (fun x => u x • D x) →
      (∀ j, ∀ x ∈ frontier (H j), ∀ y ∈ frontier (H j), u x ≤ S * u y) →
      ∀ x ∈ exterior U H, ((2 * S) ^ m)⁻¹ ≤ u x ∧ u x ≤ (2 * S) ^ m := by
  obtain ⟨C, hC, hmultiplicative⟩ := multiplicative d hd
  refine ⟨C, hC, ?_⟩
  intro m hm U H hU hUb hvol hball hH hHU hdisj Z hZ hZE a c Λ S hc hS ha hB hEll hSharp hSob
    D hDm hD hzero hbudget u hcont hrange htrace hsol hratio x hx
  obtain ⟨z, r, hr, hUeq⟩ := hball
  have hosc := hmultiplicative m U H hU hUb ⟨z, r, hr, Or.inl hUeq⟩ hH hHU hdisj Z hZ hZE
    a c (1 / 2) Λ hc (by norm_num) ha hB hEll hSharp hSob D hDm hD hzero u hcont
    hrange hsol {0} (Or.inr ⟨htrace, rfl⟩)
  have hShell := volume_unit_and_shells_le (show 1 ≤ S by linarith only [hS]) hH
    (fun j => hcont.mono (hHU j)) (fun j y hy => by
      obtain ⟨l, k, hl, hu⟩ := hrange
      apply hl.trans_le (hu y (hHU j ?_)).1
      exact (hH j).isClosed.closure_eq ▸ frontier_subset_closure hy) hratio
  have hosc' := hosc.trans (add_le_add hShell hbudget)
  have hK : IsCompact (⋃ j, H j) := isCompact_iUnion hH
  have hKU : (⋃ j, H j) ⊆ U := iUnion_subset hHU
  have habs := abs_log_le_of_exterior_oscillation hd hU hUb.measure_lt_top.ne hvol
    hK hKU u htrace hrange hosc' x hx
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hX : (m : ℝ) * Real.log S + Real.log 2 ≤ Real.log ((2 * S) ^ m) := by
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith only [hS])]
    linarith only [mul_le_mul_of_nonneg_right hm' hlog2]
  have huv : 0 < u x := by
    obtain ⟨l, k, hl, h⟩ := hrange
    exact hl.trans_le (h x hx.1).1
  have hbase : 0 < (2 * S) ^ m := pow_pos (mul_pos two_pos (by linarith only [hS])) _
  obtain ⟨hl, hu⟩ := abs_le.mp (habs.trans hX)
  refine ⟨(Real.log_le_log_iff (inv_pos.mpr hbase) huv).mp ?_,
    (Real.log_le_log_iff huv hbase).mp hu⟩
  rwa [Real.log_inv]

end IsotropicDrift.Foundations.UnitCore
