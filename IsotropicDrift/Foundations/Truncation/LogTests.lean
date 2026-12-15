/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.LogBands
public import IsotropicDrift.Foundations.Truncation.LogTestTrace
import IsotropicDrift.Foundations.Truncation.PositivePart

/-!
# The two logarithmic Sobolev tests

The upper truncation of the signed compressed logarithm supplies the
Sobolev test. A second primitive, weighted by h⁻¹ on its range, supplies
the weak equation test with the same active levels.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Truncation

private theorem lipschitzWith_signed_cut {s : ℝ} (hs : |s| = 1) (k : ℝ) :
    LipschitzWith 1 (fun t : ℝ => max (s * t - k) 0) := by
  have hl : LipschitzWith 1 (fun t : ℝ => s * t - k) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, hs]
    simp only [NNReal.coe_one, one_mul, le_refl]
  exact hl.max_const 0

/-- The filled truncation and equation test, with their exact active gradients. -/
theorem exists_log_test_pair {d m : ℕ} {U : Set (Vec d)} {H : Fin m → Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hH : ∀ j, IsCompact (H j))
    (hHU : ∀ j, H j ⊆ U) (hdisj : Pairwise fun i j => Disjoint (H i) (H j))
    (h : H1Function U) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hcont : ContinuousOn h.toFun U) (hlow : ∀ x ∈ U, α < h x)
    (a b : Option (Fin m) → ℝ) (hab : ∀ i, a i ≤ b i) {ε : ℝ} (hε : 0 < ε)
    (hHole : ∀ j x, x ∈ frontier (H j) →
      clampedLog α (h x) ∈ Icc (a (some j)) (b (some j)))
    (hOuter :
      (ContinuousOn h.toFun (closure U) ∧ ∀ x ∈ frontier U,
        clampedLog α (h x) ∈ Icc (a none) (b none)) ∨
      (MemH10 U (fun x => h x - 1) ∧ (0 : ℝ) ∈ Icc (a none) (b none)))
    {s k : ℝ} (hs : s = 1 ∨ s = -1) (hk : 0 ≤ k) :
    let J := bandUnion a b ε
    let g := compression J (a none)
    let l := clampedLog α ∘ h.toFun
    let G := exterior U H ∩ l ⁻¹' activeLevels J g s k
    ∃ w p : H10Function U, IsConstantNearHoles U H w.toFun ∧
      EqOn w.toFun (fun x => max (s * g (l x) - k) 0) (exterior U H) ∧
      (∀ᵐ x ∂volume.restrict U, w.grad x =
        G.indicator (fun y => s • ((h y)⁻¹ • h.grad y)) x) ∧
      (∀ᵐ x ∂volume.restrict U, p.grad x =
        G.indicator (fun y => (h y)⁻¹ • ((h y)⁻¹ • h.grad y)) x) := by
  intro J g l G
  have hUo := hU.isOpen
  have hfin : volume U ≠ ∞ := hU.isBoundedDomain.isBounded.measure_lt_top.ne
  have hJ : IsClosed J := isCompact_bandUnion.isClosed
  have hgLip : LipschitzWith 1 g := lipschitzWith_compression hJ
  obtain ⟨ℓ, hℓ, _, hℓg⟩ := exists_log_h1 hUo hfin h hα hlow
  have hℓ' : ℓ.toFun = l := hℓ
  let v := SobolevAdapt.compLipschitz hUo ℓ hgLip (Or.inr hfin)
  let u := positivePart hUo hfin (s • v) k
  let W : ℝ → ℝ := fun t => max (s * g t - k) 0
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hWLip : LipschitzWith 1 W := by
    simpa only [mul_one, Function.comp_def] using (lipschitzWith_signed_cut hsabs k).comp hgLip
  have hu : u.toFun = W ∘ clampedLog α ∘ h.toFun := by
    change (fun x => max (s * g (ℓ x) - k) 0) = _
    rw [hℓ']
    rfl
  have hflatg (i : Option (Fin m)) :
      EqOn g (fun _ => g (a i)) (Icc (a i - ε) (b i + ε)) :=
    eqOn_activePrimitive_band hJ.measurableSet.compl Subset.rfl measurable_const zero_le_one
      (by simp) ⟨by linarith only [hε], by linarith only [hab i, hε]⟩
  have hg0 : g (a none) = 0 := intervalIntegral.integral_same
  have hflatW (i : Option (Fin m)) :
      EqOn W (fun _ => W (a i)) (Icc (a i - ε) (b i + ε)) := by
    intro t ht
    change max (s * g t - k) 0 = max (s * g (a i) - k) 0
    rw [hflatg i ht]
  have hW0 : W (a none) = 0 := by simp only [W, hg0, mul_zero, zero_sub, max_eq_right (neg_nonpos.mpr hk)]
  have hWband : EqOn W 0 (Icc (a none - ε) (b none + ε)) :=
    (hflatW none).trans (fun _ _ => hW0)
  obtain ⟨w, hnear, hval, hwg⟩ := exists_filled_log_test hU hH hHU hdisj h hα hα1 hcont a b hε
    hHole hOuter u hWLip hu (fun j => hflatW (some j)) hWband
  let S := activeLevels J g s k
  have hS : IsOpen S := isOpen_activeLevels hJ hgLip.continuous _ _
  let weight : ℝ → ℝ := fun t => min (Real.exp (-t)) α⁻¹
  let K := Real.toNNReal α⁻¹
  have hWeight : Continuous weight := by dsimp only [weight]; fun_prop
  have hb (t : ℝ) : ‖weight t‖ ≤ K := by
    rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le (inv_nonneg.mpr hα.le)),
      Real.coe_toNNReal _ (inv_nonneg.mpr hα.le)]
    exact min_le_right _ _
  let P := activePrimitive S weight (a none)
  have hPLip : LipschitzWith K P := lipschitzWith_activePrimitive hS.measurableSet hWeight.measurable hb _
  let q := SobolevAdapt.compLipschitz hUo ℓ hPLip (Or.inr hfin)
  have hq : q.toFun = P ∘ clampedLog α ∘ h.toFun := by
    change P ∘ ℓ.toFun = _
    rw [hℓ]
  have hflatP (i : Option (Fin m)) :
      EqOn P (fun _ => P (a i)) (Icc (a i - ε) (b i + ε)) :=
    eqOn_activePrimitive_band hS.measurableSet inter_subset_left hWeight.measurable K.coe_nonneg
      hb ⟨by linarith only [hε], by linarith only [hab i, hε]⟩
  have hP0 : P (a none) = 0 := intervalIntegral.integral_same
  have hPband : EqOn P 0 (Icc (a none - ε) (b none + ε)) :=
    (hflatP none).trans (fun _ _ => hP0)
  obtain ⟨p, -, -, hpg⟩ := exists_filled_log_test hU hH hHU hdisj h hα hα1 hcont a b hε
    hHole hOuter q hPLip hq (fun j => hflatP (some j)) hPband
  have hval' : EqOn w.toFun (fun x => max (s * g (l x) - k) 0) (exterior U H) := by
    rw [hu] at hval
    exact hval
  refine ⟨w, p, hnear, hval', ?_, ?_⟩
  · filter_upwards [hwg, hℓg] with x hx hlx
    by_cases hxE : x ∈ exterior U H
    · rw [hx, indicator_of_mem hxE]
      change {y | k < s * g (ℓ y)}.indicator (fun y => s • v.grad y) x = _
      rw [hℓ']
      by_cases hxT : k < s * g (l x)
      · rw [indicator_of_mem (show x ∈ {y | k < s * g (l y)} from hxT)]
        have hvx : v.grad x = deriv g (l x) • ℓ.grad x := by
          rw [← congrFun hℓ' x]
          rfl
        rw [hvx, deriv_compression hab hε, hlx]
        by_cases hxJ : l x ∈ J
        · rw [indicator_of_notMem (notMem_compl_iff.mpr hxJ), zero_smul, smul_zero,
            indicator_of_notMem (show x ∉ G from fun hG => hG.2.1 hxJ)]
        · rw [indicator_of_mem (show l x ∈ Jᶜ from hxJ), one_smul,
            indicator_of_mem (show x ∈ G from ⟨hxE, hxJ, hxT⟩)]
      · rw [indicator_of_notMem (show x ∉ {y | k < s * g (l y)} from hxT),
          indicator_of_notMem (show x ∉ G from fun hG => hxT hG.2.2)]
    · rw [hx, indicator_of_notMem hxE, indicator_of_notMem (show x ∉ G from fun hG => hxE hG.1)]
  · filter_upwards [hpg, hℓg, ae_restrict_mem hUo.measurableSet] with x hx hlx hxU
    by_cases hxE : x ∈ exterior U H
    · rw [hx, indicator_of_mem hxE]
      have hqx : q.grad x = deriv P (l x) • ℓ.grad x := by
        rw [← congrFun hℓ' x]
        rfl
      rw [hqx, deriv_weighted_activeLevels hab hε hgLip.continuous
        (monotone_compression hJ) hs hWeight K.coe_nonneg hb, hlx]
      by_cases hxS : l x ∈ S
      · rw [indicator_of_mem hxS, indicator_of_mem (show x ∈ G from ⟨hxE, hxS⟩)]
        have he : weight (l x) = (h x)⁻¹ := by
          change min (Real.exp (-Real.log (max (h x) α))) α⁻¹ = _
          rw [max_eq_left (hlow x hxU).le, Real.exp_neg,
            Real.exp_log (hα.trans (hlow x hxU)), min_eq_left (inv_anti₀ hα (hlow x hxU).le)]
        rw [he]
      · rw [indicator_of_notMem hxS, zero_smul,
          indicator_of_notMem (show x ∉ G from fun hG => hxS hG.2)]
    · rw [hx, indicator_of_notMem hxE, indicator_of_notMem (show x ∉ G from fun hG => hxE hG.1)]

end IsotropicDrift.Foundations.Truncation
