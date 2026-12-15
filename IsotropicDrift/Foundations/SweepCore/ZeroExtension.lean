/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.Bogovskii.SupportedExtension

/-!
# The zero extension of each skew correction

The zero-boundary potentials from Section 8 extend to the active union
in Section 8. Their ambient weak first derivatives are the zero
extensions of their derivatives in the solve balls.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE Bogovskii IsotropicDrift.Construction

variable {d : ℕ}

private theorem indicator_ae_eq_of_restrict {U V : Set (Vec d)} (hU : MeasurableSet U)
    {α : Type*} [Zero α] {f g : Vec d → α}
    (h : f =ᵐ[volume.restrict U] g) :
    U.indicator f =ᵐ[volume.restrict V] U.indicator g := by
  have h' := ae_restrict_of_ae (s := V) ((ae_restrict_iff' hU).mp h)
  filter_upwards [h'] with x hx
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU, indicator_of_mem hxU, hx hxU]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]

private theorem zeroExtend_entry {p : ℝ≥0∞} [Fact (1 ≤ p)] {U V : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : IsW10pIn p U f Df) (hf0 : ∀ x, x ∉ U → f x = 0) :
    ∃ v : W1pFunction V p, v.HasSupportedSmoothApproximation ∧
      v.toFun =ᵐ[volume.restrict V] f ∧ v.grad =ᵐ[volume.restrict V] U.indicator Df := by
  obtain ⟨u, hu, huQ, huD⟩ := hf
  obtain ⟨v, hv, hvu, hvD⟩ := exists_zeroExtend_supported hV hU hUV u hu
  refine ⟨v, hv, ?_, ?_⟩
  · have he : U.indicator f = f := by
      funext x
      by_cases hx : x ∈ U
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hf0 x hx]
    rw [hvu, ← he]
    exact indicator_ae_eq_of_restrict hU.measurableSet huQ
  · rw [hvD]
    exact indicator_ae_eq_of_restrict hU.measurableSet huD

private theorem indicator_ae_eq_of_restrict' {U : Set (Vec d)} (hU : MeasurableSet U)
    {α : Type*} [Zero α] (f : Vec d → α) :
    f =ᵐ[volume.restrict U] U.indicator f := by
  filter_upwards [ae_restrict_mem hU] with x hx
  rw [indicator_of_mem hx]

private theorem zeroExtend_global {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Vec d)}
    (hU : IsOpen U) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : IsW10pIn p U f Df) (hf0 : ∀ x, x ∉ U → f x = 0) (hfp : MemLp f p volume) :
    MemLp f p volume ∧ VecMemLp p univ (U.indicator Df) ∧
      HasWeakGradientOn univ f (U.indicator Df) := by
  obtain ⟨v, -, hvQ, hvD⟩ := zeroExtend_entry hU isOpen_univ (subset_univ U) hf hf0
  refine ⟨hfp, fun k => ?_, fun k φ hφ hφc hφs => ?_⟩
  · exact (memLp_congr_ae ((hvD.mono fun _ hx => congrFun hx k))).mp (v.gradMemLp k)
  · calc
      (∫ x in univ, f x * fderiv ℝ φ x (basisVec k)) =
          ∫ x in univ, v x * fderiv ℝ φ x (basisVec k) :=
        integral_congr_ae ((hvQ.mono fun _ hx => congrArg (fun t => t * _) hx.symm))
      _ = -(∫ x in univ, v.grad x k * φ x) := v.hasWeakGradient k φ hφ hφc hφs
      _ = _ := congrArg Neg.neg (integral_congr_ae
        ((hvD.mono fun x hx => congrArg (fun F : Vec d => F k * φ x) hx)))

/-- A zero-boundary Sobolev function, extended by zero, is `W^{1,p}_0(U)` in the sense of
`IsW10pOn` with the literal zero extension of its gradient. -/
theorem isW10pOn_indicator_grad {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Vec d)}
    (hU : IsOpen U) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : IsW10pIn p U f Df) (hf0 : ∀ x, x ∉ U → f x = 0)
    (hfp : MemLp f p (volume.restrict U)) :
    IsW10pOn p U f (U.indicator Df) := by
  have hfg : MemLp f p volume := by
    have h := (memLp_indicator_iff_restrict hU.measurableSet).mpr hfp
    have he : U.indicator f = f := by
      funext x
      by_cases hx : x ∈ U
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hf0 x hx]
    rwa [he] at h
  obtain ⟨hm, hv, hw⟩ := zeroExtend_global hU hf hf0 hfg
  obtain ⟨u, hu, huf, hug⟩ := hf
  exact ⟨⟨u, hu, huf, hug.trans (indicator_ae_eq_of_restrict' hU.measurableSet _)⟩, hf0, hm, hv, hw⟩

/-- Zero-boundary matrix values and derivatives extend to any enclosing
open set, as required for the sum (Q) at Section 8. -/
theorem isW10pMat_zeroExtend {p : ℝ≥0∞} [Fact (1 ≤ p)] {U V : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    {Q : Vec d → Mat d} {D : Fin d → Fin d → Vec d → Vec d}
    (hQ : IsW10pMat p U Q D) :
    let D₀ := fun i j => U.indicator (D i j)
    IsW10pMat p V Q D₀ ∧ IsW1pMat p V Q D₀ := by
  intro D₀
  have hE (i j : Fin d) : ∃ v : W1pFunction V p, v.HasSupportedSmoothApproximation ∧
      v.toFun =ᵐ[volume.restrict V] (fun x => Q x i j) ∧
      v.grad =ᵐ[volume.restrict V] D₀ i j :=
    zeroExtend_entry hU hV hUV (hQ i j).1 (hQ i j).2.1
  choose v hv hvQ hvD using hE
  refine ⟨fun i j => ⟨⟨v i j, hv i j, hvQ i j, hvD i j⟩,
    fun x hx => (hQ i j).2.1 x (fun h => hx (hUV h)),
    zeroExtend_global hU (hQ i j).1 (hQ i j).2.1 (hQ i j).2.2.1⟩, ?_⟩
  refine ⟨fun i j => (memLp_congr_ae (hvQ i j)).mp (v i j).memLp, ?_, ?_⟩
  · intro i j k φ hφ hφc hφs
    calc
      (∫ x in V, Q x i j * fderiv ℝ φ x (basisVec k)) =
          ∫ x in V, v i j x * fderiv ℝ φ x (basisVec k) :=
        integral_congr_ae ((hvQ i j).mono fun _ hx => congrArg (fun t => t * _) hx.symm)
      _ = -(∫ x in V, (v i j).grad x k * φ x) := (v i j).hasWeakGradient k φ hφ hφc hφs
      _ = _ := congrArg Neg.neg (integral_congr_ae
        ((hvD i j).mono fun x hx => congrArg (fun F : Vec d => F k * φ x) hx))
  · intro i j k
    exact (memLp_congr_ae ((hvD i j).mono fun _ hx => congrFun hx k)).mp ((v i j).gradMemLp k)

/-- Column divergence commutes with literal zero extension of the
weak gradients, as used in Section 8. -/
theorem colDiv_indicator {U : Set (Vec d)} (D : Fin d → Fin d → Vec d → Vec d) :
    colDiv (fun i j => U.indicator (D i j)) = U.indicator (colDiv D) := by
  funext x j
  by_cases hx : x ∈ U
  · simp only [colDiv, indicator_of_mem hx]
  · simp only [colDiv, indicator_of_notMem hx, Pi.zero_apply, Finset.sum_const_zero]

end IsotropicDrift.Foundations.SweepCore
