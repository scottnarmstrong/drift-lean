/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.W1p.ZeroBoundary
import IsotropicDrift.Foundations.DeRham.InteriorZeroBoundary
import PDEFoundation.Sobolev.Trace.Density.Glue
import PDEFoundation.Sobolev.WeakDerivative.Congruence
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-! # Zero boundary values: representatives

The passage from `H10Function` to the zero-boundary `W^{1,2}` representatives of
`PDEFoundation`, and the fact that a Sobolev function vanishing outside a compact
subset of an open set has zero boundary values there.

The second statement wraps
`Foundations.DeRham.hasSupportedSmoothApproximation_cutoff_restrict` and
`PDE.TraceLane.hasWeakPartialDerivOn_indicator_union_compl`.
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {U K : Set (Vec d)}

/-- An `H¹` function, regarded as a `W^{1,p}` function with `p = ofReal 2`. -/
@[expose] def toW1pTwo (u : H1Function U) : W1pFunction U (ENNReal.ofReal 2) where
  toFun := u.toFun
  grad := u.grad
  memLp := by simpa only [ENNReal.ofReal_ofNat] using u.memL2
  gradMemLp := fun i => by simpa only [ENNReal.ofReal_ofNat] using u.gradMemL2 i
  hasWeakGradient := u.hasWeakGradient

@[simp] theorem toW1pTwo_toFun (u : H1Function U) : (toW1pTwo u).toFun = u.toFun := rfl

@[simp] theorem toW1pTwo_grad (u : H1Function U) : (toW1pTwo u).grad = u.grad := rfl

/-- The smooth approximation carried by an `H¹₀` function. -/
theorem hasSupportedSmoothApproximation_toW1pTwo (u : H10Function U) :
    (toW1pTwo u.toH1Function).HasSupportedSmoothApproximation := by
  have h (v : ℕ → Vec d → ℝ) (hv : Tendsto (fun n => eLpNorm (v n) 2 (volume.restrict U))
      atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (v n) (ENNReal.ofReal 2) (volumeOn U)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_ofNat, volumeOn] using hv
  exact ⟨{ approx := u.approx
           approx_smooth := u.approx_smooth
           approx_hasCompactSupport := u.approx_hasCompactSupport
           approx_tsupport_subset := u.approx_support_subset
           tendsto_value := h _ u.tendsto_approx
           tendsto_grad := fun i => h _ (u.tendsto_approx_grad i) }⟩

/-- The weak gradient vanishes a.e. on any open set on which the function vanishes. -/
theorem grad_ae_eq_zero_of_eqOn_zero {p : ℝ≥0∞} (hp : 1 ≤ p) {V : Set (Vec d)}
    (hV : IsOpen V) (hVU : V ⊆ U) (u : W1pFunction U p) (h0 : ∀ x ∈ V, u.toFun x = 0) :
    ∀ᵐ x ∂volume.restrict V, u.grad x = 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let w := u.restrict hV hVU
  have hloc {f : Vec d → ℝ} (h : LocallyIntegrable f (volumeOn V)) :
      LocallyIntegrableOn f V volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict h
  have hzero : LocallyIntegrableOn (fun _ : Vec d => (0 : ℝ)) V volume :=
    (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn V
  have hi (i : Fin d) : (fun x => w.grad x i) =ᵐ[volumeOn V] fun _ => (0 : ℝ) := by
    refine HasWeakPartialDerivOn.ae_eq_of_eqOn_value hV (hloc w.locallyIntegrable_toFun)
      hzero (hloc (w.locallyIntegrable_grad i)) hzero (fun x hx => h0 x hx)
      (w.hasWeakGradient i) ?_
    intro φ _ _ _
    simp
  filter_upwards [ae_all_iff.mpr hi] with x hx
  funext i
  exact hx i

/-- A Sobolev function on an open set which vanishes outside a compact subset has
zero boundary values: it agrees on the set with a representative carrying a
supported smooth approximation, with the same weak gradient a.e. -/
theorem exists_supportedSmoothApproximation_of_eqOn_zero_compl {p : ℝ} (hp : 1 ≤ p)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (u : W1pFunction U (ENNReal.ofReal p)) (h0 : ∀ x ∈ U, x ∉ K → u.toFun x = 0) :
    ∃ w : W1pFunction U (ENNReal.ofReal p), w.HasSupportedSmoothApproximation ∧
      EqOn w.toFun u.toFun U ∧ w.grad =ᵐ[volume.restrict U] u.grad := by
  classical
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hgrad : ∀ᵐ x ∂volume.restrict U, K.indicator u.grad x = u.grad x := by
    have h := grad_ae_eq_zero_of_eqOn_zero hq (hU.sdiff hK.isClosed) sdiff_subset u
      (fun x hx => h0 x hx.1 hx.2)
    rw [ae_restrict_iff' (hU.sdiff hK.isClosed).measurableSet] at h
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [h] with x hx hxU
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK, hx ⟨hxU, hxK⟩]
  have hgradi (i : Fin d) :
      (fun x => K.indicator u.grad x i) =ᵐ[volume.restrict U] fun x => u.grad x i :=
    hgrad.mono fun x hx => congrFun hx i
  have hweak (i : Fin d) : HasWeakPartialDerivOn univ i (U.indicator u.toFun)
      (U.indicator fun x => K.indicator u.grad x i) := by
    have h : HasWeakPartialDerivOn U i u.toFun (fun x => K.indicator u.grad x i) := by
      intro φ hφ hφc hφU
      rw [u.hasWeakGradient i φ hφ hφc hφU]
      exact congrArg Neg.neg (integral_congr_ae ((hgradi i).mono fun x hx => by
        simp only [hx]))
    have h' := TraceLane.hasWeakPartialDerivOn_indicator_union_compl hU hK.isClosed h h0
      (fun x _ hxK => by simp only [indicator_of_notMem hxK, Pi.zero_apply])
    have hun : U ∪ Kᶜ = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ K
      · exact Or.inl (hKU hx)
      · exact Or.inr hx
    rwa [hun] at h'
  have hmem {f : Vec d → ℝ} (hf : MemLp f q (volume.restrict U)) :
      MemLp (U.indicator f) q (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict hU.measurableSet).mpr hf
  let a : W1pFunction (univ : Set (Vec d)) q :=
    { toFun := U.indicator u.toFun
      grad := fun x i => U.indicator (fun y => K.indicator u.grad y i) x
      memLp := hmem u.memLp
      gradMemLp := fun i => hmem ((u.gradMemLp i).ae_eq (hgradi i).symm)
      hasWeakGradient := hweak }
  obtain ⟨χ, hχ, hχc, hχU, hχone⟩ := TraceLane.exists_cutoff_near_compact hK hU hKU
  let w := (a.restrict hU (subset_univ U)).mulContDiffHasCompactSupport hχ hχc
  have happ : w.HasSupportedSmoothApproximation :=
    DeRham.hasSupportedSmoothApproximation_cutoff_restrict hq ENNReal.ofReal_ne_top hU a
      hχ hχc hχU
  have heq : EqOn w.toFun u.toFun U := by
    intro x hx
    change χ x * U.indicator u.toFun x = u.toFun x
    rw [indicator_of_mem hx]
    by_cases hxK : x ∈ K
    · rw [(hχone x hxK).self_of_nhds, one_mul]
    · rw [h0 x hx hxK, mul_zero]
  refine ⟨w, happ, heq, ?_⟩
  have hloc {f : Vec d → ℝ} (h : LocallyIntegrable f (volumeOn U)) :
      LocallyIntegrableOn f U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict h
  have hi (i : Fin d) : (fun x => w.grad x i) =ᵐ[volumeOn U] fun x => u.grad x i :=
    HasWeakPartialDerivOn.ae_eq_of_eqOn_value hU (hloc w.locallyIntegrable_toFun)
      (hloc u.locallyIntegrable_toFun) (hloc (w.locallyIntegrable_grad i))
      (hloc (u.locallyIntegrable_grad i)) (fun x hx => heq hx) (w.hasWeakGradient i)
      (u.hasWeakGradient i)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  funext i
  exact hx i

end IsotropicDrift.Foundations.PoincareForms

end
