/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SobolevAdapt.CompactDensity
public import PDEFoundation.Sobolev.ClassicalGradient
import PDEFoundation.Sobolev.W1p.Product
import PDEFoundation.Sobolev.Ch4.Truncation
import PDEFoundation.Measure.FiniteVectorConvergence
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Meyers–Serrin density on open sets

The approximation in Section 16 of an earlier version).
A compact exhaustion decomposes an `H¹` representative into compactly
supported pieces. Approximation with summable errors on successively
outer neighborhoods gives a smooth function on the full open domain.
-/

public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open PDE MeasureTheory Filter Set Finset
open scoped ENNReal Topology

private theorem exists_compactExhaustion_on {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U) :
    ∃ K : ℕ → Set (Vec d), (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧
      (∀ n, K n ⊆ interior (K (n + 1))) ∧ ∀ x ∈ U, ∃ n, x ∈ interior (K n) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K (n : ℕ) := Set.image Subtype.val (E n)
  have hi (n : ℕ) : K n ⊆ interior (K (n + 1)) :=
    (image_mono (E.subset_interior_succ n)).trans
      (hU.isOpenEmbedding_subtypeVal.isOpenMap.image_interior_subset (E (n + 1)))
  refine ⟨K, fun n => (E.isCompact n).image continuous_subtype_val,
    fun _ _ ⟨y, _, hy⟩ => hy ▸ y.property, hi, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := E.exists_mem ⟨x, hx⟩
  exact ⟨n + 1, hi n (mem_image_of_mem _ hn)⟩

private theorem exists_exhaustion_cutoffs {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U) :
    ∃ K : ℕ → Set (Vec d), ∃ χ : ℕ → Vec d → ℝ,
      (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧ (∀ n, K n ⊆ interior (K (n + 1))) ∧
      (∀ x ∈ U, ∃ n, x ∈ interior (K n)) ∧ (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) ∧
      (∀ n, tsupport (χ n) ⊆ K (n + 2)) ∧ (∀ n x, x ∈ K (n + 1) → χ n x = 1) := by
  obtain ⟨K, hK, hKU, hKnext, hcover⟩ := exists_compactExhaustion_on hU
  have hχ (n : ℕ) := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_interior (hK (n + 1)).isClosed (hKnext (n + 1))
  choose χ hs _ hsup hplateau using hχ
  refine ⟨K, χ, hK, hKU, hKnext, hcover, hs, ?_, fun n x hx => (hplateau n x).mp hx⟩
  intro n
  unfold tsupport
  rw [hsup]
  exact closure_minimal interior_subset (hK _).isClosed

private theorem bounded_sum_of_errors {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : ℕ → α → ℝ) {ε : ℝ≥0∞}
    (hg : ∀ m, eLpNorm (g m) 2 μ ≤ ε * (2⁻¹ : ℝ≥0∞) ^ (m + 1)) (n : ℕ) :
    eLpNorm (fun x => ∑ i ∈ range n, g i x) 2 μ ≤ ε := by
  calc
    _ ≤ ∑ i ∈ range n, eLpNorm (g i) 2 μ := by
      have he : (fun x => ∑ i ∈ range n, g i x) = ∑ i ∈ range n, g i :=
        funext fun x => (Finset.sum_apply x _ _).symm
      rw [he]
      exact eLpNorm_sum_le (μ := μ) (s := range n) (f := g) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    _ ≤ ∑ i ∈ range n, ε * (2⁻¹ : ℝ≥0∞) ^ (i + 1) :=
      sum_le_sum fun i _ => hg i
    _ ≤ tsum (fun i : ℕ => ε * (2⁻¹ : ℝ≥0∞) ^ (i + 1)) := ENNReal.sum_le_tsum _
    _ = ε := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
        inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

private theorem weakGradient_congr_on {d : ℕ} {V : Set (Vec d)} (hV : IsOpen V)
    {v w : Vec d → ℝ} {Dv Dw : Vec d → Vec d} (h : HasWeakGradientOn V v Dv)
    (hval : EqOn v w V) (hgrad : EqOn Dv Dw V) : HasWeakGradientOn V w Dw := by
  intro i φ hφ hcomp hsub
  calc
    (∫ x in V, w x * (fderiv ℝ φ x) (basisVec i)) =
        ∫ x in V, v x * (fderiv ℝ φ x) (basisVec i) :=
      setIntegral_congr_fun hV.measurableSet fun x hx => by rw [hval hx]
    _ = -∫ x in V, Dv x i * φ x := h i φ hφ hcomp hsub
    _ = -∫ x in V, Dw x i * φ x := by
      congr 1
      exact setIntegral_congr_fun hV.measurableSet fun x hx => by rw [hgrad hx]

private theorem memLp_and_error_of_ae_limit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ε : ℝ≥0∞} (hε : ε ≠ ⊤) {f w : ℕ → α → ℝ} {g u : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hw : ∀ n, AEStronglyMeasurable (w n) μ)
    (hu : MemLp u 2 μ) (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hcut : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, w n x = u x)
    (herr : ∀ n, eLpNorm (f n - w n) 2 μ ≤ ε) :
    MemLp g 2 μ ∧ eLpNorm (g - u) 2 μ ≤ ε := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop hf hpoint
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => (f n - w n) x) atTop (𝓝 ((g - u) x)) := by
    filter_upwards [hpoint, hcut] with x hx hc
    refine (hx.sub_const (u x)).congr' ?_
    exact hc.mono fun n hn => by simp only [Pi.sub_apply, hn]
  have hle := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall herr)
    (fun n => (hf n).sub (hw n)) (hm.sub hu.aestronglyMeasurable) ht
  have hmem : MemLp (g - u) 2 μ := hle.trans_lt hε.lt_top
  exact ⟨by simpa only [sub_add_cancel] using hmem.add hu, hle⟩

private theorem continuous_classicalGradient_apply {d : ℕ} {v : Vec d → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (i : Fin d) :
    Continuous (fun x => classicalGradient v x i) := by
  simp only [classicalGradient_apply]
  exact (hv.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem classicalGradient_eqOn_of_isOpen {d : ℕ} {V : Set (Vec d)}
    {f g : Vec d → ℝ} (hV : IsOpen V) (h : EqOn f g V) :
    EqOn (classicalGradient f) (classicalGradient g) V := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := Filter.Eventually.mono (hV.mem_nhds hx) h
  funext i
  simp only [classicalGradient_apply, he.fderiv_eq]

private theorem ae_tendsto_of_exhaustion {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    {K : ℕ → Set (Vec d)} (hcover : ∀ x ∈ U, ∃ k, x ∈ interior (K k))
    {F : ℕ → Vec d → ℝ} {g : Vec d → ℝ}
    (hlocal : ∀ k n, k + 1 ≤ n → EqOn (F n) g (interior (K k))) :
    ∀ᵐ x ∂volumeOn U, Tendsto (fun n => F (n + 1) x) atTop (𝓝 (g x)) := by
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  obtain ⟨k, hk⟩ := hcover x hx
  refine tendsto_const_nhds.congr' ?_
  exact (eventually_ge_atTop k).mono fun n hn => (hlocal k (n + 1) (Nat.succ_le_succ hn) hk).symm

private theorem memLp_and_error_value {d : ℕ} {U : Set (Vec d)} {ε : ℝ≥0∞} (hεTop : ε ≠ ⊤)
    (u : H1Function U) {χ F : ℕ → Vec d → ℝ} {g : Vec d → ℝ}
    (hχ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) (hF : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (F n))
    (hpoint : ∀ᵐ x ∂volumeOn U, Tendsto (fun n => F (n + 1) x) atTop (𝓝 (g x)))
    (hcut : ∀ᵐ x ∂volumeOn U, ∀ᶠ n in atTop, χ n x = 1)
    (herr : ∀ n, eLpNorm (fun x => F (n + 1) x - χ n x * u.toFun x) 2 (volumeOn U) ≤ ε) :
    MemL2On U g ∧ eLpNorm (g - u.toFun) 2 (volumeOn U) ≤ ε := by
  apply memLp_and_error_of_ae_limit
    (f := fun n => F (n + 1)) (w := fun n x => χ n x * u.toFun x) hεTop
  · exact fun n => (hF (n + 1)).continuous.aestronglyMeasurable
  · exact fun n => (hχ n).continuous.aestronglyMeasurable.mul u.memL2.aestronglyMeasurable
  · exact u.memL2
  · exact hpoint
  · filter_upwards [hcut] with x hx
    filter_upwards [hx] with n hn
    rw [hn, one_mul]
  · exact herr

private theorem memLp_and_error_grad {d : ℕ} {U : Set (Vec d)} {ε : ℝ≥0∞} (hεTop : ε ≠ ⊤)
    (u : H1Function U) {χ F : ℕ → Vec d → ℝ} {g : Vec d → ℝ}
    (hχ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) (hF : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (F n)) (i : Fin d)
    (hpoint : ∀ᵐ x ∂volumeOn U,
      Tendsto (fun n => classicalGradient (F (n + 1)) x i) atTop (𝓝 (classicalGradient g x i)))
    (hcut : ∀ᵐ x ∂volumeOn U, ∀ᶠ n in atTop,
      χ n x = 1 ∧ classicalGradient (χ n) x = 0)
    (herr : ∀ n, eLpNorm (fun x => classicalGradient (F (n + 1)) x i -
        (χ n x * u.grad x i + u.toFun x * classicalGradient (χ n) x i)) 2 (volumeOn U) ≤ ε) :
    MemL2On U (fun x => classicalGradient g x i) ∧
      eLpNorm (fun x => classicalGradient g x i - u.grad x i) 2 (volumeOn U) ≤ ε := by
  apply memLp_and_error_of_ae_limit
    (f := fun n x => classicalGradient (F (n + 1)) x i)
    (w := fun n x => χ n x * u.grad x i + u.toFun x * classicalGradient (χ n) x i) hεTop
  · exact fun n => (continuous_classicalGradient_apply (hF (n + 1)) i).aestronglyMeasurable
  · exact fun n => ((hχ n).continuous.aestronglyMeasurable.mul
      (u.gradMemL2 i).aestronglyMeasurable).add
      (u.memL2.aestronglyMeasurable.mul
        (continuous_classicalGradient_apply (hχ n) i).aestronglyMeasurable)
  · exact u.gradMemL2 i
  · exact hpoint
  · filter_upwards [hcut] with x hx
    filter_upwards [hx] with n hn
    rw [hn.1, hn.2, Pi.zero_apply, one_mul, mul_zero, add_zero]
  · exact herr

private theorem weakGradient_of_local_smooth {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    {g : Vec d → ℝ} (hg : MemL2On U g) (hgD : GradMemL2On U (classicalGradient g))
    (hloc : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ f : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ EqOn f g V) :
    HasWeakGradientOn U g (classicalGradient g) := by
  refine Ch4Infra.hasWeakGradientOn_of_local hU
    (Ch4Infra.locallyIntegrableOn_of_memL2On hg)
    (fun i => Ch4Infra.locallyIntegrableOn_of_memL2On (hgD i)) ?_
  intro x hx
  obtain ⟨V, hV, hxV, hVU, f, hf, heq⟩ := hloc x hx
  exact ⟨V, hV, hxV, hVU,
    weakGradient_congr_on hV (HasWeakGradientOn.of_contDiff (hf.of_le (by simp)))
      heq (classicalGradient_eqOn_of_isOpen hV heq)⟩

private theorem exists_smooth_h1_of_local_approximants {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (u : H1Function U) {ε : ℝ≥0∞} (hεTop : ε ≠ ⊤)
    (K : ℕ → Set (Vec d)) (hKU : ∀ n, K n ⊆ U)
    (hcover : ∀ x ∈ U, ∃ n, x ∈ interior (K n))
    (χ F : ℕ → Vec d → ℝ) (g : Vec d → ℝ)
    (hχ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) (hF : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (F n))
    (hlocal : ∀ k n, k + 1 ≤ n → EqOn (F n) g (interior (K k)))
    (hcut : ∀ᵐ x ∂volumeOn U, ∀ᶠ n in atTop,
      χ n x = 1 ∧ classicalGradient (χ n) x = 0)
    (hpartialVal : ∀ n, eLpNorm (fun x => F (n + 1) x - χ n x * u.toFun x)
      2 (volumeOn U) ≤ ε)
    (hpartialGrad : ∀ n i, eLpNorm (fun x => classicalGradient (F (n + 1)) x i -
        (χ n x * u.grad x i + u.toFun x * classicalGradient (χ n) x i))
        2 (volumeOn U) ≤ ε) :
    ∃ v : H1Function U, ContDiffOn ℝ (⊤ : ℕ∞) v.toFun U ∧
      EqOn v.grad (classicalGradient v.toFun) U ∧
      eLpNorm (v.toFun - u.toFun) 2 (volumeOn U) ≤ ε ∧
      ∀ i, eLpNorm (fun x => v.grad x i - u.grad x i) 2 (volumeOn U) ≤ ε := by
  have hpoint := ae_tendsto_of_exhaustion hU hcover hlocal
  obtain ⟨hv, hval⟩ := memLp_and_error_value hεTop u hχ hF hpoint
    (hcut.mono fun _ hx => hx.mono fun _ hn => hn.1) hpartialVal
  have hb (i : Fin d) : MemL2On U (fun x => classicalGradient g x i) ∧
      eLpNorm (fun x => classicalGradient g x i - u.grad x i) 2 (volumeOn U) ≤ ε := by
    apply memLp_and_error_grad hεTop u hχ hF i _ hcut (fun n => hpartialGrad n i)
    apply ae_tendsto_of_exhaustion hU hcover
      (F := fun n x => classicalGradient (F n) x i) (g := fun x => classicalGradient g x i)
    intro k n hn x hx
    exact congrFun (classicalGradient_eqOn_of_isOpen isOpen_interior (hlocal k n hn) hx) i
  have hg : GradMemL2On U (classicalGradient g) := fun i => (hb i).1
  have hweak := weakGradient_of_local_smooth hU hv hg (fun x hx => by
    obtain ⟨k, hk⟩ := hcover x hx
    exact ⟨interior (K k), isOpen_interior, hk, interior_subset.trans (hKU k),
      F (k + 1), hF (k + 1), hlocal k (k + 1) le_rfl⟩)
  refine ⟨⟨g, classicalGradient g, hv, hg, hweak⟩, ?_, fun _ _ => rfl, hval, fun i => (hb i).2⟩
  intro x hx
  obtain ⟨k, hk⟩ := hcover x hx
  have he : F (k + 1) =ᶠ[𝓝 x] g :=
    Filter.Eventually.mono (isOpen_interior.mem_nhds hk) (hlocal k (k + 1) le_rfl)
  exact ((hF (k + 1)).contDiffAt.congr_of_eventuallyEq he.symm).contDiffWithinAt

/-- Every `H¹(U)` representative on an open set can be approximated in
value and gradient by a representative smooth on `U`. -/
theorem exists_smooth_h1_approx {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (u : H1Function U) {ε : ℝ≥0∞} (hε : 0 < ε) (hεTop : ε ≠ ⊤) :
    ∃ v : H1Function U, ContDiffOn ℝ (⊤ : ℕ∞) v.toFun U ∧
      EqOn v.grad (classicalGradient v.toFun) U ∧
      eLpNorm (v.toFun - u.toFun) 2 (volumeOn U) ≤ ε ∧
      ∀ i, eLpNorm (fun x => v.grad x i - u.grad x i) 2 (volumeOn U) ≤ ε := by
  classical
  obtain ⟨K, χ, hK, hKU, hKnext, hcover, hχ, hχs, hχone⟩ := exists_exhaustion_cutoffs hU
  have hKmono : Monotone K := monotone_nat_of_le_succ
    (fun n => (hKnext n).trans interior_subset)
  let ζ : ℕ → Vec d → ℝ
    | 0 => χ 0
    | n + 1 => χ (n + 1) - χ n
  let V : ℕ → Set (Vec d)
    | 0 => U
    | n + 1 => U \ K n
  have hV (n : ℕ) : IsOpen (V n) := by
    cases n with
    | zero => exact hU
    | succ n => exact hU.sdiff (hK n).isClosed
  have hVU (n : ℕ) : V n ⊆ U := by
    cases n with
    | zero => exact Subset.rfl
    | succ n => exact sdiff_subset
  have hζ (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ζ n) := by
    cases n with
    | zero => exact hχ 0
    | succ n => exact (hχ (n + 1)).sub (hχ n)
  have hζs (n : ℕ) : tsupport (ζ n) ⊆ K (n + 2) := by
    cases n with
    | zero => exact hχs 0
    | succ n =>
      apply closure_minimal _ (hK _).isClosed
      exact (Function.support_sub _ _).trans (union_subset
        ((subset_closure.trans (hχs (n + 1)))) (subset_closure.trans
          ((hχs n).trans (hKmono (by omega)))))
  have hζV (n : ℕ) : tsupport (ζ n) ⊆ V n := by
    intro x hx
    have hxU := hKU _ (hζs n hx)
    cases n with
    | zero => exact hxU
    | succ n =>
      refine ⟨hxU, fun hxK => ?_⟩
      have hxI : x ∈ interior (K (n + 1)) := hKnext n hxK
      have hzero : ζ (n + 1) =ᶠ[𝓝 x] (0 : Vec d → ℝ) := by
        filter_upwards [isOpen_interior.mem_nhds hxI] with y hy
        change χ (n + 1) y - χ n y = 0
        rw [hχone _ _ (hKmono (by omega) (interior_subset hy)),
          hχone _ _ (interior_subset hy), sub_self]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hx
  have hζcompact (n : ℕ) : HasCompactSupport (ζ n) :=
    (hK (n + 2)).of_isClosed_subset (isClosed_tsupport _) (hζs n)
  have hζsum (n : ℕ) : (∑ j ∈ range (n + 1), ζ j) = χ n := by
    induction n with
    | zero => simp [ζ]
    | succ n ih =>
      rw [sum_range_succ, ih]
      change χ n + (χ (n + 1) - χ n) = χ (n + 1)
      abel
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let w (n : ℕ) := (u.toW1pFunction.mulContDiffHasCompactSupport (hζ n) (hζcompact n)).toH1Function
  have hw (n : ℕ) : (w n).toFun = fun x => ζ n x * u.toFun x := by
    simp only [w, W1pFunction.toH1Function_toFun, W1pFunction.mulContDiffHasCompactSupport_toFun]
    rfl
  have hwg (n : ℕ) (x : Vec d) (i : Fin d) : (w n).grad x i =
      ζ n x * u.grad x i + u.toFun x * classicalGradient (ζ n) x i := by
    simp only [w, W1pFunction.toH1Function_grad, W1pFunction.mulContDiffHasCompactSupport_grad,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have ha (n : ℕ) := exists_supportedSmoothApproximation_in hU (hV n) (hVU n) (hζV n)
    (hζcompact n) (w n) (fun x _ hx => by
      rw [hw]
      change ζ n x * u.toFun x = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  choose a haV using ha
  let δ (n : ℕ) := ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  have hδ (n : ℕ) : 0 < δ n :=
    pos_iff_ne_zero.mpr (mul_ne_zero hε.ne' (pow_ne_zero _
      (ENNReal.inv_ne_zero.mpr (by norm_num))))
  have hm (n : ℕ) : ∃ m, eLpNorm ((a n).approx m - (w n).toFun) 2 (volumeOn U) ≤ δ n ∧
      ∀ i, eLpNorm (fun x => classicalGradient ((a n).approx m) x i - (w n).grad x i)
        2 (volumeOn U) ≤ δ n := by
    have h₁ := ((a n).tendsto_value.eventually (gt_mem_nhds (hδ n))).mono
      fun _ hm => hm.le
    have h₂ : ∀ i, ∀ᶠ m in atTop,
        eLpNorm (fun x => classicalGradient ((a n).approx m) x i - (w n).grad x i)
          2 (volumeOn U) ≤ δ n := fun i =>
      (((a n).tendsto_grad i).eventually (gt_mem_nhds (hδ n))).mono fun _ hm => hm.le
    exact (h₁.and (eventually_all.mpr h₂)).exists
  choose m hmval hmgrad using hm
  let f (n : ℕ) := (a n).approx (m n)
  let F (n : ℕ) (x : Vec d) := ∑ j ∈ range n, f j x
  let g (x : Vec d) := ∑ᶠ j, f j x
  have hf (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f n) := (a n).approx_smooth (m n)
  have hF (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (F n) :=
    ContDiff.sum (s := range n) (f := f) fun j _ => hf j
  have hFgrad (n : ℕ) (x : Vec d) (i : Fin d) :
      classicalGradient (F n) x i = ∑ j ∈ range n, classicalGradient (f j) x i := by
    simp only [F, classicalGradient_apply,
      fderiv_fun_sum (fun j (_ : j ∈ range n) => (hf j).differentiable (by simp) x),
      _root_.sum_apply]
  have hlocal (k n : ℕ) (hn : k + 1 ≤ n) : EqOn (F n) g (interior (K k)) := by
    intro x hx
    symm
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra hj'
    have hjn : n ≤ j := Nat.le_of_not_gt (fun h => hj' (mem_range.mpr h))
    have hjpos : 0 < j := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
    have hxK : x ∈ K j := hKmono (by omega) (interior_subset hx)
    exact hj (image_eq_zero_of_notMem_tsupport (fun h => (haV (j + 1) (m (j + 1)) h).2 hxK))
  have hsumw (n : ℕ) (x : Vec d) :
      (∑ j ∈ range (n + 1), (w j).toFun x) = χ n x * u.toFun x := by
    simp_rw [hw]
    rw [← sum_mul, ← Finset.sum_apply, hζsum]
  have hsumwGrad (n : ℕ) (x : Vec d) (i : Fin d) :
      (∑ j ∈ range (n + 1), (w j).grad x i) =
        χ n x * u.grad x i + u.toFun x * classicalGradient (χ n) x i := by
    simp_rw [hwg]
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← Finset.sum_apply, hζsum]
    congr 1
    rw [← hζsum]
    simp only [classicalGradient_apply, fderiv_sum
      (fun j (_ : j ∈ range (n + 1)) => (hζ j).differentiable (by simp) x),
      _root_.sum_apply]
  have hcut : ∀ᵐ x ∂volumeOn U, ∀ᶠ n in atTop,
      χ n x = 1 ∧ classicalGradient (χ n) x = 0 := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    obtain ⟨k, hk⟩ := hcover x hx
    filter_upwards [eventually_ge_atTop k] with n hn
    have he : χ n =ᶠ[𝓝 x] (fun _ => 1) :=
      Filter.Eventually.mono (isOpen_interior.mem_nhds hk) fun _ hy =>
        hχone _ _ (hKmono (by omega) (interior_subset hy))
    refine ⟨he.eq_of_nhds, ?_⟩
    funext i
    simp only [classicalGradient_apply, he.fderiv_eq, fderiv_const_apply, zero_apply,
      Pi.zero_apply]
  have hpartialVal (n : ℕ) : eLpNorm (fun x => F (n + 1) x - χ n x * u.toFun x)
      2 (volumeOn U) ≤ ε := by
    have he (x : Vec d) : F (n + 1) x - χ n x * u.toFun x =
        ∑ j ∈ range (n + 1), (f j x - (w j).toFun x) := by
      rw [sum_sub_distrib, hsumw]
    simp_rw [he]
    exact bounded_sum_of_errors (fun j x => f j x - (w j).toFun x) hmval _
  have hpartialGrad (n : ℕ) (i : Fin d) :
      eLpNorm (fun x => classicalGradient (F (n + 1)) x i -
        (χ n x * u.grad x i + u.toFun x * classicalGradient (χ n) x i))
        2 (volumeOn U) ≤ ε := by
    have he (x : Vec d) : classicalGradient (F (n + 1)) x i -
        (χ n x * u.grad x i + u.toFun x * classicalGradient (χ n) x i) =
          ∑ j ∈ range (n + 1), (classicalGradient (f j) x i - (w j).grad x i) := by
      rw [sum_sub_distrib, hsumwGrad, hFgrad]
    simp_rw [he]
    exact bounded_sum_of_errors
      (fun j x => classicalGradient (f j) x i - (w j).grad x i) (fun j => hmgrad j i) _
  exact exists_smooth_h1_of_local_approximants hU u hεTop K hKU hcover χ F g
    hχ hF hlocal hcut hpartialVal hpartialGrad

/-- Meyers–Serrin approximation with convergence of the values and the
Euclidean length of the weak-gradient difference in `L²(U)`. -/
theorem exists_smooth_h1_approx_sequence {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (u : H1Function U) :
    ∃ v : ℕ → H1Function U, (∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (v n).toFun U) ∧
      (∀ n, EqOn (v n).grad (classicalGradient (v n).toFun) U) ∧
      Tendsto (fun n => eLpNorm ((v n).toFun - u.toFun) 2 (volumeOn U)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm ((v n).grad x - u.grad x))
        2 (volumeOn U)) atTop (𝓝 0) := by
  have h (n : ℕ) := exists_smooth_h1_approx hU u (ε := (2⁻¹ : ℝ≥0∞) ^ n)
    (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n)
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)))
  choose v hs hgrad hval hcoord using h
  have ht : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num))
  refine ⟨v, hs, hgrad, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) hval, ?_⟩
  apply tendsto_eLpNorm_vecEuclideanNorm_sub_zero_of_coordinate (by norm_num)
  · exact fun n i => ((v n).gradMemL2 i).aestronglyMeasurable.sub
      (u.gradMemL2 i).aestronglyMeasurable
  · intro i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
      (fun n => hcoord n i)

end IsotropicDrift.Foundations.SobolevAdapt
