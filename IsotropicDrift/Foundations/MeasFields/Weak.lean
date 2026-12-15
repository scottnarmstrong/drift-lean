/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Vector
public import PDEFoundation.Sobolev.WeakDerivative
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurability from test integrals, and weak derivatives

A family `f ω` of functions locally integrable on an open set `U` has a jointly measurable version
on `U` as soon as the integrals `∫_U f ω φ` against all smooth compactly supported `φ` are
measurable.  Consequently weak gradients and weak divergences of measurable random fields are
measurable random fields.
-/

public section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal Manifold

namespace IsotropicDrift.Foundations.MeasFields

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {U : Set (PDE.Vec d)}

/-- Smooth functions with values in `[0, 1]`, supported in a fixed compact subset of `U`, which
converge pointwise to the indicator of a compact set `Q ⊆ U`. -/
theorem exists_smooth_tendsto_indicator {Q : Set (PDE.Vec d)} (hQ : IsCompact Q)
    (hU : IsOpen U) (hQU : Q ⊆ U) :
    ∃ L : Set (PDE.Vec d), IsCompact L ∧ L ⊆ U ∧ ∃ φ : ℕ → PDE.Vec d → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ L) ∧ (∀ n x, ‖φ n x‖ ≤ 1) ∧
      ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (Q.indicator (fun _ => (1 : ℝ)) x)) := by
  obtain ⟨δ, hδ, hsub⟩ := hQ.exists_cthickening_subset_open hU hQU
  set r : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1) with hr
  have hrpos : ∀ n, 0 < r n := fun n => by positivity
  have hrle : ∀ n, r n ≤ δ := fun n => by
    refine div_le_self hδ.le ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [this]
  have hex := fun n => exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, PDE.Vec d)
    (isOpen_thickening (δ := r n) (E := Q)).isClosed_compl hQ.isClosed
    (disjoint_compl_left_iff_subset.2 (self_subset_thickening (hrpos n) Q))
  choose η h0 h1 h01 using hex
  have hsupp : ∀ n, tsupport (η n) ⊆ cthickening δ Q := fun n => by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    have hxt : x ∈ thickening (r n) Q := by
      by_contra hn
      exact hx (h0 n hn)
    exact cthickening_mono (hrle n) Q (thickening_subset_cthickening _ _ hxt)
  refine ⟨cthickening δ Q, hQ.cthickening, hsub, fun n => η n,
    fun n => (η n).contMDiff.contDiff, fun n => ?_, hsupp, fun n x => ?_, fun x => ?_⟩
  · exact IsCompact.of_isClosed_subset hQ.cthickening (isClosed_tsupport _) (hsupp n)
  · rw [Real.norm_eq_abs, abs_of_nonneg (h01 n x).1]
    exact (h01 n x).2
  · by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx]
      exact tendsto_const_nhds.congr fun n => (h1 n hx).symm
    · rw [indicator_of_notMem hx]
      have hev : ∀ᶠ n in atTop, x ∉ thickening (r n) Q := by
        have hrlim : Tendsto r atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
          rw [mul_zero] at this
          exact this.congr fun n => by rw [hr, mul_one_div]
        have hdisj : x ∉ closure Q := by rwa [hQ.isClosed.closure_eq]
        obtain ⟨ε, hε, hnot⟩ : ∃ ε > 0, x ∉ thickening ε Q := by
          by_contra hcon
          push Not at hcon
          refine hdisj (Metric.mem_closure_iff.2 fun ε hε => ?_)
          exact mem_thickening_iff.1 (hcon ε hε)
        filter_upwards [hrlim.eventually_lt_const hε] with n hn h
        exact hnot (thickening_mono hn.le Q h)
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (h0 n hn).symm)

/-- Measurability of the test integrals implies measurability of the integral over a compact
subset of `U`. -/
theorem measurable_setIntegral_of_testIntegrals (hU : IsOpen U) {f : Ω → PDE.Vec d → ℝ}
    (hf : ∀ ω, LocallyIntegrableOn (f ω) U)
    (h : ∀ φ : PDE.Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Measurable fun ω => ∫ x in U, f ω x * φ x)
    {Q : Set (PDE.Vec d)} (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    Measurable fun ω => ∫ x in Q, f ω x := by
  obtain ⟨L, hL, hLU, φ, hφ, hφc, hφs, hφb, hφlim⟩ := exists_smooth_tendsto_indicator hQ hU hQU
  refine measurable_of_tendsto_metrizable (f := fun n ω => ∫ x in U, f ω x * φ n x)
    (fun n => h (φ n) (hφ n) (hφc n) ((hφs n).trans hLU)) (tendsto_pi_nhds.2 fun ω => ?_)
  have hfL : IntegrableOn (f ω) L := (hf ω).integrableOn_compact_subset hLU hL
  have hbound : Integrable (L.indicator fun x => ‖f ω x‖) (volume.restrict U) :=
    (IntegrableOn.integrable_indicator (Integrable.norm hfL) hL.measurableSet).restrict
  have hlim : Tendsto (fun n => ∫ x in U, f ω x * φ n x) atTop
      (𝓝 (∫ x in U, Q.indicator (f ω) x)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hbound (fun n => ?_) ?_
    · exact (hf ω).aestronglyMeasurable.mul (hφ n).continuous.aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ L
      · rw [indicator_of_mem hx, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hφb n x)
      · rw [indicator_of_notMem hx,
          image_eq_zero_of_notMem_tsupport (fun hmem => hx (hφs n hmem)), mul_zero, norm_zero]
    · refine Eventually.of_forall fun x => ?_
      have hval : Q.indicator (f ω) x = f ω x * Q.indicator (fun _ => (1 : ℝ)) x := by
        by_cases hx : x ∈ Q
        · rw [indicator_of_mem hx, indicator_of_mem hx, mul_one]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
      rw [hval]
      exact (hφlim x).const_mul _
  rwa [setIntegral_indicator hQ.measurableSet, inter_eq_right.2 hQU] at hlim

/-- **The test function criterion.** -/
theorem hasMeasVersion_restrict_of_testIntegrals (hU : IsOpen U) {f : Ω → PDE.Vec d → ℝ}
    (hf : ∀ ω, LocallyIntegrableOn (f ω) U)
    (h : ∀ φ : PDE.Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Measurable fun ω => ∫ x in U, f ω x * φ x) :
    HasMeasVersion (volume.restrict U) f := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ((Fin d → ℚ) × (Fin d → ℚ))
  set S : ℕ → Set (PDE.Vec d) := fun n =>
    if ratBox (e n).1 (e n).2 ⊆ U then ratBox (e n).1 (e n).2 else ∅ with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n => by
    simp only [hS]
    split_ifs
    · exact measurableSet_ratBox _ _
    · exact MeasurableSet.empty
  have hSU : ⋃ n, S n = U := by
    refine Subset.antisymm (iUnion_subset fun n => ?_) fun x hx => ?_
    · simp only [hS]
      split_ifs with hsub
      · exact hsub
      · exact empty_subset _
    · obtain ⟨a, b, hmem, hsub⟩ := exists_ratBox_mem_subset hU hx
      obtain ⟨n, hn⟩ := he (a, b)
      refine mem_iUnion.2 ⟨n, ?_⟩
      simp only [hS, hn, ite_eq_left hsub]
      exact ⟨fun i => (hmem i).1.le, fun i => (hmem i).2.le⟩
  rw [← hSU]
  refine HasMeasVersion.iUnion hSm fun n => ?_
  simp only [hS]
  split_ifs with hsub
  swap
  · rw [Measure.restrict_empty]
    obtain ⟨G, hG⟩ : ∃ G : Ω × PDE.Vec d → ℝ, Measurable G := ⟨fun _ => 0, measurable_const⟩
    exact ⟨G, hG, fun ω => by simp [Filter.EventuallyEq]⟩
  set Q := ratBox (e n).1 (e n).2 with hQ
  have hQm : MeasurableSet Q := measurableSet_ratBox _ _
  have hQc : IsCompact Q := isCompact_ratBox _ _
  have hg : MeasField (fun ω => Q.indicator (f ω)) := by
    refine measField_of_ratBox (fun ω => ?_) fun a b => ?_
    · exact (((hf ω).integrableOn_compact_subset hsub hQc).integrable_indicator
        hQm).locallyIntegrable
    · have heq : (fun ω => ∫ x in ratBox a b, Q.indicator (f ω) x) =
          fun ω => ∫ x in ratBox a b ∩ Q, f ω x := by
        funext ω
        exact setIntegral_indicator hQm
      rw [heq]
      refine measurable_setIntegral_of_testIntegrals hU hf h ?_
        (inter_subset_right.trans hsub)
      exact (isCompact_ratBox a b).inter_right hQc.isClosed
  exact (hg.hasMeasVersion.restrict Q).congr fun ω => indicator_ae_eq_restrict hQm

/-! ### Weak gradients -/

/-- A weak gradient on an open set of a field with a measurable version has a measurable
version. -/
theorem hasMeasVersion_weakGradient (hU : IsOpen U) {F : Ω → PDE.Vec d → ℝ}
    {DF : Ω → PDE.Vec d → PDE.Vec d} (hF : HasMeasVersion (volume.restrict U) F)
    (hD : ∀ ω i, LocallyIntegrableOn (fun x => DF ω x i) U)
    (hw : ∀ ω, PDE.HasWeakGradientOn U (F ω) (DF ω)) :
    HasMeasVersion (volume.restrict U) DF := by
  refine HasMeasVersion.pi_iff.2 fun i => ?_
  refine hasMeasVersion_restrict_of_testIntegrals hU (fun ω => hD ω i) fun φ hφ hφc hφs => ?_
  have heq : (fun ω => ∫ x in U, DF ω x i * φ x) =
      fun ω => -∫ x in U, F ω x * (fderiv ℝ φ x) (PDE.basisVec i) := by
    funext ω
    rw [hw ω i φ hφ hφc hφs, neg_neg]
  rw [heq]
  have hder : Continuous fun x => (fderiv ℝ φ x) (PDE.basisVec i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hF.mul (HasMeasVersion.of_deterministic
    hder.aemeasurable)).measurable_integral.neg

/-- The global weak gradient of a measurable random field is a measurable random vector field. -/
theorem MeasField.weakGradient {F : Ω → PDE.Vec d → ℝ} {DF : Ω → PDE.Vec d → PDE.Vec d}
    (hF : MeasField F) (hD : ∀ ω i, LocallyIntegrable (fun x => DF ω x i) volume)
    (hw : ∀ ω, PDE.HasWeakGradientOn univ (F ω) (DF ω)) : MeasVecField DF := by
  have h := hasMeasVersion_weakGradient (U := univ) isOpen_univ
    (F := F) (DF := DF) (by rw [Measure.restrict_univ]; exact hF.hasMeasVersion)
    (fun ω i => (hD ω i).locallyIntegrableOn univ) hw
  rw [Measure.restrict_univ] at h
  exact MeasVecField.of_hasMeasVersion h hD

/-- A weak divergence (`∫ D φ = -∫ J · ∇φ` for all test functions) of a field with a measurable
version has a measurable version. -/
theorem hasMeasVersion_weakDivergence (hU : IsOpen U) {J : Ω → PDE.Vec d → PDE.Vec d}
    {D : Ω → PDE.Vec d → ℝ} (hJ : HasMeasVersion (volume.restrict U) J)
    (hD : ∀ ω, LocallyIntegrableOn (D ω) U)
    (hw : ∀ ω, ∀ φ : PDE.Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ x in U, D ω x * φ x =
        -∫ x in U, PDE.vecDot (J ω x) (fun i => fderiv ℝ φ x (PDE.basisVec i))) :
    HasMeasVersion (volume.restrict U) D := by
  refine hasMeasVersion_restrict_of_testIntegrals hU hD fun φ hφ hφc hφs => ?_
  have heq : (fun ω => ∫ x in U, D ω x * φ x) =
      fun ω => -∫ x in U, PDE.vecDot (J ω x) (fun i => fderiv ℝ φ x (PDE.basisVec i)) :=
    funext fun ω => hw ω φ hφ hφc hφs
  rw [heq]
  have hder : Continuous fun x => (fun i => fderiv ℝ φ x (PDE.basisVec i) : PDE.Vec d) :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hJ.vecDot (HasMeasVersion.of_deterministic
    hder.aemeasurable)).measurable_integral.neg

end IsotropicDrift.Foundations.MeasFields
