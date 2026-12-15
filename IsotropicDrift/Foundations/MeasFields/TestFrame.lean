/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.OpenFamily
public import IsotropicDrift.Foundations.RoughDrift.Principal
public import PDEFoundation.Sobolev.H1.ZeroBoundaryRepresentative
public import PDEFoundation.Sobolev.W1p.ZeroBoundary
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A measurable frame of test functions on a random open set

Let `B₀` be a bounded open set and `U ω ⊆ B₀` a measurable family of open sets.  There are
countably many Borel maps `e n : Ω → H¹₀(B₀)`, each `e n ω` the graph of a smooth function
compactly supported in `U ω`, whose closure contains every such graph.  The zero extensions of the
`H¹₀(U ω)` functions therefore lie in the closed span of the `e n ω`.
-/

public section

open PDE MeasureTheory Set Filter TopologicalSpace
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

open RoughDrift

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {B0 : Set (PDE.Vec d)}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- The graphs, in `H¹₀(B₀)`, of the smooth functions compactly supported in `S` (and in `B₀`). -/
@[expose] def testGraphSet (hB0 : IsOpen B0) (S : Set (PDE.Vec d)) :
    Set (Rellich.H10HilbertGraph hB0) :=
  {z | ∃ (φ : PDE.Vec d → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) (h2 : HasCompactSupport φ)
    (h3 : tsupport φ ⊆ B0), tsupport φ ⊆ S ∧
      z = toH10HilbertGraph hB0 (H10Function.ofContDiff hB0 h1 h2 h3)}

/-- Test graphs are monotone in the support set. -/
theorem testGraphSet_mono (hB0 : IsOpen B0) {S T : Set (PDE.Vec d)} (h : S ⊆ T) :
    testGraphSet hB0 S ⊆ testGraphSet hB0 T := by
  rintro z ⟨φ, h1, h2, h3, hS, rfl⟩
  exact ⟨φ, h1, h2, h3, hS.trans h, rfl⟩

private theorem zero_mem_testGraphSet (hB0 : IsOpen B0) (S : Set (PDE.Vec d)) :
    ∃ z, z ∈ testGraphSet hB0 S := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : PDE.Vec d => (0 : ℝ)) := contDiff_const
  have h2 : HasCompactSupport (fun _ : PDE.Vec d => (0 : ℝ)) := HasCompactSupport.zero
  have h3 : tsupport (fun _ : PDE.Vec d => (0 : ℝ)) = ∅ := by
    rw [tsupport_eq_empty_iff]
    rfl
  exact ⟨_, _, h1, h2, h3 ▸ empty_subset B0, h3 ▸ empty_subset S, rfl⟩

/-- The zero boundary energy space of a bounded open set is second countable. -/
theorem secondCountableTopology_h10HilbertGraph (hB0 : IsOpen B0) :
    SecondCountableTopology (Rellich.H10HilbertGraph hB0) := by
  let : SecondCountableTopology (H1HilbertAmbient B0) := inferInstance
  let : SecondCountableTopology (H1HilbertGraph B0) :=
    inferInstanceAs (SecondCountableTopology ↥(h1HilbertSubmodule B0))
  exact inferInstanceAs
    (SecondCountableTopology ↥(Rellich.h10HilbertClosedSubmodule hB0).toSubmodule)

/-- **The measurable test frame** of a random open set. -/
theorem exists_testFrame (hB0 : IsOpen B0) [MeasurableSpace (Rellich.H10HilbertGraph hB0)]
    {U : Ω → Set (PDE.Vec d)} (hU : MeasOpenSet U) :
    ∃ e : ℕ → Ω → Rellich.H10HilbertGraph hB0, (∀ n, Measurable (e n)) ∧
      (∀ n ω, e n ω ∈ testGraphSet hB0 (U ω)) ∧
      ∀ ω, testGraphSet hB0 (U ω) ⊆ closure (range fun n => e n ω) := by
  classical
  have := secondCountableTopology_h10HilbertGraph hB0
  set Idx := Finset ((Fin d → ℚ) × (Fin d → ℚ)) with hIdx
  set K : Idx → Set (PDE.Vec d) := fun k => ⋃ p ∈ k, ratBox p.1 p.2 with hK
  have hdense : ∀ k : Idx, ∃ t : ℕ → Rellich.H10HilbertGraph hB0,
      (∀ m, t m ∈ testGraphSet hB0 (K k)) ∧ testGraphSet hB0 (K k) ⊆ closure (range t) := by
    intro k
    have : Nonempty (testGraphSet hB0 (K k)) := by
      obtain ⟨z, hz⟩ := zero_mem_testGraphSet hB0 (K k)
      exact ⟨⟨z, hz⟩⟩
    refine ⟨fun m => (denseSeq (testGraphSet hB0 (K k)) m).1,
      fun m => (denseSeq (testGraphSet hB0 (K k)) m).2, fun z hz => ?_⟩
    have h := denseRange_denseSeq (testGraphSet hB0 (K k)) ⟨z, hz⟩
    have h2 := map_mem_closure (t := range fun m => (denseSeq (testGraphSet hB0 (K k)) m).1)
      continuous_subtype_val h (fun y hy => by
        obtain ⟨m, rfl⟩ := hy
        exact ⟨m, rfl⟩)
    exact h2
  choose t htmem htdense using hdense
  obtain ⟨c, hc⟩ := exists_surjective_nat (Idx × ℕ)
  have hKU : ∀ k : Idx, MeasurableSet {ω | K k ⊆ U ω} := by
    intro k
    have : {ω | K k ⊆ U ω} = ⋂ p ∈ k, {ω | ratBox p.1 p.2 ⊆ U ω} := by
      ext ω
      simp only [hK, mem_ofPred_eq, iUnion_subset_iff, mem_iInter]
    rw [this]
    exact Finset.measurableSet_biInter k fun p _ => hU.measurableSet_ratBox_subset p.1 p.2
  obtain ⟨z0, hz0⟩ : ∃ z0 : Rellich.H10HilbertGraph hB0, ∀ S, z0 ∈ testGraphSet hB0 S := by
    have h3 : tsupport (fun _ : PDE.Vec d => (0 : ℝ)) = ∅ := by
      rw [tsupport_eq_empty_iff]
      rfl
    refine ⟨toH10HilbertGraph hB0 (H10Function.ofContDiff hB0 (f := fun _ => 0) contDiff_const
      HasCompactSupport.zero (h3 ▸ empty_subset B0)), fun S => ?_⟩
    exact ⟨_, _, _, _, h3 ▸ empty_subset S, rfl⟩
  refine ⟨fun n ω => if K (c n).1 ⊆ U ω then t (c n).1 (c n).2 else z0,
    fun n => Measurable.ite (hKU _) measurable_const measurable_const, fun n ω => ?_,
    fun ω z hz => ?_⟩
  · change (if K (c n).1 ⊆ U ω then t (c n).1 (c n).2 else z0) ∈ testGraphSet hB0 (U ω)
    split_ifs with h
    · exact testGraphSet_mono hB0 h (htmem _ _)
    · exact hz0 _
  obtain ⟨φ, h1, h2, h3, hS, rfl⟩ := hz
  -- cover the support by finitely many rational boxes inside `U ω`
  set P := {p : (Fin d → ℚ) × (Fin d → ℚ) // ratBox p.1 p.2 ⊆ U ω} with hP
  set O : P → Set (PDE.Vec d) := fun p =>
    Set.pi univ fun i => Ioo ((p.1.1 i : ℝ)) ((p.1.2 i : ℝ)) with hO
  have hOopen : ∀ p, IsOpen (O p) := fun p => isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hcover : tsupport φ ⊆ ⋃ p, O p := by
    intro x hx
    obtain ⟨a, b, hmem, hsub⟩ := exists_ratBox_mem_subset (hU.isOpen ω) (hS hx)
    exact mem_iUnion.2 ⟨⟨(a, b), hsub⟩, fun i _ => hmem i⟩
  obtain ⟨s, hs⟩ := h2.isCompact.elim_finite_subcover O hOopen hcover
  set k : Idx := s.image Subtype.val with hk
  have hkU : K k ⊆ U ω := by
    refine iUnion₂_subset fun p hp => ?_
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    exact q.2
  have hsk : tsupport φ ⊆ K k := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hs hx)
    refine mem_iUnion₂.2 ⟨p.1, Finset.mem_image_of_mem _ hp, ?_⟩
    exact ⟨fun i => (hxp i (mem_univ i)).1.le, fun i => (hxp i (mem_univ i)).2.le⟩
  have hz : toH10HilbertGraph hB0 (H10Function.ofContDiff hB0 h1 h2 h3) ∈
      testGraphSet hB0 (K k) := ⟨φ, h1, h2, h3, hsk, rfl⟩
  refine closure_mono ?_ (htdense k hz)
  rintro _ ⟨m, rfl⟩
  obtain ⟨n, hn⟩ := hc (k, m)
  refine ⟨n, ?_⟩
  change (if K (c n).1 ⊆ U ω then t (c n).1 (c n).2 else z0) = t k m
  rw [hn]
  exact ite_eq_left hkU

/-! ### Zero extensions -/

/-- The Euclidean norm is at most the sum of the absolute values of the coordinates. -/
private theorem vecEuclideanNorm_le_sum_norm (v : PDE.Vec d) :
    vecEuclideanNorm v ≤ ∑ i, ‖v i‖ := by
  have h0 : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : vecNormSq v ≤ (∑ i, ‖v i‖) ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i => ‖v i‖) fun _ _ => norm_nonneg _
    simp only [Real.norm_eq_abs, sq_abs] at h
    simpa only [vecNormSq, vecDot, ← pow_two, Real.norm_eq_abs] using h
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq h0)

/-- The gradient of a smooth function, as a Euclidean vector field. -/
private theorem coeFn_h10Gradient_ofContDiff (hB0 : IsOpen B0) {φ : PDE.Vec d → ℝ}
    (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) (h2 : HasCompactSupport φ) (h3 : tsupport φ ⊆ B0) :
    ⇑(h10Gradient hB0 (toH10HilbertGraph hB0 (H10Function.ofContDiff hB0 h1 h2 h3)))
      =ᵐ[volume.restrict B0]
        toHilbertVecField (H10Function.ofContDiff hB0 h1 h2 h3).toH1Function.grad := by
  rw [h10Gradient_toH10HilbertGraph]
  exact (H10Function.ofContDiff hB0 h1 h2 h3).toH1Function.gradMemL2.coeFn_toHilbertVectorLp

private theorem coeFn_h10Value_ofContDiff (hB0 : IsOpen B0) {φ : PDE.Vec d → ℝ}
    (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) (h2 : HasCompactSupport φ) (h3 : tsupport φ ⊆ B0) :
    ⇑(h10Value hB0 (toH10HilbertGraph hB0 (H10Function.ofContDiff hB0 h1 h2 h3)))
      =ᵐ[volume.restrict B0] φ := by
  rw [h10Value_toH10HilbertGraph]
  exact (H10Function.ofContDiff hB0 h1 h2 h3).toH1Function.memL2.coeFn_toLp

/-- Restricted norms of functions vanishing off `U ⊆ B₀`. -/
private theorem eLpNorm_restrict_eq_of_support {E : Type*} [NormedAddCommGroup E]
    {U : Set (PDE.Vec d)} (hU : MeasurableSet U) (hUB : U ⊆ B0) {f g : PDE.Vec d → E}
    (h : ∀ x, f x = U.indicator g x) (p : ℝ≥0∞) :
    eLpNorm f p (volume.restrict B0) = eLpNorm g p (volume.restrict U) := by
  rw [show f = U.indicator g from funext h, eLpNorm_indicator_eq_eLpNorm_restrict hU,
    Measure.restrict_restrict_of_subset hUB]

/-- **Zero extension.** A function of `H¹₀(U)`, `U ⊆ B₀` open, extends by zero to an element of
`H¹₀(B₀)` which lies in the closure of the test graphs of `U`. -/
theorem exists_zeroExtension (hB0 : IsOpen B0) {U : Set (PDE.Vec d)} (hU : IsOpen U)
    (hUB : U ⊆ B0) (u : W1pFunction U 2) (hu : u.HasSupportedSmoothApproximation) :
    ∃ w : Rellich.H10HilbertGraph hB0, w ∈ closure (testGraphSet hB0 U) ∧
      ⇑(h10Value hB0 w) =ᵐ[volume.restrict B0] U.indicator u.toFun ∧
      ⇑(h10Gradient hB0 w) =ᵐ[volume.restrict B0] U.indicator (toHilbertVecField u.grad) := by
  classical
  obtain ⟨a⟩ := hu
  have hUm := hU.measurableSet
  set z : ℕ → Rellich.H10HilbertGraph hB0 := fun n =>
    toH10HilbertGraph hB0 (H10Function.ofContDiff hB0 (a.approx_smooth n)
      (a.approx_hasCompactSupport n) ((a.approx_tsupport_subset n).trans hUB)) with hz
  have hzmem : ∀ n, z n ∈ testGraphSet hB0 U := fun n =>
    ⟨_, a.approx_smooth n, a.approx_hasCompactSupport n,
      (a.approx_tsupport_subset n).trans hUB, a.approx_tsupport_subset n, rfl⟩
  -- the limit classes
  have hvalU : MemLp (U.indicator u.toFun) 2 (volume.restrict B0) := by
    change eLpNorm (U.indicator u.toFun) 2 (volume.restrict B0) < ∞
    rw [eLpNorm_restrict_eq_of_support hUm hUB (fun _ => rfl)]
    exact u.memLp
  have hgradMem : MemLp (toHilbertVecField u.grad) 2 (volume.restrict U) :=
    (gradMemLpOn_iff_memLp_toHilbertVecField.mp u.gradMemLp)
  have hgradU : MemLp (U.indicator (toHilbertVecField u.grad)) 2 (volume.restrict B0) := by
    change eLpNorm (U.indicator (toHilbertVecField u.grad)) 2 (volume.restrict B0) < ∞
    rw [eLpNorm_restrict_eq_of_support hUm hUB (fun _ => rfl)]
    exact hgradMem
  set V := hvalU.toLp _ with hV
  set G := hgradU.toLp _ with hG
  -- convergence of the values
  have hval : Tendsto (fun n => h10Value hB0 (z n)) atTop (𝓝 V) := by
    have h : ∀ n, h10Value hB0 (z n) = (show MemLp (a.approx n) 2 (volume.restrict B0) from
        (H10Function.ofContDiff hB0 (a.approx_smooth n) (a.approx_hasCompactSupport n)
          ((a.approx_tsupport_subset n).trans hUB)).toH1Function.memL2).toLp (a.approx n) :=
      fun n => h10Value_toH10HilbertGraph hB0 _
    simp only [h]
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2 ?_
    refine a.tendsto_value.congr fun n => ?_
    symm
    refine eLpNorm_restrict_eq_of_support hUm hUB (fun x => ?_) 2
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, Pi.sub_apply, Pi.sub_apply, indicator_of_mem hx]
    · have h0 : a.approx n x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hx (a.approx_tsupport_subset n hm)
      rw [indicator_of_notMem hx, Pi.sub_apply, indicator_of_notMem hx, h0, sub_zero]
  -- convergence of the gradients
  have hgrad : Tendsto (fun n => h10Gradient hB0 (z n)) atTop (𝓝 G) := by
    set Z : ℕ → H10Function B0 := fun n => H10Function.ofContDiff hB0 (a.approx_smooth n)
      (a.approx_hasCompactSupport n) ((a.approx_tsupport_subset n).trans hUB) with hZ
    have hZm : ∀ n, MemLp (toHilbertVecField (Z n).toH1Function.grad) 2 (volume.restrict B0) :=
      fun n => gradMemLpOn_iff_memLp_toHilbertVecField.mp (Z n).toH1Function.gradMemL2
    have h : ∀ n, h10Gradient hB0 (z n) = (hZm n).toLp _ := by
      intro n
      refine Lp.ext ?_
      exact (coeFn_h10Gradient_ofContDiff hB0 _ _ _).trans (hZm n).coeFn_toLp.symm
    simp only [h]
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2 ?_
    -- bound by the coordinate errors
    set err : ℕ → Fin d → PDE.Vec d → ℝ := fun n i x =>
      (fderiv ℝ (a.approx n) x) (basisVec i) - u.grad x i with herr
    have hbound : ∀ n, eLpNorm (toHilbertVecField (Z n).toH1Function.grad -
        U.indicator (toHilbertVecField u.grad)) 2 (volume.restrict B0) ≤
        ∑ i, eLpNorm (err n i) 2 (volume.restrict U) := by
      intro n
      have heq : eLpNorm (toHilbertVecField (Z n).toH1Function.grad -
          U.indicator (toHilbertVecField u.grad)) 2 (volume.restrict B0) =
          eLpNorm (fun x => toHilbertVecField (Z n).toH1Function.grad x -
            toHilbertVecField u.grad x) 2 (volume.restrict U) := by
        refine eLpNorm_restrict_eq_of_support hUm hUB (fun x => ?_) 2
        by_cases hx : x ∈ U
        · rw [Pi.sub_apply, indicator_of_mem hx, indicator_of_mem hx]
        · have h0 : (Z n).toH1Function.grad x = 0 := by
            have hf : fderiv ℝ (a.approx n) x = 0 :=
              fderiv_of_notMem_tsupport ℝ fun hm => hx (a.approx_tsupport_subset n hm)
            funext i
            change (fderiv ℝ (a.approx n) x) (basisVec i) = 0
            rw [hf, zero_apply]
          rw [Pi.sub_apply, indicator_of_notMem hx, indicator_of_notMem hx, sub_zero]
          change Vec.toHilbertVec ((Z n).toH1Function.grad x) = 0
          rw [h0]
          rfl
      rw [heq]
      have hdiff : GradMemLpOn U 2 (fun x i => err n i x) := fun i => by
        have hm : MemLp (fun x => (fderiv ℝ (a.approx n) x) (basisVec i)) 2
            (volume.restrict U) :=
          (((a.approx_smooth n).continuous_fderiv (by simp)).clm_apply
            continuous_const).memLp_of_hasCompactSupport
            ((a.approx_hasCompactSupport n).fderiv_apply ℝ (basisVec i))
        exact hm.sub (u.gradMemLp i)
      have hcomp : ∀ i, AEStronglyMeasurable (err n i) (volume.restrict U) := fun i =>
        (hdiff i).aestronglyMeasurable
      have hae : AEStronglyMeasurable (fun x => toHilbertVecField (Z n).toH1Function.grad x -
          toHilbertVecField u.grad x) (volume.restrict U) :=
        (gradMemLpOn_iff_memLp_toHilbertVecField.mp hdiff).aestronglyMeasurable
      refine (eLpNorm_mono_real (g := fun x => ∑ i, ‖err n i x‖) hae fun x => ?_).trans ?_
      · have hsub : toHilbertVecField (Z n).toH1Function.grad x - toHilbertVecField u.grad x =
            toHilbertVecField (fun y i => err n i y) x := rfl
        rw [hsub, norm_toHilbertVecField_apply]
        exact vecEuclideanNorm_le_sum_norm _
      · have hfun : (fun x => ∑ i, ‖err n i x‖) = ∑ i, fun x => ‖err n i x‖ := by
          funext x
          rw [Finset.sum_apply]
        rw [hfun]
        refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (eLpNorm_norm (err n i) (hcomp i)).le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hbound
    have h0 := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => a.tendsto_grad i
    rwa [Finset.sum_const_zero] at h0
  -- the graphs converge
  have hcauchy : CauchySeq z := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.1 hval.cauchySeq (ε / 2) (by positivity)
    obtain ⟨N2, hN2⟩ := Metric.cauchySeq_iff.1 hgrad.cauchySeq (ε / 2) (by positivity)
    refine ⟨max N1 N2, fun m hm n hn => ?_⟩
    have h1 := hN1 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have h2 := hN2 m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    rw [dist_eq_norm] at h1 h2 ⊢
    have hsq := norm_sq_h10HilbertGraph hB0 (z m - z n)
    rw [map_sub, map_sub] at hsq
    have hle : ‖z m - z n‖ ^ 2 < ε ^ 2 := by
      rw [hsq]
      have e1 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
      have e2 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
      have he : (ε / 2) ^ 2 + (ε / 2) ^ 2 ≤ ε ^ 2 := by
        have : (ε / 2) ^ 2 + (ε / 2) ^ 2 = ε ^ 2 / 2 := by ring
        rw [this]
        exact half_le_self (sq_nonneg ε)
      linarith only [e1, e2, he]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hle
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨w, mem_closure_of_tendsto hw (Eventually.of_forall hzmem), ?_, ?_⟩
  · have h : h10Value hB0 w = V :=
      tendsto_nhds_unique (((h10Value hB0).continuous.tendsto w).comp hw) hval
    rw [h]
    exact hvalU.coeFn_toLp
  · have h : h10Gradient hB0 w = G :=
      tendsto_nhds_unique (((h10Gradient hB0).continuous.tendsto w).comp hw) hgrad
    rw [h]
    exact hgradU.coeFn_toLp

end IsotropicDrift.Foundations.MeasFields
