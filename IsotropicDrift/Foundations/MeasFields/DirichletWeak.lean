/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.TestFrame
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.WellPosed

/-!
# The Dirichlet problem on an open subset as a weak problem on a fixed energy space

For an open set `U` inside an open set `B₀`, the problem `IsDirichletSolution U A F s g Dg u Du`
is rewritten on `H¹₀(B₀)`: the coefficient is extended by the identity off `U`, the zero extension
`w` of `u - g` satisfies `∫_{B₀} Ã ∇w · ∇ψ = load ψ` for every smooth `ψ` compactly supported in
`U`, where the load only involves the data on `U`.  All statements here are deterministic.
-/

public section

open PDE MeasureTheory Set Filter
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

open RoughDrift Construction
open scoped RoughDrift

variable {d : ℕ} {B0 U : Set (PDE.Vec d)} {A : PDE.Vec d → PDE.Mat d} {κ M : ℝ}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

open scoped Classical in
/-- The coefficient `A` on `U`, the identity elsewhere. -/
@[expose] noncomputable def extCoeff (U : Set (PDE.Vec d)) (A : PDE.Vec d → PDE.Mat d) :
    PDE.Vec d → PDE.Mat d :=
  fun x => if x ∈ U then A x else 1

/-- The extended coefficient on `U`. -/
theorem extCoeff_of_mem {x : PDE.Vec d} (h : x ∈ U) : extCoeff U A x = A x := by
  classical
  exact ite_eq_left h

/-- The extended coefficient off `U`. -/
theorem extCoeff_of_notMem {x : PDE.Vec d} (h : x ∉ U) : extCoeff U A x = 1 := by
  classical
  exact ite_eq_right h

/-- The extension by the identity is bounded and coercive on `B₀`. -/
theorem isBoundedCoercive_extCoeff (hU : MeasurableSet U) (hUB : U ⊆ B0)
    (hA : IsBoundedCoercive A U κ M) :
    IsBoundedCoercive (extCoeff U A) B0 (min κ 1) (max M 1) := by
  classical
  refine ⟨fun i j => ?_, le_trans zero_le_one (le_max_right _ _), ?_, ?_⟩
  · have hpw : (fun x => extCoeff U A x i j) =
        U.piecewise (fun x => A x i j) (fun _ => (1 : PDE.Mat d) i j) := by
      funext x
      by_cases hx : x ∈ U
      · rw [extCoeff_of_mem hx, piecewise_eq_of_mem _ _ _ hx]
      · rw [extCoeff_of_notMem hx, piecewise_eq_of_notMem _ _ _ hx]
    rw [hpw]
    refine AEStronglyMeasurable.piecewise hU ?_ aestronglyMeasurable_const
    rw [volumeOn, Measure.restrict_restrict_of_subset hUB]
    exact hA.meas i j
  · have h := (ae_restrict_iff' hU).1 hA.bound
    filter_upwards [ae_restrict_of_ae (s := B0) h] with x hx ξ
    by_cases hxU : x ∈ U
    · rw [extCoeff_of_mem hxU]
      exact (hx hxU ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (vecEuclideanNorm_nonneg _))
    · have h1 : matVecMul (1 : PDE.Mat d) ξ = ξ := Matrix.one_mulVec ξ
      rw [extCoeff_of_notMem hxU, h1]
      exact le_mul_of_one_le_left (vecEuclideanNorm_nonneg _) (le_max_right _ _)
  · have h := (ae_restrict_iff' hU).1 hA.coercive
    filter_upwards [ae_restrict_of_ae (s := B0) h] with x hx ξ
    have hn : 0 ≤ vecNormSq ξ := by
      change 0 ≤ ∑ i, ξ i * ξ i
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)
    by_cases hxU : x ∈ U
    · rw [extCoeff_of_mem hxU]
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn) (hx hxU ξ)
    · have h1 : matVecMul (1 : PDE.Mat d) ξ = ξ := Matrix.one_mulVec ξ
      rw [extCoeff_of_notMem hxU, h1]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans_eq (one_mul _)

/-- The zero extension of an `L²(U)` function is in `L²(B₀)`. -/
theorem memLp_indicator_of_subset {E : Type*} [NormedAddCommGroup E]
    (hU : MeasurableSet U) (hUB : U ⊆ B0) {f : PDE.Vec d → E}
    (hf : MemLp f 2 (volume.restrict U)) : MemLp (U.indicator f) 2 (volume.restrict B0) := by
  refine (memLp_indicator_iff_restrict hU).2 ?_
  rwa [Measure.restrict_restrict_of_subset hUB]

/-- The zero extension of an `L²(U)` vector field is in `L²(B₀)`. -/
theorem memVectorL2On_indicator (hU : MeasurableSet U) (hUB : U ⊆ B0)
    {F : PDE.Vec d → PDE.Vec d} (hF : VecMemLp 2 U F) : MemVectorL2On B0 (U.indicator F) := by
  intro i
  have h : (fun x => U.indicator F x i) = U.indicator fun x => F x i := by
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, Pi.zero_apply]
  change MemLp (fun x => U.indicator F x i) 2 (volume.restrict B0)
  rw [h]
  exact memLp_indicator_of_subset hU hUB (hF i)

/-- The load of the weak problem on `H¹₀(B₀)`: source, flux and lift. -/
@[expose] noncomputable def dirichletLoad (hB0 : IsOpen B0) {a : PDE.Vec d → PDE.Mat d}
    {κ' M' : ℝ} (ha : IsBoundedCoercive a B0 κ' M') {s : PDE.Vec d → ℝ}
    (hs : MemL2On B0 s) {F Dg : PDE.Vec d → PDE.Vec d} (hF : MemVectorL2On B0 F)
    (hDg : MemVectorL2On B0 Dg) : Rellich.H10HilbertGraph hB0 →L[ℝ] ℝ :=
  sourceIntoDual hB0 (hs.toLp s) - fluxIntoDual hB0 hF.toHilbertVectorLp -
    principalIntoDual hB0 ha hDg.toHilbertVectorLp

/-- The load evaluated on a representative. -/
theorem dirichletLoad_apply (hB0 : IsOpen B0) {a : PDE.Vec d → PDE.Mat d}
    {κ' M' : ℝ} (ha : IsBoundedCoercive a B0 κ' M') {s : PDE.Vec d → ℝ}
    (hs : MemL2On B0 s) {F Dg : PDE.Vec d → PDE.Vec d} (hF : MemVectorL2On B0 F)
    (hDg : MemVectorL2On B0 Dg) (z : H10Function B0) :
    dirichletLoad hB0 ha hs hF hDg (toH10HilbertGraph hB0 z) =
      (∫ x in B0, s x * z.toH1Function.toFun x) -
        (∫ x in B0, vecDot (F x) (z.toH1Function.grad x)) -
        ∫ x in B0, vecDot (matVecMul (a x) (Dg x)) (z.toH1Function.grad x) := by
  simp only [dirichletLoad, sub_apply]
  rw [sourceIntoDual_apply hB0 hs, fluxIntoDual_apply hB0 hF,
    principalIntoDual_apply hB0 ha hDg]

/-- The principal form evaluated on representatives. -/
theorem principalForm_apply_rep (hB0 : IsOpen B0) {a : PDE.Vec d → PDE.Mat d}
    {κ' M' : ℝ} (ha : IsBoundedCoercive a B0 κ' M') (v z : H10Function B0) :
    principalForm hB0 ha (toH10HilbertGraph hB0 v) (toH10HilbertGraph hB0 z) =
      ∫ x in B0, vecDot (matVecMul (a x) (v.toH1Function.grad x)) (z.toH1Function.grad x) := by
  change principalIntoDual hB0 ha (h10Gradient hB0 (toH10HilbertGraph hB0 v))
    (toH10HilbertGraph hB0 z) = _
  rw [h10Gradient_toH10HilbertGraph]
  exact principalIntoDual_apply hB0 ha v.toH1Function.gradMemL2 z

variable {F Dg Du : PDE.Vec d → PDE.Vec d} {s g u : PDE.Vec d → ℝ}

/-- The zero extension of `u - g` in `H¹₀(B₀)`. -/
theorem exists_zeroExtension_of_isDirichletSolution (hB0 : IsOpen B0) (hU : IsOpen U)
    (hUB : U ⊆ B0) (hu : IsDirichletSolution U A F s g Dg u Du) :
    ∃ w : Rellich.H10HilbertGraph hB0, w ∈ closure (testGraphSet hB0 U) ∧
      ⇑(h10Value hB0 w) =ᵐ[volume.restrict B0] U.indicator (fun x => u x - g x) ∧
      ⇑(h10Gradient hB0 w) =ᵐ[volume.restrict B0]
        U.indicator (toHilbertVecField fun x => Du x - Dg x) := by
  have hUm := hU.measurableSet
  obtain ⟨W, hW, hWu, hWD⟩ := hu.2.2.2.2.2.2.1
  obtain ⟨w, hw, hwv, hwg⟩ := exists_zeroExtension hB0 hU hUB W hW
  refine ⟨w, hw, hwv.trans ?_, hwg.trans ?_⟩
  · filter_upwards [ae_restrict_of_ae (s := B0) ((ae_restrict_iff' hUm).1 hWu)] with x hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, hx hxU]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]
  · filter_upwards [ae_restrict_of_ae (s := B0) ((ae_restrict_iff' hUm).1 hWD)] with x hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, indicator_of_mem hxU]
      change Vec.toHilbertVec (W.grad x) = Vec.toHilbertVec (Du x - Dg x)
      rw [hx hxU]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]

/-- Integrals over `B₀` of expressions vanishing off `U`. -/
private theorem setIntegral_eq_of_vanish (hU : MeasurableSet U) (hUB : U ⊆ B0)
    {f g : PDE.Vec d → ℝ} (h : ∀ x, f x = U.indicator g x) :
    ∫ x in B0, f x = ∫ x in U, g x := by
  rw [show f = U.indicator g from funext h, setIntegral_indicator hU,
    inter_eq_right.2 hUB]

private theorem vecDot_zero_right' (v : PDE.Vec d) : vecDot v 0 = 0 := by
  simp [vecDot]

/-- The load on a test supported in `U` only sees the data on `U`. -/
private theorem dirichletLoad_test (hB0 : IsOpen B0) (hU : IsOpen U) (hUB : U ⊆ B0)
    {κ' M' : ℝ} (ha : IsBoundedCoercive (extCoeff U A) B0 κ' M')
    (hs : MemL2On B0 (U.indicator s)) (hF : MemVectorL2On B0 (U.indicator F))
    (hDg : MemVectorL2On B0 (U.indicator Dg)) (z : H10Function B0) (ψ : H10Function U)
    (hv : ∀ x ∈ U, z.toH1Function.toFun x = ψ.toH1Function.toFun x)
    (hg : ∀ x ∈ U, z.toH1Function.grad x = ψ.toH1Function.grad x)
    (hg0 : ∀ x, x ∉ U → z.toH1Function.grad x = 0) :
    dirichletLoad hB0 ha hs hF hDg (toH10HilbertGraph hB0 z) =
      (∫ x in U, s x * ψ x) - (∫ x in U, vecDot (F x) (ψ.grad x)) -
        ∫ x in U, vecDot (matVecMul (A x) (Dg x)) (ψ.grad x) := by
  have hUm := hU.measurableSet
  rw [dirichletLoad_apply]
  congr 1
  congr 1
  · refine setIntegral_eq_of_vanish hUm hUB fun x => ?_
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx, hv x hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  · refine setIntegral_eq_of_vanish hUm hUB fun x => ?_
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx, hg x hx]
    · rw [hg0 x hx, vecDot_zero_right', indicator_of_notMem hx]
  · refine setIntegral_eq_of_vanish hUm hUB fun x => ?_
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx, extCoeff_of_mem hx, hg x hx]
    · rw [hg0 x hx, vecDot_zero_right', indicator_of_notMem hx]

/-- The principal form against a test supported in `U` only sees the data on `U`. -/
private theorem principalForm_test (hB0 : IsOpen B0) (hU : IsOpen U) (hUB : U ⊆ B0)
    {κ' M' : ℝ} (ha : IsBoundedCoercive (extCoeff U A) B0 κ' M')
    {V : PDE.Vec d → PDE.Vec d} (hV : MemVectorL2On B0 (U.indicator V))
    {w : Rellich.H10HilbertGraph hB0}
    (hw : h10Gradient hB0 w = hV.toHilbertVectorLp) (z : H10Function B0) (ψ : H10Function U)
    (hg : ∀ x ∈ U, z.toH1Function.grad x = ψ.toH1Function.grad x)
    (hg0 : ∀ x, x ∉ U → z.toH1Function.grad x = 0) :
    principalForm hB0 ha w (toH10HilbertGraph hB0 z) =
      ∫ x in U, vecDot (matVecMul (A x) (V x)) (ψ.grad x) := by
  change principalIntoDual hB0 ha (h10Gradient hB0 w) (toH10HilbertGraph hB0 z) = _
  rw [hw, principalIntoDual_apply hB0 ha hV]
  refine setIntegral_eq_of_vanish hU.measurableSet hUB fun x => ?_
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem hx, extCoeff_of_mem hx, hg x hx]
  · rw [hg0 x hx, vecDot_zero_right', indicator_of_notMem hx]

/-- The weak equation of `IsDirichletSolution`, split for `u - g`. -/
private theorem weak_equation_sub (hu : IsDirichletSolution U A F s g Dg u Du)
    (hA : IsBoundedCoercive A U κ M) (hF : VecMemLp 2 U F) (ψ : H10Function U) :
    ∫ x in U, vecDot (matVecMul (A x) (Du x - Dg x)) (ψ.grad x) =
      (∫ x in U, s x * ψ x) - (∫ x in U, vecDot (F x) (ψ.grad x)) -
        ∫ x in U, vecDot (matVecMul (A x) (Dg x)) (ψ.grad x) := by
  obtain ⟨-, hDgL, -, -, hDuL, -, -, hweak⟩ := hu
  obtain ⟨-, -, he⟩ := hweak ψ
  have hADu : MemVectorL2On U (fun x => matVecMul (A x) (Du x)) :=
    hA.memVectorL2On_matVecMul hDuL
  have hADg : MemVectorL2On U (fun x => matVecMul (A x) (Dg x)) :=
    hA.memVectorL2On_matVecMul hDgL
  have hi1 := integrableOn_vecDot_of_memVectorL2On hADu ψ.toH1Function.gradMemL2
  have hi2 := integrableOn_vecDot_of_memVectorL2On hADg ψ.toH1Function.gradMemL2
  have hi3 := integrableOn_vecDot_of_memVectorL2On (U := U) (F := F) hF
    ψ.toH1Function.gradMemL2
  have hsplit1 : ∫ x in U, vecDot (matVecMul (A x) (Du x - Dg x)) (ψ.grad x) =
      (∫ x in U, vecDot (matVecMul (A x) (Du x)) (ψ.grad x)) -
        ∫ x in U, vecDot (matVecMul (A x) (Dg x)) (ψ.grad x) := by
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change vecDot (matVecMul (A x) (Du x - Dg x)) (ψ.grad x) =
      vecDot (matVecMul (A x) (Du x)) (ψ.grad x) -
        vecDot (matVecMul (A x) (Dg x)) (ψ.grad x)
    have hm : matVecMul (A x) (Du x - Dg x) =
        matVecMul (A x) (Du x) - matVecMul (A x) (Dg x) :=
      Matrix.mulVec_sub (A x) (Du x) (Dg x)
    rw [hm]
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hsplit2 : ∫ x in U, vecDot (matVecMul (A x) (Du x) + F x) (ψ.grad x) =
      (∫ x in U, vecDot (matVecMul (A x) (Du x)) (ψ.grad x)) +
        ∫ x in U, vecDot (F x) (ψ.grad x) := by
    rw [← integral_add hi1 hi3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hsplit2] at he
  rw [hsplit1]
  linarith only [he]

/-- **The weak problem on the fixed space.** The zero extension of `u - g` solves it against
every test graph of `U`. -/
theorem principalForm_eq_dirichletLoad (hB0 : IsOpen B0) (hU : IsOpen U) (hUB : U ⊆ B0)
    (hA : IsBoundedCoercive A U κ M) (hF2 : VecMemLp 2 U F) {κ' M' : ℝ}
    (ha : IsBoundedCoercive (extCoeff U A) B0 κ' M')
    (hs : MemL2On B0 (U.indicator s)) (hF : MemVectorL2On B0 (U.indicator F))
    (hDg : MemVectorL2On B0 (U.indicator Dg))
    (hu : IsDirichletSolution U A F s g Dg u Du) {w : Rellich.H10HilbertGraph hB0}
    (hw : ⇑(h10Gradient hB0 w) =ᵐ[volume.restrict B0]
      U.indicator (toHilbertVecField fun x => Du x - Dg x))
    {y : Rellich.H10HilbertGraph hB0} (hy : y ∈ testGraphSet hB0 U) :
    principalForm hB0 ha w y = dirichletLoad hB0 ha hs hF hDg y := by
  obtain ⟨φ, h1, h2, h3, hφU, rfl⟩ := hy
  set z := H10Function.ofContDiff hB0 h1 h2 h3 with hz
  set ψ := H10Function.ofContDiff hU h1 h2 hφU with hψ
  have hg0 : ∀ x, x ∉ U → z.toH1Function.grad x = 0 := by
    intro x hx
    have hf : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ fun hm => hx (hφU hm)
    funext i
    change (fderiv ℝ φ x) (basisVec i) = 0
    rw [hf, zero_apply]
  have hdiff : VecMemLp 2 U (fun x => Du x - Dg x) := fun i =>
    (hu.2.2.2.2.1 i).sub (hu.2.1 i)
  have hGm : MemVectorL2On B0 (U.indicator fun x => Du x - Dg x) :=
    memVectorL2On_indicator hU.measurableSet hUB hdiff
  have hGw : h10Gradient hB0 w = hGm.toHilbertVectorLp := by
    refine Lp.ext (hw.trans ?_)
    refine EventuallyEq.trans ?_ hGm.coeFn_toHilbertVectorLp.symm
    refine Eventually.of_forall fun x => ?_
    change U.indicator (toHilbertVecField fun x => Du x - Dg x) x =
      Vec.toHilbertVec (U.indicator (fun x => Du x - Dg x) x)
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      rfl
  rw [principalForm_test hB0 hU hUB ha hGm hGw z ψ (fun _ _ => rfl) hg0,
    dirichletLoad_test hB0 hU hUB ha hs hF hDg z ψ (fun _ _ => rfl) (fun _ _ => rfl) hg0]
  exact weak_equation_sub hu hA hF2 ψ

end IsotropicDrift.Foundations.MeasFields
