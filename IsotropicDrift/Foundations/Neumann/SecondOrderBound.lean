/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.RoundSecondOrder
public import IsotropicDrift.Foundations.Neumann.ProjectionClosedGraph
import PDEFoundation.Sobolev.W1p.RepresentativeGraph

/-!
# Bounded scalar Neumann response in the Sobolev graph

the Neumann problem needs one constant for all data. The continuous (L^2) energy
response has a closed lift to the quotient (W^{1,p}) graph of each
coordinate derivative.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

noncomputable section

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

private theorem graph_value_injective [Fact (1 ≤ p)] (hU : IsOpen U) :
    Function.Injective (fun v : W1pGraph U p => v.1.1) := by
  intro u v h
  change u.1.1 = v.1.1 at h
  have hWeak (w : W1pGraph U p) :
      HasWeakGradientOn U (⇑w.1.1) (fun x => (w.1.2 x).toVec) := by
    intro j
    rw [hasWeakPartialDerivOn_iff_forall_testFunction]
    intro φ
    exact eq_neg_iff_add_eq_zero.mpr ((mem_weakGradientGraph_iff_integral w.1).mp w.2 j φ)
  have hLoc (w : W1pGraph U p) (j : Fin d) :
      LocallyIntegrableOn (fun x => w.1.2 x j) U volume := by
    have hM := MeasureTheory.Lp.memLp (hilbertVectorLpCoord U p j w.1.2)
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hM.ae_eq (coeFn_hilbertVectorLpCoord U p j w.1.2)).locallyIntegrable (Fact.out : 1 ≤ p))
  have he (j : Fin d) : (fun x => u.1.2 x j) =ᵐ[volumeOn U] (fun x => v.1.2 x j) := by
    apply HasWeakPartialDerivOn.ae_eq hU (hLoc u j) (hLoc v j)
    · exact hWeak u j
    · rw [h]
      exact hWeak v j
  apply Subtype.ext
  refine Prod.ext h (MeasureTheory.Lp.ext ?_)
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact congrArg (fun x : Vec d => x.toHilbertVec) (funext hx)

private def graphValueCLM [Fact (1 ≤ p)] : W1pGraph U p →L[ℝ] ScalarLp U p :=
  (ContinuousLinearMap.fst ℝ (ScalarLp U p) (HilbertVectorLp U p)).comp
    (weakGradientGraph U p).toSubmodule.subtypeL

private theorem graphValueCLM_apply [Fact (1 ≤ p)] (v : W1pGraph U p) :
    graphValueCLM v = v.1.1 := rfl

/-- Integration as a continuous functional on finite \(L^p\). -/
def lpMean [IsFiniteMeasure (volumeOn U)] {s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal s)] (hs : 2 ≤ s) : ScalarLp U (ENNReal.ofReal s) →L[ℝ] ℝ :=
  (innerSL ℝ ((memLp_const (μ := volumeOn U) (p := 2) (1 : ℝ)).toLp _)).comp (lpInclusion hs)

/-- The continuous mean functional computes the unnormalized integral. -/
theorem lpMean_apply [IsFiniteMeasure (volumeOn U)] {s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal s)] (hs : 2 ≤ s) (f : ScalarLp U (ENNReal.ofReal s)) :
    lpMean hs f = ∫ x in U, f x := by
  unfold lpMean
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def, lpInclusion_coeFn]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := volumeOn U) (p := 2) (1 : ℝ))]
    with x hx
  simp only [Real.inner_apply, hx, one_mul]

/-- A scalar Neumann solution operator on a positive-volume domain with
the (L^2) Poincaré estimate and global second-order membership obeys a
uniform bound on the (W^{1,p}) graph of each first derivative. -/
theorem exists_coordinate_w1p_bound_of_memW1p {s K : ℝ}
    (hs : 2 ≤ s) (ho : IsOpen U) (hvol : 0 < volume U) (hfin : volume U < ∞) (hK : 0 ≤ K)
    (hP : ∀ u : H1Function U,
      (∫ x in U, (u x - integralAverage U u) ^ 2) ≤ K ^ 2 * ∫ x in U, vecNormSq (u.grad x))
    (i : Fin d)
    (hreg : ∀ {u : H1Function U} {f : Vec d → ℝ}, IsWeakSolution u f 0 →
      MemLp f (ENNReal.ofReal s) (volumeOn U) →
      MemW1p U (ENNReal.ofReal s) (fun x => u.grad x i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H1Function U) {f : Vec d → ℝ} (_ : IsWeakSolution u f 0)
      (hf : MemLp f (ENNReal.ofReal s) (volumeOn U)),
      ∃ v : W1pFunction U (ENNReal.ofReal s), v.toFun = (fun x => u.grad x i) ∧
        letI : Fact (1 ≤ ENNReal.ofReal s) :=
          ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ s by linarith)⟩
        ‖v.toW1pGraph‖ ≤ C * ‖hf.toLp f‖ := by
  let q := ENNReal.ofReal s
  have hq : (2 : ℝ≥0∞) ≤ q := by
    simpa only [q, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hs
  let : Fact (1 ≤ q) := ⟨one_le_two.trans hq⟩
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin.ne
  obtain ⟨P, hPapply⟩ := exists_scalarGradientResponse hvol hfin hK hP
  let X := (lpMean (U := U) hs).ker
  let : CompleteSpace X := (lpMean (U := U) hs).isClosed_ker.completeSpace_coe
  let J : W1pGraph U q →L[ℝ] ScalarLp U 2 := (lpInclusion hs).comp graphValueCLM
  have hJ : Function.Injective J :=
    (lpInclusion_injective hs).comp (by
      intro a b h
      change graphValueCLM a = graphValueCLM b at h
      rw [graphValueCLM_apply, graphValueCLM_apply] at h
      exact graph_value_injective ho h)
  let T : X →L[ℝ] ScalarLp U 2 :=
    (hilbertVectorLpCoord U 2 i).comp (P.comp ((lpInclusion hs).comp X.subtypeL))
  have hT_apply (u : H1Function U) {f : Vec d → ℝ} (hu : IsWeakSolution u f 0)
      {F : X} (hF : ⇑(F : ScalarLp U q) =ᵐ[volumeOn U] f)
      (v : W1pFunction U q) (hv : v.toFun = (fun x => u.grad x i)) :
      J v.toW1pGraph = T F := by
    have hc : lpInclusion hs (F : ScalarLp U q) = hu.1.toLp f := MeasureTheory.Lp.ext
      (by rw [lpInclusion_coeFn]; exact hF.trans hu.1.coeFn_toLp.symm)
    change lpInclusion hs (graphValueCLM v.toW1pGraph) =
      hilbertVectorLpCoord U 2 i (P (lpInclusion hs (F : ScalarLp U q)))
    rw [hc, hPapply hu, graphValueCLM_apply]
    apply MeasureTheory.Lp.ext
    rw [lpInclusion_coeFn]
    filter_upwards [v.coeFn_toW1pGraph_fst,
      coeFn_hilbertVectorLpCoord U 2 i u.gradMemL2.toHilbertVectorLp,
      u.gradMemL2.coeFn_toHilbertVectorLp] with x hx hy hz
    rw [hx, hv, hy, hz]
    rfl
  have hRange (F : X) : T F ∈ LinearMap.range J.toLinearMap := by
    let f : Vec d → ℝ := (F : ScalarLp U q)
    have hf := MeasureTheory.Lp.memLp (F : ScalarLp U q)
    have hfm : MeanZeroOn U f := by
      rw [MeanZeroOn, ← lpMean_apply hs (F : ScalarLp U q)]
      exact F.2
    obtain ⟨u, _, hu, _⟩ := exists_weakSolution_of_poincare hvol hfin hK hP
      (hf.mono_exponent hq) hfm (fun _ => MemLp.zero : GradMemLpOn U 2 (0 : Vec d → Vec d))
    obtain ⟨v, hv⟩ := hreg hu hf
    exact ⟨v.toW1pGraph, hT_apply u hu Filter.EventuallyEq.rfl v hv⟩
  obtain ⟨Q, hQ⟩ := exists_bounded_lift J hJ T hRange
  refine ⟨‖Q‖, norm_nonneg _, fun u f hu hf => ?_⟩
  have hmean : lpMean hs (hf.toLp f) = 0 := by
    rw [lpMean_apply, integral_congr_ae hf.coeFn_toLp]
    exact hu.meanZeroOn hfin
  let F : X := ⟨hf.toLp f, hmean⟩
  obtain ⟨v, hv⟩ := hreg hu hf
  have he : Q F = v.toW1pGraph := hJ ((hQ F).trans (hT_apply u hu hf.coeFn_toLp v hv).symm)
  exact ⟨v, hv, he ▸ Q.le_opNorm F⟩

end

end IsotropicDrift.Foundations.Neumann
