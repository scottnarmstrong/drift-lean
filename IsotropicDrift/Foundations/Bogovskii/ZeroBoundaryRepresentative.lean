/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.ZeroBoundary
import PDEFoundation.Sobolev.H1.ZeroBoundaryRepresentative

/-!
# Native representatives of the zero-boundary graph at general exponent

The representative-level output uses the existing supported
smooth approximation certificate. The proof follows
`PDE.H10Graph.exists_toH10Function`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

noncomputable section

/-- Recover native value and gradient representatives from the complete `W1pGraph`.
This generalizes `PDE.H1Graph.toH1Function`. -/
def w1pGraphRepresentative {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (z : W1pGraph U p) : W1pFunction U p where
  toFun := z.1.1
  grad := fun x => (z.1.2 x).toVec
  memLp := Lp.memLp z.1.1
  gradMemLp := by
    apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
    have h : toHilbertVecField (fun x => (z.1.2 x).toVec) = ⇑z.1.2 := by
      funext x
      simp only [toHilbertVecField, Vec.toHilbertVec_toVec]
    rw [h]
    exact Lp.memLp z.1.2
  hasWeakGradient := by
    intro i
    rw [hasWeakPartialDerivOn_iff_forall_testFunction]
    intro φ
    exact eq_neg_iff_add_eq_zero.mpr
      ((mem_weakGradientGraph_iff_integral z.1).mp z.2 i φ)

/-- The representative returns to its original quotient graph point. -/
theorem w1pGraphRepresentative_toW1pGraph {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (z : W1pGraph U p) :
    (w1pGraphRepresentative z).toW1pGraph = z := by
  apply Subtype.ext
  apply Prod.ext
  · exact Lp.toLp_coeFn z.1.1 (Lp.memLp z.1.1)
  · exact Lp.toLp_coeFn z.1.2 (Lp.memLp z.1.2)

/-- Each point in the zero-boundary graph has a native representative
with supported smooth approximation. This generalizes
`PDE.H10Graph.exists_toH10Function`. -/
theorem exists_w10pGraphRepresentative {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hU : IsOpen U) (z : W10pGraph (p := p) hU) :
    ∃ w : W1pFunction U p, w.HasSupportedSmoothApproximation ∧ w.toW1pGraph = z.1 := by
  rcases W10pGraph.exists_tendsto_smooth hU z with ⟨φ, hφ⟩
  let w := w1pGraphRepresentative z.1
  let wSeq : ℕ → W1pFunction U p := fun n =>
    W1pFunction.ofContDiff hU
      ((φ n).contDiff.of_le (by simp)) (φ n).hasCompactSupport p
  have hseq_eq (n : ℕ) :
      (wSeq n).toW1pGraph =
        smoothCompactlySupportedW1pGraph (p := p) hU (φ n) := rfl
  have hlim : w.toW1pGraph = z.1 := by
    exact w1pGraphRepresentative_toW1pGraph z.1
  have hseq :
      Tendsto (fun n => (wSeq n).toW1pGraph) atTop (𝓝 w.toW1pGraph) := by
    have hsmooth :
        Tendsto (fun n => smoothCompactlySupportedW1pGraph (p := p) hU (φ n))
          atTop (𝓝 z.1) := hφ
    have hsmooth' :
        Tendsto (fun n => (wSeq n).toW1pGraph)
          atTop (𝓝 z.1) := by
      simpa only [hseq_eq] using hsmooth
    simpa only [← hlim] using hsmooth'
  have hpair :
      Tendsto (fun n => (wSeq n).toW1pGraph.1)
        atTop (𝓝 (w.toW1pGraph.1)) := by
    simpa only [tendsto_subtype_rng] using hseq
  have hvalueLp :
      Tendsto (fun n => (wSeq n).memLp.toScalarLp)
        atTop (𝓝 (w.memLp.toScalarLp)) := by
    change Tendsto (fun n => (wSeq n).toW1pGraph.1.1)
      atTop (𝓝 (w.toW1pGraph.1.1))
    exact (continuous_fst.tendsto _).comp hpair
  have hvalue :
      Tendsto
        (fun n => eLpNorm ((φ n).toFun - w.toFun)
          p (volumeOn U))
        atTop (𝓝 0) := by
    simpa only [wSeq, W1pFunction.ofContDiff] using!
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
        (fun n => (wSeq n).toFun) (fun n => (wSeq n).memLp)
        w.toFun w.memLp).mp hvalueLp
  have hgradPair :
      Tendsto (fun n => (wSeq n).toW1pGraph.1.2)
        atTop (𝓝 (w.toW1pGraph.1.2)) := by
    exact (continuous_snd.tendsto _).comp hpair
  have hgradCoordLp (i : Fin d) :
      Tendsto
        (fun n => hilbertVectorLpCoord U p i
          ((wSeq n).toW1pGraph.1.2))
        atTop
        (𝓝 (hilbertVectorLpCoord U p i
          (w.toW1pGraph.1.2))) := by
    exact
      ((hilbertVectorLpCoord U p i).continuous.tendsto _).comp
        hgradPair
  have hcoord_eq (v : W1pFunction U p) (i : Fin d) :
      hilbertVectorLpCoord U p i (v.toW1pGraph.1.2) =
        (v.gradMemLp i).toScalarLp := by
    apply Lp.ext
    filter_upwards
      [coeFn_hilbertVectorLpCoord U p i v.toW1pGraph.1.2,
        v.coeFn_toW1pGraph_snd,
        (v.gradMemLp i).coeFn_toScalarLp]
      with x hcoord hgraph hgrad
    rw [hcoord, hgrad]
    have hgraphCoord := congrArg (fun y : HilbertVec d => y i) hgraph
    simpa only [toHilbertVecField_apply, Vec.toHilbertVec_apply] using
      hgraphCoord
  have hgradLp (i : Fin d) :
      Tendsto (fun n => ((wSeq n).gradMemLp i).toScalarLp)
        atTop (𝓝 ((w.gradMemLp i).toScalarLp)) := by
    simpa only [hcoord_eq] using hgradCoordLp i
  have hgrad (i : Fin d) :
      Tendsto
        (fun n => eLpNorm
          (fun x => (fderiv ℝ (φ n).toFun x) (basisVec i) - w.grad x i)
          p (volumeOn U))
        atTop (𝓝 0) := by
    simpa only [wSeq, W1pFunction.ofContDiff] using!
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
        (fun n => fun x => (wSeq n).grad x i)
        (fun n => (wSeq n).gradMemLp i)
        (fun x => w.grad x i) (w.gradMemLp i)).mp (hgradLp i)
  let happrox : w.SupportedSmoothApproximation := {
    approx := fun n => (φ n).toFun
    approx_smooth := fun n => (φ n).contDiff
    approx_hasCompactSupport := fun n => (φ n).hasCompactSupport
    approx_tsupport_subset := fun n => (φ n).tsupport_subset
    tendsto_value := hvalue
    tendsto_grad := hgrad
  }
  exact ⟨w, ⟨happrox⟩, hlim⟩

end

end IsotropicDrift.Foundations.Bogovskii
