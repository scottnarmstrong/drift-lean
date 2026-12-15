/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Foundations.RoughDrift.Principal
public import IsotropicDrift.Foundations.RoughDrift.DriftOperator
import IsotropicDrift.Foundations.RoughDrift.Fredholm
import IsotropicDrift.Foundations.RoughDrift.Uniqueness
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# The Dirichlet problem with a rough drift

Solvability and uniqueness of Lemma `l.rough`(i): Lax–Milgram for the principal part,
compactness of the drift, injectivity by comparison, and the Fredholm alternative.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace IsotropicDrift.Foundations.RoughDrift

noncomputable section

variable {d : ℕ} {U : Set (Vec d)} {a : CoeffField d} {b F : Vec d → Vec d}
  {f : Vec d → ℝ} {κ M : ℝ}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The full physical operator, acting on the Euclidean vector gradient. -/
@[expose] def physicalIntoDual (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    (ha : IsBoundedCoercive a U κ M) (hb : MemDriftLpOn U b) :
    HilbertVectorLp U 2 →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ := by
  let P : HilbertVectorLp U 2 →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ :=
    principalIntoDual hU ha
  let D : HilbertVectorLp U 2 →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ :=
    driftIntoDual hd hU hUB hb
  exact P + D

/-- The physical functional is the sum of the diffusion and drift integrals. -/
theorem physicalIntoDual_apply (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    (ha : IsBoundedCoercive a U κ M) (hb : MemDriftLpOn U b)
    {G : Vec d → Vec d} (hG : MemVectorL2On U G) (v : H10Function U) :
    physicalIntoDual hd hU hUB ha hb hG.toHilbertVectorLp (toH10HilbertGraph hU v) =
      (∫ x in U, vecDot (matVecMul (a x) (G x)) (v.toH1Function.grad x)) +
        ∫ x in U, vecDot (b x) (G x) * v.toH1Function x := by
  rw [physicalIntoDual, add_apply, add_apply, principalIntoDual_apply, driftIntoDual_apply]

/-- The scalar source induces a bounded functional on the zero-trace Hilbert graph. -/
def sourceIntoDual (hU : IsOpen U) :
    ScalarLp U 2 →L[ℝ] Rellich.H10HilbertGraph hU →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (h10Value hU)).comp (innerSL ℝ)

/-- The source functional is integration against the value of the test. -/
theorem sourceIntoDual_apply (hU : IsOpen U) (hf : MemL2On U f) (v : H10Function U) :
    sourceIntoDual hU (hf.toLp f) (toH10HilbertGraph hU v) =
      ∫ x in U, f x * v.toH1Function x := by
  rw [sourceIntoDual, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, h10Value_toH10HilbertGraph, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, v.toH1Function.memL2.coeFn_toLp] with x hx hv
  rw [hx, hv]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem toH10HilbertGraph_eq_zero_of_ae_zero (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) (v : H10Function U)
    (hv : v.toH1Function.toFun =ᵐ[volumeOn U] 0) :
    toH10HilbertGraph hU v = 0 := by
  have hV : h10Value hU (toH10HilbertGraph hU v) = 0 := by
    rw [h10Value_toH10HilbertGraph]
    apply Lp.ext
    exact v.toH1Function.memL2.coeFn_toLp.trans (hv.trans (Lp.coeFn_zero ℝ 2 (volumeOn U)).symm)
  have hGrad : v.toH1Function.grad =ᵐ[volumeOn U] 0 := by
    filter_upwards [hv, grad_ae_zero_on_level_set hU hUB.measure_lt_top.ne v.toH1Function 0]
      with x hx hG
    exact hG hx
  have hG : h10Gradient hU (toH10HilbertGraph hU v) = 0 := by
    rw [h10Gradient_toH10HilbertGraph]
    apply Lp.ext
    filter_upwards [v.toH1Function.gradMemL2.coeFn_toHilbertVectorLp, hGrad, Lp.coeFn_zero (HilbertVec d) 2 (volumeOn U)]
      with x hx hG h0
    rw [hx, h0]
    change (v.toH1Function.grad x).toHilbertVec = 0
    rw [show v.toH1Function.grad x = 0 from hG]
    rfl
  apply norm_eq_zero.mp
  have hn := norm_sq_h10HilbertGraph hU (toH10HilbertGraph hU v)
  rw [hV, hG, norm_zero, norm_zero, zero_pow (by norm_num), add_zero] at hn
  exact sq_eq_zero_iff.mp hn

/-- The full zero-trace physical form is represented by an invertible Hilbert
operator. This version can be used with an arbitrary continuous dual load. -/
theorem exists_physical_equiv (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    (hκ : 0 < κ) (ha : IsBoundedCoercive a U κ M)
    (hb : MemDriftLpOn U b) :
    ∃ A : Rellich.H10HilbertGraph hU ≃L[ℝ] Rellich.H10HilbertGraph hU, ∀ v w,
      inner ℝ (A v) w = physicalIntoDual hd hU hUB ha hb (h10Gradient hU v) w := by
  let P := principalForm hU ha
  let D := driftForm hd hU hUB hb
  have hsum (v w : Rellich.H10HilbertGraph hU) :
      (P + D) v w = physicalIntoDual hd hU hUB ha hb (h10Gradient hU v) w := by
    simp only [P, D, principalForm, driftForm, physicalIntoDual, add_apply,
      ContinuousLinearMap.comp_apply]
  have hker (v : Rellich.H10HilbertGraph hU) (hv : ∀ w, (P + D) v w = 0) : v = 0 := by
    obtain ⟨u, rfl⟩ := exists_toH10HilbertGraph hU v
    apply toH10HilbertGraph_eq_zero_of_ae_zero hU hUB
    apply ae_eq_zero_of_weakSol_h10 hd hU hUB hκ ha hb
    intro φ
    refine ⟨integrableOn_flux ha u.toH1Function φ,
      integrableOn_drift_test hd hU hUB hb u.toH1Function φ, ?_⟩
    have h := hv (toH10HilbertGraph hU φ)
    rw [hsum, h10Gradient_toH10HilbertGraph, physicalIntoDual_apply] at h
    have h0 : ∀ v : Vec d, vecDot (0 : Vec d) v = 0 := fun v => by simp [vecDot]
    simpa only [Pi.zero_apply, zero_mul, integral_zero, h0, add_zero] using h
  obtain ⟨A, hA⟩ := exists_fredholm_equiv P D
    (isCoercive_principalForm hd hU hUB hκ ha)
    (isCompactOperator_driftForm hd hU hUB hb) hker
  exact ⟨A, fun v w => (hA v w).trans (hsum v w)⟩

private theorem gradient_add_toHilbertVectorLp (u v : H1Function U) :
    (u + v).gradMemL2.toHilbertVectorLp =
      u.gradMemL2.toHilbertVectorLp + v.gradMemL2.toHilbertVectorLp := by
  apply Lp.ext
  filter_upwards [(u + v).gradMemL2.coeFn_toHilbertVectorLp, u.gradMemL2.coeFn_toHilbertVectorLp,
    v.gradMemL2.coeFn_toHilbertVectorLp, Lp.coeFn_add u.gradMemL2.toHilbertVectorLp
      v.gradMemL2.toHilbertVectorLp] with x hsum hu hv hAdd
  rw [hsum, hAdd, Pi.add_apply, hu, hv]
  rfl

/-- Solve the physical Dirichlet problem with affine datum and arbitrary energy dual load. -/
theorem exists_physical_affine (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    (hκ : 0 < κ) (ha : IsBoundedCoercive a U κ M)
    (hb : MemDriftLpOn U b) (g : H1Function U) (L : Rellich.H10HilbertGraph hU →L[ℝ] ℝ) :
    ∃ u : H1Function U, SameTrace u g ∧
      physicalIntoDual hd hU hUB ha hb u.gradMemL2.toHilbertVectorLp = L := by
  obtain ⟨A, hA⟩ := exists_physical_equiv hd hU hUB hκ ha hb
  let P := physicalIntoDual hd hU hUB ha hb
  obtain ⟨z, hz⟩ := exists_of_fredholm_primal A (L - P g.gradMemL2.toHilbertVectorLp)
  obtain ⟨v, rfl⟩ := exists_toH10HilbertGraph hU z
  refine ⟨g + v.toH1Function, ⟨v, Filter.Eventually.of_forall fun x => ?_,
    Filter.Eventually.of_forall fun x => ?_⟩, ?_⟩
  · exact add_sub_cancel_left (g.toFun x) (v.toH1Function.toFun x)
  · exact add_sub_cancel_left (g.grad x) (v.toH1Function.grad x)
  · ext w
    have h := hz w
    rw [hA, h10Gradient_toH10HilbertGraph, sub_apply] at h
    rw [gradient_add_toHilbertVectorLp, map_add, add_apply]
    change P g.gradMemL2.toHilbertVectorLp w + P v.toH1Function.gradMemL2.toHilbertVectorLp w = L w
    change P v.toH1Function.gradMemL2.toHilbertVectorLp w =
      L w - P g.gradMemL2.toHilbertVectorLp w at h
    linarith only [h]

end

end IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.Foundations

open PDE PDE.Ch4Infra MeasureTheory RoughDrift

variable {d : ℕ}

/-- **Well-posedness** (Lemma `l.rough`(i)): on a bounded open set the Dirichlet problem for
`-∇·c∇u + e·∇u = f - ∇·F` with `e ∈ L^{2d}` has a solution, unique almost everywhere. -/
theorem existsUnique_weakSol {U : Set (PDE.Vec d)} (hd : 3 ≤ d) {c : PDE.Vec d → PDE.Mat d}
    {e : PDE.Vec d → PDE.Vec d}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : AEStronglyMeasurable c (volume.restrict U)) {M κ : ℝ} (hκ : 0 < κ)
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul (c x) ξ) ≤ M * PDE.vecEuclideanNorm ξ)
    (hell : ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      κ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (c x) ξ))
    (he : ∀ i : Fin d, MemLp (fun x => e x i) (2 * d : ℕ) (volume.restrict U))
    {f : PDE.Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) {F : PDE.Vec d → PDE.Vec d}
    (hF : ∀ i : Fin d, MemLp (fun x => F x i) 2 (volume.restrict U)) (g : PDE.H1Function U) :
    (∃ u : PDE.H1Function U, SameTrace u g ∧ IsWeakSol U c e f F u) ∧
      ∀ u v : PDE.H1Function U, SameTrace u g → IsWeakSol U c e f F u →
        SameTrace v g → IsWeakSol U c e f F v →
        u.toFun =ᵐ[volume.restrict U] v.toFun ∧ u.grad =ᵐ[volume.restrict U] v.grad := by
  have ha := isBoundedCoercive_of hc hM hell
  have hb := memDriftLpOn_of_components he
  constructor
  · have hFv : MemVectorL2On U F := hF
    have hf2 : MemL2On U f := hf
    obtain ⟨u, hug, hu⟩ := exists_physical_affine hd hU hUb hκ ha hb g
      (sourceIntoDual hU (hf2.toLp f) + fluxIntoDual hU hFv.toHilbertVectorLp)
    refine ⟨u, hug, fun φ => ⟨integrableOn_flux ha u φ,
      integrableOn_drift_test hd hU hUb hb u φ, ?_⟩⟩
    have h := congrArg
      (fun L : Rellich.H10HilbertGraph hU →L[ℝ] ℝ => L (toH10HilbertGraph hU φ)) hu
    change physicalIntoDual hd hU hUb ha hb u.gradMemL2.toHilbertVectorLp
      (toH10HilbertGraph hU φ) = _ at h
    rw [physicalIntoDual_apply, add_apply, sourceIntoDual_apply, fluxIntoDual_apply] at h
    exact h
  · intro u v hug hu hvg hv
    obtain ⟨w₁, h₁, -⟩ := hug
    obtain ⟨w₂, h₂, -⟩ := hvg
    have hdiff := isWeakSol_sub hu hv
    have hae : (u - v).toFun =ᵐ[volumeOn U] (h10Sub w₁ w₂).toH1Function.toFun := by
      filter_upwards [h₁, h₂] with x hx₁ hx₂
      change u.toFun x - v.toFun x = w₁.toH1Function.toFun x - w₂.toH1Function.toFun x
      rw [← hx₁, ← hx₂]
      ring
    let z := ofMemH10 hU (u - v) (memH10_of_ae_eq hU (u - v) _ hae)
    have hz := ae_eq_zero_of_weakSol_h10 hd hU hUb hκ ha hb z hdiff
    have huv : u.toFun =ᵐ[volumeOn U] v.toFun := by
      filter_upwards [hz] with x hx
      exact sub_eq_zero.mp hx
    exact ⟨huv, grad_ae_eq_of_ae_eq hU u v huv⟩

end IsotropicDrift.Foundations
