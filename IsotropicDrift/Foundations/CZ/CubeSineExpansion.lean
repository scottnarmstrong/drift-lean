/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeSineWeak
public import IsotropicDrift.Foundations.RoughDrift.Graph
import PDEFoundation.Sobolev.H1.GraphPairing
import PDEFoundation.Sobolev.H1.RepresentativeCongruence

/-! # Dirichlet spectral expansion on an arbitrary cube

Section 16 of an earlier version. The sine basis diagonalizes
the weak Dirichlet form, with convergence in the existing H¹₀ Hilbert graph.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace IsotropicDrift.Foundations.CZ

open PDE RoughDrift

noncomputable section

variable {d : ℕ}

local notation "Q" => Extension.openCube
local notation "H₀[" z "," R "]" => Rellich.H10HilbertGraph (isOpen_cube z R)

/-- The unscaled sine mode in the zero-boundary Hilbert graph. -/
def cubeSineGraph (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d) : H₀[z,R] :=
  toH10HilbertGraph (isOpen_cube z R) (cubeSineH10 z hR k)

/-- The scalar projection of the sine mode is its ordinary L² class. -/
theorem h10Value_cubeSineGraph (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d) :
    h10Value (isOpen_cube z R) (cubeSineGraph z hR k) = cubeSineLp z hR k := by
  unfold cubeSineGraph
  rw [h10Value_toH10HilbertGraph]
  exact Lp.ext (((cubeSineH10 z hR k).memL2.coeFn_toLp.trans
    (EventuallyEq.of_eq (cubeSineH10_toFun z hR k))).trans (cubeSineLp_ae_eq z hR k).symm)

/-- In the Hilbert graph the gradient form of a sine mode is its L² pairing
times the classical Dirichlet eigenvalue. -/
theorem inner_gradient_cubeSineGraph (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d)
    (v : H₀[z,R]) :
    ⟪h10Gradient (isOpen_cube z R) (cubeSineGraph z hR k), h10Gradient (isOpen_cube z R) v⟫_ℝ =
      cubeDirichletEigenvalue R k.val *
        ⟪cubeSineLp z hR k, h10Value (isOpen_cube z R) v⟫_ℝ := by
  obtain ⟨w, rfl⟩ := exists_toH10HilbertGraph (isOpen_cube z R) v
  have he := integral_vecDot_cube_sine_grad z hR k w
  let e := cubeSineH10 z hR k
  have hg : (∫ x in Q z (R / 2), vecDot (e.grad x) (w.grad x)) =
      ⟪e.gradMemL2.toHilbertVectorLp, w.gradMemL2.toHilbertVectorLp⟫_ℝ :=
    e.toH1Function.setIntegral_vecDot_grad_eq_inner w.toH1Function
  have hv : ⟪cubeSineLp z hR k, w.memL2.toLp w.toFun⟫_ℝ =
      ∫ x in Q z (R / 2), e.toFun x * w.toFun x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [cubeSineLp_ae_eq z hR k, w.memL2.coeFn_toLp] with x h₁ h₂
    rw [Real.inner_apply, h₁, h₂, cubeSineH10_toFun]
  change _ = _ * (inner ℝ (cubeSineLp z hR k) (h10Value (isOpen_cube z R)
    (toH10HilbertGraph (isOpen_cube z R) w)))
  unfold cubeSineGraph
  rw [h10Gradient_toH10HilbertGraph, h10Gradient_toH10HilbertGraph, h10Value_toH10HilbertGraph, hv]
  exact hg.symm.trans he

private theorem inner_cubeSineGraph (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d)
    (v : H₀[z,R]) :
    ⟪cubeSineGraph z hR k, v⟫_ℝ = (1 + cubeDirichletEigenvalue R k.val) *
      ⟪cubeSineLp z hR k, h10Value (isOpen_cube z R) v⟫_ℝ := by
  have he : ⟪cubeSineGraph z hR k, v⟫_ℝ =
      ⟪h10Value (isOpen_cube z R) (cubeSineGraph z hR k), h10Value (isOpen_cube z R) v⟫_ℝ +
      ⟪h10Gradient (isOpen_cube z R) (cubeSineGraph z hR k), h10Gradient (isOpen_cube z R) v⟫_ℝ := rfl
  rw [he, h10Value_cubeSineGraph, inner_gradient_cubeSineGraph, add_mul, one_mul]

private theorem cubeDirichletEigenvalue_nonneg (R : ℝ) (k : Fin d → ℕ) :
    0 ≤ cubeDirichletEigenvalue R k := by
  unfold cubeDirichletEigenvalue
  positivity

private def graphWeight (R : ℝ) (k : CubeSineIndex d) :=
  Real.sqrt (1 + cubeDirichletEigenvalue R k.val)

private theorem graphWeight_pos (R : ℝ) (k : CubeSineIndex d) : 0 < graphWeight R k :=
  Real.sqrt_pos.mpr (by linarith [cubeDirichletEigenvalue_nonneg R k.val])

private theorem graphWeight_sq (R : ℝ) (k : CubeSineIndex d) :
    graphWeight R k ^ 2 = 1 + cubeDirichletEigenvalue R k.val :=
  Real.sq_sqrt (by linarith [cubeDirichletEigenvalue_nonneg R k.val])

private def normalizedGraphMode (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d) :
    H₀[z,R] :=
  (graphWeight R k)⁻¹ • cubeSineGraph z hR k

private theorem inner_normalizedGraphMode (z : Vec d) {R : ℝ} (hR : 0 < R)
    (k : CubeSineIndex d) (v : H₀[z,R]) :
    ⟪normalizedGraphMode z hR k, v⟫_ℝ =
      graphWeight R k * ⟪cubeSineLp z hR k, h10Value (isOpen_cube z R) v⟫_ℝ := by
  have h := real_inner_smul_left (cubeSineGraph z hR k) v (graphWeight R k)⁻¹
  change ⟪normalizedGraphMode z hR k, v⟫_ℝ =
    (graphWeight R k)⁻¹ * ⟪cubeSineGraph z hR k, v⟫_ℝ at h
  rw [inner_cubeSineGraph, ← graphWeight_sq, pow_two, mul_assoc, inv_mul_cancel_left₀ (graphWeight_pos R k).ne'] at h
  exact h

private theorem normalizedGraphMode_orthonormal (z : Vec d) {R : ℝ} (hR : 0 < R) :
    Orthonormal ℝ (normalizedGraphMode z hR) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  have ho := (orthonormal_iff_ite.mp (cubeDirichletSineBasis z hR).orthonormal) k l
  rw [cubeDirichletSineBasis_apply, cubeDirichletSineBasis_apply] at ho
  have h := real_inner_smul_right (normalizedGraphMode z hR k) (cubeSineGraph z hR l) (graphWeight R l)⁻¹
  change ⟪normalizedGraphMode z hR k, normalizedGraphMode z hR l⟫_ℝ =
    (graphWeight R l)⁻¹ * ⟪normalizedGraphMode z hR k, cubeSineGraph z hR l⟫_ℝ at h
  rw [h, inner_normalizedGraphMode, h10Value_cubeSineGraph, ho]
  by_cases he : k = l
  · subst l
    rw [ite_eq_left rfl, mul_one, inv_mul_cancel₀ (graphWeight_pos R k).ne']
  · simp only [ite_eq_right he, mul_zero]

private theorem h10Hilbert_eq_zero_of_value_eq_zero {U : Set (Vec d)} (hU : IsOpen U)
    {v : Rellich.H10HilbertGraph hU} (hv : h10Value hU v = 0) : v = 0 := by
  let w : H1Graph U := H1HilbertGraph.toH1Graph v.val
  have hz : w.val.1 = 0 := hv
  have hval : w.toH1Function.toFun = (0 : H1Graph U).toH1Function.toFun := by
    change (⇑w.val.1 : Vec d → ℝ) = ⇑(0 : ScalarLp U 2)
    rw [hz]
  have hgrad : w.val.2 = 0 := by
    apply Lp.ext
    have he : ∀ i : Fin d, (fun x => (w.val.2 x).toVec i) =ᵐ[volumeOn U]
        (fun x => ((0 : HilbertVectorLp U 2) x).toVec i) :=
      H1Function.grad_coord_ae_eq_of_toFun_eq hU w.toH1Function
        (0 : H1Graph U).toH1Function hval
    filter_upwards [ae_all_iff.mpr he] with x hx
    have h := congrArg Vec.toHilbertVec (funext hx)
    simpa only [Vec.toHilbertVec_toVec] using h
  have hw : w = 0 := Subtype.ext (Prod.ext hz hgrad)
  apply Subtype.ext
  change v.val = 0
  have he : H1HilbertGraph.ofH1Graph w = v.val :=
    H1HilbertGraph.ofH1Graph_toH1Graph v.val
  rw [← he, hw]
  apply Subtype.ext
  exact map_zero (h1HilbertAmbientEquiv U).symm

private theorem normalizedGraphMode_total (z : Vec d) {R : ℝ} (hR : 0 < R) :
    (Submodule.span ℝ (range (normalizedGraphMode z hR)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  apply (Submodule.mem_bot ℝ).mpr
  apply h10Hilbert_eq_zero_of_value_eq_zero (isOpen_cube z R)
  let b := cubeDirichletSineBasis z hR
  apply b.repr.injective
  ext k
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply, cubeDirichletSineBasis_apply]
  have ho := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (mem_range_self k)) hv
  rw [inner_normalizedGraphMode] at ho
  exact (mul_eq_zero.mp ho).resolve_left (graphWeight_pos R k).ne'

private def graphBasis (z : Vec d) {R : ℝ} (hR : 0 < R) : HilbertBasis (CubeSineIndex d) ℝ H₀[z,R] :=
  HilbertBasis.mkOfOrthogonalEqBot (normalizedGraphMode_orthonormal z hR) (normalizedGraphMode_total z hR)

private theorem graphBasis_apply (z : Vec d) {R : ℝ} (hR : 0 < R) (k : CubeSineIndex d) :
    graphBasis z hR k = normalizedGraphMode z hR k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (normalizedGraphMode_orthonormal z hR)
    (normalizedGraphMode_total z hR)) k

/-- Every zero-boundary Sobolev function expands using its ordinary L² sine
coefficients, with unconditional convergence in the H¹₀ graph norm. -/
theorem hasSum_cubeSineGraph (z : Vec d) {R : ℝ} (hR : 0 < R) (v : H₀[z,R]) :
    HasSum (fun k : CubeSineIndex d => ⟪cubeSineLp z hR k, h10Value (isOpen_cube z R) v⟫_ℝ •
      cubeSineGraph z hR k) v := by
  convert (graphBasis z hR).hasSum_repr v using 1
  funext k
  rw [HilbertBasis.repr_apply_apply, graphBasis_apply, inner_normalizedGraphMode]
  change _ = (_ * _) • ((graphWeight R k)⁻¹ • cubeSineGraph z hR k)
  rw [smul_smul, mul_right_comm, mul_inv_cancel₀ (graphWeight_pos R k).ne', one_mul]

end

end IsotropicDrift.Foundations.CZ
