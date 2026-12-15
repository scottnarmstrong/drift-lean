/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import IsotropicDrift.Foundations.Scaling.ZeroTrace

/-!
# Translation and dilation covariance of the coarse-grained matrix

The paper, Definition `d.cg` and `A4` (Sections 3 and 10): the coarse-grained matrix is
unchanged when the domain is moved by the similarity `y ↦ r y + b` and the coefficient is
transported, `c'(x) = c(r⁻¹ (x - b))`.  Translations are `r = 1`, dilations `b = 0`.
-/

public section

open MeasureTheory Matrix
open IsotropicDrift.Foundations.Scaling PDE

namespace IsotropicDrift.Foundations

variable {d : ℕ}

private theorem memLp_comp_affineInv {U : Set (PDE.Vec d)} (b : PDE.Vec d) {r : ℝ} (hr : 0 < r)
    {f : PDE.Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    MemLp (fun x => f (r⁻¹ • (x - b))) 2 (volume.restrict (affineDomain b r U)) := by
  have h := eLpNormOn_comp_affineInv (U := U) b hr 2 hf.aestronglyMeasurable
  rw [memLp_iff]
  change eLpNormOn (affineDomain b r U) 2 _ < ⊤
  rw [h]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    ENNReal.ofReal_ne_top) hf.eLpNorm_lt_top

private theorem isSolenoidalZero_affine {U : Set (PDE.Vec d)} (b : PDE.Vec d) {r : ℝ} (hr : 0 < r)
    {g : PDE.Vec d → PDE.Vec d} (hg : IsSolenoidalZero U g) :
    IsSolenoidalZero (affineDomain b r U) (fun x => g (r⁻¹ • (x - b))) := by
  refine ⟨fun i => memLp_comp_affineInv b hr (f := fun x => g x i) (hg.1 i), fun ψ => ?_⟩
  set ψ' : PDE.H1Function U := castH1 (affineDomain_inverse U b hr)
    (affineH1 ψ (-(r⁻¹ • b)) (inv_pos.2 hr)) with hψ'
  have hgrad : ∀ y, ψ'.grad y = ψ.grad (r • y + b) := by
    intro y
    simp only [hψ', castH1_grad, affineH1_grad, inv_inv, sub_neg_eq_add, smul_add, smul_smul,
      mul_inv_cancel₀ hr.ne', one_smul]
  have h := setIntegral_comp_affine (U := U) b hr
    (fun x => PDE.vecDot (g (r⁻¹ • (x - b))) (ψ.grad x))
  have h0 : ∫ y in U, PDE.vecDot (g (r⁻¹ • ((r • y + b) - b))) (ψ.grad (r • y + b)) = 0 := by
    have := hg.2 ψ'
    simp only [hgrad] at this
    simpa [add_sub_cancel_right, inv_smul_smul₀ hr.ne'] using this
  rw [h0] at h
  have hrd : (r ^ d)⁻¹ ≠ 0 := inv_ne_zero (pow_pos hr d).ne'
  exact (mul_eq_zero.1 h.symm).resolve_left hrd

theorem cgEnergies_subset_affine {U : Set (PDE.Vec d)} (b : PDE.Vec d) {r : ℝ} (hr : 0 < r)
    (c : PDE.Vec d → PDE.Mat d) (p q : PDE.Vec d) :
    cgEnergies U c p q ⊆
      cgEnergies (affineDomain b r U) (fun x => c (r⁻¹ • (x - b))) p q := by
  rintro e ⟨φ, g, hg, rfl⟩
  refine ⟨affineH10 φ b hr, fun x => g (r⁻¹ • (x - b)), isSolenoidalZero_affine b hr hg, ?_⟩
  have h := integralAverage_comp_affineInv b hr U (fun y => (1 / 2 : ℝ) *
    dotProduct (Sum.elim (p + φ.toH1Function.grad y) (q + g y))
      (Matrix.mulVec (blockMatrix (c y)) (Sum.elim (p + φ.toH1Function.grad y) (q + g y))))
  unfold integralAverage at h
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact h.symm

/-- The set of energies is unchanged by the similarity `y ↦ r y + b`. -/
theorem cgEnergies_affine {U : Set (PDE.Vec d)} (b : PDE.Vec d) {r : ℝ} (hr : 0 < r)
    (c : PDE.Vec d → PDE.Mat d) (p q : PDE.Vec d) :
    cgEnergies (affineDomain b r U) (fun x => c (r⁻¹ • (x - b))) p q = cgEnergies U c p q := by
  refine Set.Subset.antisymm ?_ (cgEnergies_subset_affine b hr c p q)
  have h := cgEnergies_subset_affine (U := affineDomain b r U) (-(r⁻¹ • b)) (inv_pos.2 hr)
    (fun x => c (r⁻¹ • (x - b))) p q
  rw [affineDomain_inverse U b hr] at h
  convert h using 3
  funext x
  simp [smul_add, smul_smul, hr.ne']

/-- **Translation and dilation covariance** of the coarse-grained matrix. -/
theorem IsCoarseGrained.affine {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained U c A)
    (b : PDE.Vec d) {r : ℝ} (hr : 0 < r) :
    IsCoarseGrained (affineDomain b r U) (fun x => c (r⁻¹ • (x - b))) A :=
  ⟨hA.1, fun p q => by rw [cgEnergies_affine b hr]; exact hA.2 p q⟩

open scoped Pointwise in
/-- Translation covariance: `A(U + z; c(· - z)) = A(U; c)`. -/
theorem IsCoarseGrained.translate {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained U c A)
    (z : PDE.Vec d) : IsCoarseGrained (PDE.translateSet z U) (fun x => c (x - z)) A := by
  have := hA.affine z one_pos
  simpa [affineDomain] using this

open scoped Pointwise in
/-- Dilation covariance: `A(r U; c(· / r)) = A(U; c)`. -/
theorem IsCoarseGrained.dilate {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained U c A)
    {r : ℝ} (hr : 0 < r) : IsCoarseGrained (r • U) (fun x => c (r⁻¹ • x)) A := by
  have := hA.affine 0 hr
  simpa [affineDomain, PDE.translateSet] using this

end IsotropicDrift.Foundations
