/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.PatchA.Lemmas
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct

/-!
# Linearity of the data and of the Dirichlet solution

The data `(F, v, ξ)` of `l.patch`(a) (Section 11) form a linear space, and the solution
`d_F` of Section 11 depends linearly on `F`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE PatchCore

variable {d : ℕ}

/-- `𝐜ᵗ` is additive. -/
theorem matTVec_add_smul (A : Mat d) (v w : Vec d) (t : ℝ) :
    matTVec A (v + t • w) = matTVec A v + t • matTVec A w := by
  funext i
  simp only [matTVec, matVecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `1_D` is linear. -/
theorem vecIndicator_add_smul (S : Set (Vec d)) (F F' : Vec d → Vec d) (t : ℝ) (x : Vec d) :
    vecIndicator S (fun y => F y + t • F' y) x =
      vecIndicator S F x + t • vecIndicator S F' x := by
  by_cases hx : x ∈ S
  · simp only [vecIndicator, ite_eq_left hx]
  · simp only [vecIndicator, ite_eq_right hx, smul_zero, add_zero]

private theorem vecMemLp_add_smul {S : Set (Vec d)} {q : ℝ≥0∞} {F F' : Vec d → Vec d}
    (h : VecMemLp q S F) (h' : VecMemLp q S F') (t : ℝ) :
    VecMemLp q S (fun x => F x + t • F' x) := fun i =>
  (h i).add ((h' i).const_mul t)

/-- Weak gradients on `ℝ^d` are linear in the function. -/
theorem hasWeakGradientOn_univ_add_smul {u u' : Vec d → ℝ} {G G' : Vec d → Vec d}
    (h : HasWeakGradientOn univ u G) (h' : HasWeakGradientOn univ u' G')
    (hu : LocallyIntegrable u volume) (hu' : LocallyIntegrable u' volume)
    (hG : ∀ i, LocallyIntegrable (fun x => G x i) volume)
    (hG' : ∀ i, LocallyIntegrable (fun x => G' x i) volume) (t : ℝ) :
    HasWeakGradientOn univ (fun x => u x + t * u' x) (fun x => G x + t • G' x) := by
  intro i φ hφ hc hs
  have hg : Continuous (fun x => fderiv ℝ φ x (basisVec i)) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgc : HasCompactSupport (fun x => fderiv ℝ φ x (basisVec i)) :=
    hc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  have i1 : Integrable (fun x => u x * fderiv ℝ φ x (basisVec i)) volume :=
    hu.integrable_smul_right_of_hasCompactSupport hg hgc
  have i2 : Integrable (fun x => u' x * fderiv ℝ φ x (basisVec i)) volume :=
    hu'.integrable_smul_right_of_hasCompactSupport hg hgc
  have i3 : Integrable (fun x => G x i * φ x) volume :=
    (hG i).integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  have i4 : Integrable (fun x => G' x i * φ x) volume :=
    (hG' i).integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  have e := h i φ hφ hc hs
  have e' := h' i φ hφ hc hs
  simp only [Measure.restrict_univ] at e e' ⊢
  have l : (fun x => (u x + t * u' x) * fderiv ℝ φ x (basisVec i)) =
      fun x => u x * fderiv ℝ φ x (basisVec i) +
        t * (u' x * fderiv ℝ φ x (basisVec i)) := by
    funext x
    ring
  have r : (fun x => (G x + t • G' x) i * φ x) =
      fun x => G x i * φ x + t * (G' x i * φ x) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [l, r, integral_add i1 (i2.const_mul t), integral_add i3 (i4.const_mul t),
    integral_const_mul, integral_const_mul, e, e']
  ring

/-- The data `(F, v, ξ)` of `l.patch`(a) are closed under linear combinations. -/
theorem patchData_add_smul (hd : 3 ≤ d) {D : Hole d} {c : Vec d → Mat d}
    {F F' Dv Dv' ξ ξ' : Vec d → Vec d} {v v' : Vec d → ℝ}
    (h : PatchData D c F v Dv ξ) (h' : PatchData D c F' v' Dv' ξ') (t : ℝ) :
    PatchData D c (fun x => F x + t • F' x) (fun x => v x + t * v' x)
      (fun x => Dv x + t • Dv' x) (fun x => ξ x + t • ξ' x) := by
  obtain ⟨hF, hv, hg, hDv, hξ, ⟨S, hS, hSD, h0⟩, hdiv⟩ := h
  obtain ⟨hF', hv', hg', hDv', hξ', ⟨S', hS', hSD', h0'⟩, hdiv'⟩ := h'
  have hq : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hloc {G : Vec d → Vec d} (hG : VecMemLp (2 * d : ℕ) univ G) (i : Fin d) :
      LocallyIntegrable (fun x => G x i) volume := by
    have h : MemLp (fun x => G x i) (2 * d : ℕ) volume := by
      simpa only [Measure.restrict_univ] using hG i
    exact h.locallyIntegrable hq
  refine ⟨vecMemLp_add_smul hF hF' t, hv.add (hv'.const_mul t),
    hasWeakGradientOn_univ_add_smul hg hg' (hv.locallyIntegrable hq)
      (hv'.locallyIntegrable hq) (hloc hDv) (hloc hDv') t,
    vecMemLp_add_smul hDv hDv' t, vecMemLp_add_smul hξ hξ' t,
    ⟨S ∪ S', hS.union hS', union_subset hSD hSD', ?_⟩, ?_⟩
  · filter_upwards [h0, h0'] with x hx hx' hxS
    have a := hx fun h => hxS (Or.inl h)
    have b := hx' fun h => hxS (Or.inr h)
    exact ⟨by rw [a.1, b.1, mul_zero, add_zero], by rw [a.2.1, b.2.1, smul_zero, add_zero],
      by rw [a.2.2, b.2.2, smul_zero, add_zero]⟩
  · have he : (fun x => matTVec (c x) (Dv x + t • Dv' x) + (ξ x + t • ξ' x)) =
        fun x => (matTVec (c x) (Dv x) + ξ x) + t • (matTVec (c x) (Dv' x) + ξ' x) := by
      funext x
      rw [matTVec_add_smul, smul_add]
      abel
    rw [he]
    have hl := locallyIntegrableOn_univ.mp hdiv.1
    have hl' := locallyIntegrableOn_univ.mp hdiv'.1
    refine ⟨(hl.add (hl'.smul t)).locallyIntegrableOn _, fun φ hφ hc hs => ?_⟩
    have e := hdiv.2 φ hφ hc hs
    have e' := hdiv'.2 φ hφ hc hs
    simp only [Measure.restrict_univ] at e e' ⊢
    have i1 := integrable_vecDot_testGradient hl hφ hc
    have i2 := integrable_vecDot_testGradient hl' hφ hc
    have l : (fun x => vecDot ((matTVec (c x) (Dv x) + ξ x) +
          t • (matTVec (c x) (Dv' x) + ξ' x)) (fun i => fderiv ℝ φ x (basisVec i))) =
        fun x => vecDot (matTVec (c x) (Dv x) + ξ x) (fun i => fderiv ℝ φ x (basisVec i)) +
          t * vecDot (matTVec (c x) (Dv' x) + ξ' x)
            (fun i => fderiv ℝ φ x (basisVec i)) := by
      funext x
      simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [l, integral_add i1 (i2.const_mul t), integral_const_mul, e, e', mul_zero, add_zero]

/-- The zero-trace solution of Section 11 is linear in the load. -/
theorem isDirichletSolution_add_smul {B : Set (Vec d)} {A : Vec d → Mat d}
    {F F' Du Du' : Vec d → Vec d} {u u' : Vec d → ℝ}
    (h : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (h' : IsDirichletSolution B A F' (fun _ => 0) (fun _ => 0) (fun _ => 0) u' Du')
    (t : ℝ) :
    IsDirichletSolution B A (fun x => F x + t • F' x) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun x => u x + t * u' x) (fun x => Du x + t • Du' x) := by
  obtain ⟨w, hw1, hw2⟩ := patch_h10_of_dirichlet_solution h
  obtain ⟨w', hw1', hw2'⟩ := patch_h10_of_dirichlet_solution h'
  obtain ⟨s, hs⟩ := Foundations.exists_h10_smul (-t) w'
  obtain ⟨z, hz⟩ := Foundations.exists_h10_sub w s
  have hzf : z.toH1Function.toFun =ᵐ[volume.restrict B] fun x => u x + t * u' x := by
    filter_upwards [hw1, hw1'] with x hx hx'
    rw [hz, H1Function.sub_toFun, hs, H1Function.smul_toFun]
    simp only [hx, hx']
    ring
  have hzg : z.toH1Function.grad =ᵐ[volume.restrict B]
      fun x => Du x + t • Du' x := by
    filter_upwards [hw2, hw2'] with x hx hx'
    rw [hz, H1Function.sub_grad, hs, H1Function.smul_grad]
    simp only [hx, hx']
    rw [neg_smul, sub_neg_eq_add]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.add (h'.2.2.2.1.const_mul t),
    vecMemLp_add_smul h.2.2.2.2.1 h'.2.2.2.2.1 t,
    SobolevAdapt.hasWeakGradientOn_congr_ae z.toH1Function.hasWeakGradient hzf hzg, ?_,
    fun ψ => ?_⟩
  · refine ⟨z.toH1Function.toW1pFunction, z.hasSupportedSmoothApproximation, ?_, ?_⟩
    · filter_upwards [hzf] with x hx
      rw [sub_zero]
      exact hx
    · filter_upwards [hzg] with x hx
      rw [sub_zero]
      exact hx
  · have e := h.2.2.2.2.2.2.2 ψ
    have e' := h'.2.2.2.2.2.2.2 ψ
    have l : (fun x => vecDot (matVecMul (A x) (Du x + t • Du' x) + (F x + t • F' x))
          (ψ.grad x)) =
        fun x => vecDot (matVecMul (A x) (Du x) + F x) (ψ.grad x) +
          t * vecDot (matVecMul (A x) (Du' x) + F' x) (ψ.grad x) := by
      funext x
      have hm : matVecMul (A x) (Du x + t • Du' x) =
          matVecMul (A x) (Du x) + t • matVecMul (A x) (Du' x) := by
        have h := matTVec_add_smul (A x).transpose (Du x) (Du' x) t
        simpa only [matTVec, Matrix.transpose_transpose] using h
      rw [hm]
      simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨?_, e.2.1, ?_⟩
    · rw [l]
      exact e.1.add (e'.1.const_mul t)
    · rw [l, integral_add e.1 (e'.1.const_mul t), integral_const_mul, e.2.2, e'.2.2]
      simp only [zero_mul, integral_zero, mul_zero, add_zero]

end IsotropicDrift.Foundations.PatchA
