/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import PDEFoundation.Sobolev.WeakDerivative.Algebra
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.ZeroBoundary

/-!
# Linear structure of the zero-trace Dirichlet relation

For the relation `IsDirichletSolution` with zero data (Section 11) the solutions for fluxes
`F`, `F'` combine to the solution for `F + t F'`. This is the linearity used for the operator
`F ↦ 𝐯 d_F` of Section 11.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.PatchB

open Construction PDE

variable {d : ℕ} {U : Set (Vec d)}

private theorem tendsto_eLpNorm_comb {μ : Measure (Vec d)} (t : ℝ) {f g : ℕ → Vec d → ℝ}
    {F G : Vec d → ℝ}
    (h1 : Tendsto (fun n => eLpNorm (fun x => f n x - F x) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => g n x - G x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => (f n x + t * g n x) - (F x + t * G x)) 2 μ)
      atTop (𝓝 0) := by
  have hs := h1.add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |t|) h2
    (Or.inr ENNReal.ofReal_ne_top))
  rw [mul_zero, add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun n => bot_le)
    (fun n => ?_)
  have : (fun x => (f n x + t * g n x) - (F x + t * G x)) =
      (fun x => f n x - F x) + t • fun x => g n x - G x := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this]
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  gcongr
  refine (eLpNorm_const_smul_le (c := t)).trans_eq ?_
  rw [Real.enorm_eq_ofReal_abs]

/-- The linear combination `w + t w'` of two functions of `H¹₀(U)`. -/
noncomputable def h10Comb (w w' : H10Function U) (t : ℝ) : H10Function U where
  toH1Function := w.toH1Function + t • w'.toH1Function
  approx := fun n x => w.approx n x + t * w'.approx n x
  approx_smooth := fun n => (w.approx_smooth n).add (contDiff_const.mul (w'.approx_smooth n))
  approx_hasCompactSupport := fun n =>
    (w.approx_hasCompactSupport n).add ((w'.approx_hasCompactSupport n).mul_left)
  approx_support_subset := fun n => by
    refine (closure_mono (Function.support_add _ _)).trans ?_
    rw [closure_union]
    refine union_subset (w.approx_support_subset n) ?_
    exact (closure_mono (Function.support_mul_subset_right _ _)).trans (w'.approx_support_subset n)
  tendsto_approx := by
    simp only [H1Function.add_toFun, H1Function.smul_toFun]
    exact tendsto_eLpNorm_comb t w.tendsto_approx w'.tendsto_approx
  tendsto_approx_grad := fun i => by
    have hd : ∀ n x, (fderiv ℝ (fun x => w.approx n x + t * w'.approx n x) x) (basisVec i) =
        (fderiv ℝ (w.approx n) x) (basisVec i) + t * (fderiv ℝ (w'.approx n) x) (basisVec i) := by
      intro n x
      rw [fderiv_fun_add ((w.approx_smooth n).differentiable (by simp) x)
        (((w'.approx_smooth n).differentiable (by simp) x).const_mul t),
        fderiv_const_mul ((w'.approx_smooth n).differentiable (by simp) x)]
      simp
    simp only [hd, H1Function.add_grad, H1Function.smul_grad, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact tendsto_eLpNorm_comb t (w.tendsto_approx_grad i) (w'.tendsto_approx_grad i)

private theorem vecDot_flux_comb (A : Mat d) (t : ℝ) (Du Du' F F' g : Vec d) :
    vecDot (matVecMul A (Du + t • Du') + (F + t • F')) g =
      vecDot (matVecMul A Du + F) g + t * vecDot (matVecMul A Du' + F') g := by
  have hm : matVecMul A (Du + t • Du') = matVecMul A Du + t • matVecMul A Du' := by
    funext i
    simp only [matVecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hv : matVecMul A (Du + t • Du') + (F + t • F') =
      (matVecMul A Du + F) + t • (matVecMul A Du' + F') := by
    rw [hm]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hv]
  simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A zero-trace `H¹₀` representative of `IsW10pIn` data. -/
theorem exists_h10_of_isW10pIn {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (h : IsW10pIn 2 U f Df) :
    ∃ w : H10Function U, w.toFun =ᵐ[volume.restrict U] f ∧ w.grad =ᵐ[volume.restrict U] Df := by
  obtain ⟨q, ⟨happrox⟩, hq1, hq2⟩ := h
  exact ⟨q.toH1Function.toH10Function happrox, hq1, hq2⟩

/-- `IsW10pIn` is closed under linear combinations. -/
theorem isW10pIn_comb {f f' : Vec d → ℝ} {Df Df' : Vec d → Vec d}
    (h : IsW10pIn 2 U f Df) (h' : IsW10pIn 2 U f' Df') (t : ℝ) :
    IsW10pIn 2 U (fun x => f x + t * f' x) (fun x => Df x + t • Df' x) := by
  obtain ⟨w, hw1, hw2⟩ := exists_h10_of_isW10pIn h
  obtain ⟨w', hw1', hw2'⟩ := exists_h10_of_isW10pIn h'
  refine ⟨(h10Comb w w' t).toH1Function.toW1pFunction,
    (h10Comb w w' t).hasSupportedSmoothApproximation, ?_, ?_⟩
  · filter_upwards [hw1, hw1'] with x hx hx'
    change w.toFun x + t * w'.toFun x = _
    rw [hx, hx']
  · filter_upwards [hw2, hw2'] with x hx hx'
    change w.grad x + t • w'.grad x = _
    rw [hx, hx']

/-- Solutions of the zero-trace Dirichlet relation combine linearly with the fluxes
(Section 11, linearity in `F`). -/
theorem isDirichletSolution_comb {B : Set (Vec d)} {A : Vec d → Mat d}
    {F F' : Vec d → Vec d} {u u' : Vec d → ℝ} {Du Du' : Vec d → Vec d}
    (h : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (h' : IsDirichletSolution B A F' (fun _ => 0) (fun _ => 0) (fun _ => 0) u' Du') (t : ℝ) :
    IsDirichletSolution B A (fun x => F x + t • F' x) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun x => u x + t * u' x) (fun x => Du x + t • Du' x) := by
  obtain ⟨hg, hDg, hgw, hu, hDu, huw, hW, hweak⟩ := h
  obtain ⟨-, -, -, hu', hDu', huw', hW', hweak'⟩ := h'
  refine ⟨hg, hDg, hgw, hu.add (hu'.const_mul t), fun i => (hDu i).add ((hDu' i).const_mul t),
    ?_, ?_, ?_⟩
  · have hl : ∀ {v : Vec d → ℝ}, MemLp v 2 (volume.restrict B) →
        LocallyIntegrable v (volumeOn B) := fun hv => hv.locallyIntegrable (by norm_num)
    exact huw.add (huw'.smul t) (hl hu) ((hl hu').smul t) (fun i => hl (hDu i))
      (fun i => (hl (hDu' i)).smul t)
  · simpa only [sub_zero] using isW10pIn_comb (by simpa only [sub_zero] using hW)
      (by simpa only [sub_zero] using hW') t
  · intro ψ
    obtain ⟨i1, i2, i3⟩ := hweak ψ
    obtain ⟨j1, j2, j3⟩ := hweak' ψ
    have hfun : (fun x => vecDot (matVecMul (A x) ((fun x => Du x + t • Du' x) x) +
        (fun x => F x + t • F' x) x) (ψ.grad x)) = fun x =>
        vecDot (matVecMul (A x) (Du x) + F x) (ψ.grad x) +
          t * vecDot (matVecMul (A x) (Du' x) + F' x) (ψ.grad x) :=
      funext fun x => vecDot_flux_comb (A x) t (Du x) (Du' x) (F x) (F' x) (ψ.grad x)
    refine ⟨?_, by simpa only [zero_mul] using integrableOn_zero, ?_⟩
    · rw [hfun]
      exact i1.add (j1.const_mul t)
    · rw [hfun, integral_add i1 (j1.const_mul t), integral_const_mul, i3, j3]
      simp

/-- The relation `IsDirichletSolution` only sees the flux up to a.e. equality on the domain. -/
theorem isDirichletSolution_congr_flux {B : Set (Vec d)} {A : Vec d → Mat d}
    {F F' : Vec d → Vec d} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (hF : ∀ᵐ x ∂volume.restrict B, F x = F' x) :
    IsDirichletSolution B A F' (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ψ => ?_⟩
  obtain ⟨i1, i2, i3⟩ := h8 ψ
  have he : ∀ᵐ x ∂volume.restrict B, vecDot (matVecMul (A x) (Du x) + F x) (ψ.grad x) =
      vecDot (matVecMul (A x) (Du x) + F' x) (ψ.grad x) := by
    filter_upwards [hF] with x hx
    rw [hx]
  exact ⟨i1.congr_fun_ae he, i2, (integral_congr_ae he).symm.trans i3⟩

end IsotropicDrift.Foundations.PatchB

end
