/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.WeakDerivative
import PDEFoundation.Sobolev.Ch4.Local
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Skew divergence on open sets

The proofs localize the ambient cancellation from
`IsotropicDrift.Foundations.DeRham.WeakDivergence` to arbitrary open sets.
-/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Filter Set

variable {d : ℕ} {V : Set (Vec d)}

private noncomputable def partialTest (φ : WeakTestFunction V)
    (j : Fin d) : WeakTestFunction V where
  toFun := φ.partialDeriv j
  contDiff := φ.contDiff.contDiff_fderiv_apply (by simp) |>.comp
    (contDiff_id.prodMk contDiff_const)
  hasCompactSupport := φ.hasCompactSupport.fderiv_apply ℝ (basisVec j)
  tsupport_subset := (tsupport_fderiv_apply_subset ℝ (basisVec j)).trans φ.tsupport_subset

private theorem partialTest_comm (φ : WeakTestFunction V)
    (i j : Fin d) (x : Vec d) :
    (partialTest φ j).partialDeriv i x =
      (partialTest φ i).partialDeriv j x := by
  have hfd := φ.contDiff.fderiv_right (m := 1) (by simp)
  have hF := (hfd.differentiable one_ne_zero x).hasFDerivAt
  have hparam (k : Fin d) :
      HasFDerivAt (φ.partialDeriv k)
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec k)).comp
          (fderiv ℝ (fderiv ℝ φ.toFun) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec k)).hasFDerivAt.comp x hF
  have hsymm := (φ.contDiff.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp : minSmoothness ℝ 2 ≤ (⊤ : ℕ∞))
  change fderiv ℝ (φ.partialDeriv j) x (basisVec i) =
    fderiv ℝ (φ.partialDeriv i) x (basisVec j)
  rw [(hparam j).fderiv, (hparam i).fderiv]
  exact hsymm (basisVec i) (basisVec j)

private theorem integrable_partialTest_mul (hV : IsOpen V) {f : Vec d → ℝ}
    (hf : LocallyIntegrableOn f V volume) (φ : WeakTestFunction V) (j : Fin d) :
    IntegrableOn (fun x => f x * φ.partialDeriv j x) V :=
  Ch4Infra.integrableOn_mul_of_compactSupport hV hf (partialTest φ j).contDiff.continuous
    (partialTest φ j).hasCompactSupport (partialTest φ j).tsupport_subset

/-- The column divergence of a skew matrix has zero distributional divergence. -/
theorem integral_columnDivergence_dot_grad_eq_zero (hV : IsOpen V)
    {H : Vec d → Mat d} {D : Fin d → Fin d → Vec d → Vec d}
    (hD : ∀ i j, HasWeakGradientOn V (fun x => H x i j) (D i j))
    (hskew : ∀ᵐ x ∂volumeOn V, ∀ i j, H x i j = -H x j i)
    (hDloc : ∀ i j, LocallyIntegrableOn (fun x => D i j x i) V volume)
    (φ : WeakTestFunction V) :
    (∫ x in V, ∑ j, (∑ i, D i j x i) * φ.partialDeriv j x) = 0 := by
  let A (i j : Fin d) := ∫ x in V, H x i j * (partialTest φ j).partialDeriv i x
  have hA (i j : Fin d) : A i j = -A j i := by
    dsimp only [A]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hskew] with x hx
    rw [hx i j, partialTest_comm φ i j x, neg_mul]
  have hsum : (∑ j : Fin d, ∑ i : Fin d, A i j) = 0 := by
    have hc : (∑ j : Fin d, ∑ i : Fin d, A i j) = -(∑ j : Fin d, ∑ i : Fin d, A i j) := by
      calc
        _ = ∑ j : Fin d, ∑ i : Fin d, A j i := Finset.sum_comm
        _ = ∑ j : Fin d, ∑ i : Fin d, -A i j := by simp only [← hA]
        _ = _ := by simp only [Finset.sum_neg_distrib]
    linarith only [hc]
  have hw (i j : Fin d) :
      (∫ x in V, D i j x i * φ.partialDeriv j x) = -A i j := by
    have he := hasWeakPartialDerivOn_iff_forall_testFunction.mp (hD i j i) (partialTest φ j)
    change A i j = -(∫ x in V, D i j x i * φ.partialDeriv j x) at he
    linarith only [he]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ =>
    integrable_partialTest_mul hV (hDloc i j) φ j))]
  simp_rw [integral_finsetSum _ (fun i _ => integrable_partialTest_mul hV (hDloc i _) φ _),
    hw, Finset.sum_neg_distrib, hsum, neg_zero]

end IsotropicDrift.Foundations
