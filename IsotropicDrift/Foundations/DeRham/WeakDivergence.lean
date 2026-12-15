/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.WeakDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Weak column divergence and solenoidal currents

The column convention from (e.intro.gauge) and the cancellation
div Div H = 0 used in Sections 2 and 4.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The ambient distributional column divergence of a matrix field. -/
def has_column_divergence {d : ℕ} (H : Vec d → Mat d) (J : Vec d → Vec d) : Prop :=
  ∀ (j : Fin d) (φ : WeakTestFunction (univ : Set (Vec d))),
    (∫ x, J x j * φ x) = -(∫ x, ∑ i, H x i j * φ.partialDeriv i x)

/-- Vanishing ambient divergence in the sense of smooth compactly supported tests. -/
def is_solenoidal {d : ℕ} (J : Vec d → Vec d) : Prop :=
  ∀ φ : WeakTestFunction (univ : Set (Vec d)), (∫ x, ∑ j, J x j * φ.partialDeriv j x) = 0

private noncomputable def WeakTestFunction.partialTest {d : ℕ} (φ : WeakTestFunction (univ : Set (Vec d)))
    (j : Fin d) : WeakTestFunction (univ : Set (Vec d)) where
  toFun := φ.partialDeriv j
  contDiff := φ.contDiff.contDiff_fderiv_apply (by simp) |>.comp
    (contDiff_id.prodMk contDiff_const)
  hasCompactSupport := φ.hasCompactSupport.fderiv_apply ℝ (basisVec j)
  tsupport_subset := subset_univ _

private theorem partialTest_comm {d : ℕ} (φ : WeakTestFunction (univ : Set (Vec d)))
    (i j : Fin d) (x : Vec d) :
    (WeakTestFunction.partialTest φ j).partialDeriv i x =
      (WeakTestFunction.partialTest φ i).partialDeriv j x := by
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

private theorem integrable_mul_test {d : ℕ} {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) (φ : WeakTestFunction (univ : Set (Vec d))) :
    Integrable (fun x => f x * φ x) := by
  simpa only [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport
    φ.contDiff.continuous φ.hasCompactSupport

private theorem integrable_mul_partialDeriv {d : ℕ} {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) (φ : WeakTestFunction (univ : Set (Vec d)))
    (i : Fin d) :
    Integrable (fun x => f x * φ.partialDeriv i x) :=
  integrable_mul_test hf (WeakTestFunction.partialTest φ i)

/-- Ambient weak entrywise gradients give the column divergence by taking
the coordinate trace down each column. -/
theorem has_column_divergence_of_hasWeakGradient {d : ℕ} {H : Vec d → Mat d}
    (D : Fin d → Fin d → Vec d → Vec d)
    (hD : ∀ i j, HasWeakGradientOn univ (fun x => H x i j) (D i j))
    (hHloc : ∀ i j, LocallyIntegrable (fun x => H x i j) volume)
    (hDloc : ∀ i j, LocallyIntegrable (fun x => D i j x i) volume) :
    has_column_divergence H (fun x j => ∑ i, D i j x i) := by
  intro j φ
  have h (i : Fin d) : (∫ x, H x i j * φ.partialDeriv i x) =
      -(∫ x, D i j x i * φ x) := by
    simpa only [setIntegral_univ] using
      (hasWeakPartialDerivOn_iff_forall_testFunction.mp (hD i j i) φ)
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_mul_test (hDloc i j) φ),
    integral_finsetSum _ (fun i _ => integrable_mul_partialDeriv (hHloc i j) φ i)]
  simp_rw [h, Finset.sum_neg_distrib, neg_neg]

/-- The weak column divergence of a skew matrix is ambient solenoidal.
Local integrability suffices for both fields. -/
theorem is_solenoidal_of_has_column_divergence {d : ℕ} {H : Vec d → Mat d} {J : Vec d → Vec d}
    (hDiv : has_column_divergence H J)
    (hskew : ∀ᵐ x ∂volume, ∀ i j, H x i j = -H x j i)
    (hHloc : ∀ i j, LocallyIntegrable (fun x => H x i j) volume)
    (hJloc : ∀ j, LocallyIntegrable (fun x => J x j) volume) :
    is_solenoidal J := by
  intro φ
  let ψ := WeakTestFunction.partialTest φ
  let A (i j : Fin d) := ∫ x, H x i j * (ψ j).partialDeriv i x
  have hA (i j : Fin d) : A i j = -A j i := by
    dsimp only [A]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hskew] with x hx
    change H x i j * (ψ j).partialDeriv i x = -(H x j i * (ψ i).partialDeriv j x)
    rw [hx i j, show (ψ j).partialDeriv i x = (ψ i).partialDeriv j x from partialTest_comm φ i j x,
      neg_mul]
  have hsum : (∑ j : Fin d, ∑ i : Fin d, A i j) = 0 := by
    have hc : (∑ j : Fin d, ∑ i : Fin d, A i j) = -(∑ j : Fin d, ∑ i : Fin d, A i j) := by
      calc
        _ = ∑ j : Fin d, ∑ i : Fin d, A j i := Finset.sum_comm
        _ = ∑ j : Fin d, ∑ i : Fin d, -A i j := by
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hA j i
        _ = _ := by simp_rw [Finset.sum_neg_distrib]
    linarith
  rw [integral_finsetSum _ (fun j _ => integrable_mul_partialDeriv (hJloc j) φ j)]
  change (∑ j : Fin d, ∫ x, J x j * ψ j x) = 0
  have hp (j : Fin d) : (∫ x, J x j * ψ j x) = -(∑ i : Fin d, A i j) := by
    rw [hDiv j (ψ j),
      integral_finsetSum _ (fun i _ => integrable_mul_partialDeriv (hHloc i j) (ψ j) i)]
  simp_rw [hp]
  rw [Finset.sum_neg_distrib, hsum, neg_zero]

end IsotropicDrift.Foundations.DeRham
