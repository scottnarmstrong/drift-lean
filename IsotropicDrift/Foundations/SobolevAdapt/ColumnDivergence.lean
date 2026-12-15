/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
public import PDEFoundation.Sobolev.H1.Pairing
public import IsotropicDrift.Foundations.DeRham.WeakDivergence
import PDEFoundation.Sobolev.Ch4.Local
import PDEFoundation.PDE.Ch4.ProductTest

/-! # Distributional column divergence of a Sobolev product

Used for the product rules of Section 2 and the update of Section 11 of an earlier version. The column convention differentiates
entry `i, j` in coordinate `i`, so the differentiated multiplier pairs
with the transpose of the field.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open PDE MeasureTheory Filter
open scoped ENNReal Topology

/-- Against compact smooth tests the column divergence of a scalar–matrix
product is `a Div H + Hᵀ ∇a`. The summands on both sides are integrable
because each entry and each weak partial derivative is square integrable. -/
theorem integral_columnDivergence_mul {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (a : H1Function U) (H : Fin d → Fin d → H1Function U) (j : Fin d)
    (φ : WeakTestFunction U) :
    (∫ x in U, ∑ i, a.toFun x * (H i j).toFun x * φ.partialDeriv i x) =
      -∫ x in U, (a.toFun x * (∑ i, (H i j).grad x i) +
        (∑ i, (H i j).toFun x * a.grad x i)) * φ.toFun x := by
  let b (i : Fin d) (x : Vec d) := a.toFun x * (H i j).toFun x * φ.partialDeriv i x
  let g (i : Fin d) (x : Vec d) :=
    (a.toFun x * (H i j).grad x i + (H i j).toFun x * a.grad x i) * φ.toFun x
  have hL (i : Fin d) : Integrable (b i) (volumeOn U) := by
    apply Ch4Infra.integrableOn_mul_of_compactSupport hU ?_
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (basisVec i)) ?_
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        (memLp_one_iff_integrable.mp (a.memL2.fun_mul (H i j).memL2)).locallyIntegrable
    · exact (tsupport_fderiv_apply_subset ℝ (basisVec i)).trans φ.tsupport_subset
  have hR (i : Fin d) : Integrable (g i) (volumeOn U) := by
    apply Ch4Infra.integrableOn_mul_of_compactSupport hU ?_ φ.contDiff.continuous
      φ.hasCompactSupport φ.tsupport_subset
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      (memLp_one_iff_integrable.mp
        ((a.memL2.fun_mul ((H i j).gradMemL2 i)).add
          ((H i j).memL2.fun_mul (a.gradMemL2 i)))).locallyIntegrable
  have hweak (i : Fin d) : (∫ x, b i x ∂volumeOn U) = -∫ x, g i x ∂volumeOn U :=
    hasWeakPartialDerivOn_iff_forall_testFunction.mp
      (hasWeakGradientOn_mul hU a (H i j) i) φ
  change (∫ x, ∑ i, b i x ∂volumeOn U) = _
  have heq (x : Vec d) :
      (a.toFun x * (∑ i, (H i j).grad x i) +
        (∑ i, (H i j).toFun x * a.grad x i)) * φ.toFun x = ∑ i, g i x := by
    simp only [g, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, add_mul]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hweak i

/-- Column divergence represented by a vector field on an open domain. -/
def HasColumnDivergenceOn {d : ℕ} (U : Set (Vec d)) (H : Vec d → Mat d)
    (J : Vec d → Vec d) : Prop :=
  ∀ j : Fin d, ∀ φ : WeakTestFunction U,
    (∫ x in U, vecDot (fun i => H x i j) (φ.grad x)) = -∫ x in U, J x j * φ.toFun x

/-- The domain formulation recovers the library ambient column divergence. -/
theorem hasColumnDivergenceOn_univ_iff {d : ℕ} {H : Vec d → Mat d} {J : Vec d → Vec d} :
    HasColumnDivergenceOn Set.univ H J ↔ IsotropicDrift.Foundations.DeRham.has_column_divergence H J := by
  unfold HasColumnDivergenceOn IsotropicDrift.Foundations.DeRham.has_column_divergence
  simp only [setIntegral_univ, vecDot, WeakTestFunction.grad_apply]
  exact forall_congr' fun j => forall_congr' fun φ => ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩

private theorem weak_divergence_test_h10 {d : ℕ} {U : Set (Vec d)} {F : Vec d → Vec d}
    {f : Vec d → ℝ} (hF : MemVectorL2On U F) (hf : MemL2On U f)
    (hdiv : ∀ φ : WeakTestFunction U,
      (∫ x in U, vecDot (F x) (φ.grad x)) = -∫ x in U, f x * φ.toFun x)
    (u : H10Function U) :
    (∫ x in U, vecDot (F x) (u.toH1Function.grad x)) =
      -∫ x in U, f x * u.toH1Function.toFun x := by
  let φ (n : ℕ) : WeakTestFunction U :=
    ⟨u.approx n, u.approx_smooth n, u.approx_hasCompactSupport n, u.approx_support_subset n⟩
  have hleft := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm
    hF (fun n => (φ n).grad_memVectorL2On) u.toH1Function.gradMemL2 u.tendsto_approx_grad
  have hright := tendsto_setIntegral_mul_of_tendsto_eLpNorm
    hf (fun n => (φ n).memL2On) u.toH1Function.memL2 u.tendsto_approx
  exact tendsto_nhds_unique hleft (hright.neg.congr fun n => (hdiv (φ n)).symm)

/-- Product rule for a flux with a distributional divergence in `L²`.
Only the divergence of each column is required, so the rule also applies
when weak derivatives of individual entries are unavailable. -/
theorem HasColumnDivergenceOn.mul_h1 {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    {H : Vec d → Mat d} {J : Vec d → Vec d}
    (hH : ∀ j, MemVectorL2On U (fun x i => H x i j))
    (hJ : MemVectorL2On U J) (hdiv : HasColumnDivergenceOn U H J)
    (a : H1Function U) :
    HasColumnDivergenceOn U (fun x i j => a.toFun x * H x i j)
      (fun x j => a.toFun x * J x j + vecDot (fun i => H x i j) (a.grad x)) := by
  intro j φ
  let F (x : Vec d) : Vec d := fun i => H x i j
  obtain ⟨L, hL, hLip⟩ := Ch4Infra.EucLip.of_contDiff_hasCompactSupport
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  obtain ⟨M, hM⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hAbs : ∀ x, |φ.toFun x| ≤ M := fun x => by simpa using hM x
  let v := Ch4Infra.mulLipH10 hU a hLip hL hAbs φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨hA, _, hsplit⟩ := Ch4Infra.integral_vecDot_productTest_lip
    hU (F := F) (hH j) a hLip hL hAbs φ.hasCompactSupport φ.tsupport_subset
  have htest := weak_divergence_test_h10 (hH j) (hJ j) (hdiv j) v
  have hval : v.toH1Function.toFun = fun x => φ.toFun x * a.toFun x := rfl
  rw [hval, hsplit] at htest
  have hJφ : IntegrableOn (fun x => (a.toFun x * J x j) * φ.toFun x) U := by
    exact (integrableOn_mul_of_memL2On (hJ j) v.toH1Function.memL2).congr
      (Eventually.of_forall fun x => by simp only [hval]; ring)
  have hAφ : IntegrableOn (fun x => vecDot (F x) (a.grad x) * φ.toFun x) U := by
    exact hA.congr (Eventually.of_forall fun x => mul_comm _ _)
  have hleft : (∫ x in U, vecDot (fun i => a.toFun x * H x i j) (φ.grad x)) =
      ∫ x in U, a.toFun x * vecDot (F x) (classicalGradient φ.toFun x) := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [vecDot, Finset.mul_sum, WeakTestFunction.grad_apply, WeakTestFunction.partialDeriv,
      classicalGradient_apply, F, mul_assoc]
  rw [hleft]
  simp_rw [add_mul]
  rw [integral_add hJφ hAφ]
  have hJφeq : (∫ x in U, (a.toFun x * J x j) * φ.toFun x) =
      ∫ x in U, J x j * (φ.toFun x * a.toFun x) := by
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hAφeq : (∫ x in U, vecDot (F x) (a.grad x) * φ.toFun x) =
      ∫ x in U, φ.toFun x * vecDot (F x) (a.grad x) :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [hJφeq, hAφeq]
  linarith only [htest]

end IsotropicDrift.Foundations.SobolevAdapt
