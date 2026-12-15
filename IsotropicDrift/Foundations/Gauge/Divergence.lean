/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.Integrability
import IsotropicDrift.Foundations.Gauge.Skew
import PDEFoundation.Sobolev.Ch4.Local

/-! # Distributional divergence of the gauged drift -/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Filter Set
open scoped ENNReal

/-- The two drifts in the second identity of `e.gauge.identity` have
the same distributional divergence. Both pairings are integrable. -/
theorem gauge_drift_divergence {d : ℕ} (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V)
    {a h : Vec d → Mat d} {b Dρ : Vec d → Vec d} {ρ : Vec d → ℝ} {M : ℝ}
    {Dh : Fin d → Fin d → Vec d → Vec d}
    (ha : ∀ i j, AEStronglyMeasurable (fun x => a x i j) (volumeOn V))
    (hM : ∀ᵐ x ∂volumeOn V, ∀ z, vecEuclideanNorm (matVecMul (a x) z) ≤
      M * vecEuclideanNorm z)
    (hρ : W1pLoc V (ENNReal.ofReal (2 * d)) ρ)
    (hDρ : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dρ x i))
    (hb : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => b x i))
    (hw : ∀ i j, HasWeakGradientOn V (fun x => h x i j) (Dh i j))
    (hDh : ∀ i j k, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dh i j x k))
    (hs : ∀ x ∈ V, ∀ i j, h x i j = -h x j i)
    (φ : WeakTestFunction V) :
    let F (x : Vec d) (j : Fin d) := matVecMul (a x).transpose (Dρ x) j + ρ x * b x j
    let G := gaugedDrift a b ρ Dρ Dh
    IntegrableOn (fun x => ∑ j, F x j * φ.partialDeriv j x) V ∧
    IntegrableOn (fun x => ∑ j, G x j * φ.partialDeriv j x) V ∧
    (∫ x in V, ∑ j, F x j * φ.partialDeriv j x) =
      ∫ x in V, ∑ j, G x j * φ.partialDeriv j x := by
  dsimp only
  let F (x : Vec d) (j : Fin d) := matVecMul (a x).transpose (Dρ x) j + ρ x * b x j
  let J (x : Vec d) (j : Fin d) := ∑ i, Dh i j x i
  have hexp : 1 ≤ ENNReal.ofReal (2 * (d : ℝ)) := one_le_two.trans (gauge_two_le_exp hd)
  have hrt : MemLpLocOn V ∞ ρ :=
    memLpLocOn_top_of_w1pLoc (by omega) hV (by
      have hr : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [hr]) hρ
  have hat (i j : Fin d) : MemLpLocOn V ∞ (fun x => a x i j) :=
    fun K _ hKV => (memLp_top_matrix_entry ha hM i j).mono_measure
      (Measure.restrict_mono_set volume hKV)
  have hFl (j : Fin d) : LocallyIntegrableOn (fun x => F x j) V volume := by
    have hA : MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => ∑ i, a x i j * Dρ x i) :=
      MemLpLocOn.finsetSum Finset.univ (fun i _ => (hat i j).mul (hDρ i))
    exact (hA.locallyIntegrableOn hV hexp).add ((hrt.mul (hb j)).locallyIntegrableOn hV hexp)
  have hDl (i j : Fin d) : LocallyIntegrableOn (fun x => Dh i j x i) V volume :=
    (hDh i j i).locallyIntegrableOn hV hexp
  have hJl (j : Fin d) : LocallyIntegrableOn (fun x => J x j) V volume :=
    (MemLpLocOn.finsetSum Finset.univ (fun i _ => hDh i j i)).locallyIntegrableOn hV hexp
  have htest {f : Vec d → ℝ} (hf : LocallyIntegrableOn f V volume) (i : Fin d) :
      IntegrableOn (fun x => f x * φ.partialDeriv i x) V :=
    Ch4Infra.integrableOn_mul_of_compactSupport hV hf
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i))
      ((tsupport_fderiv_apply_subset ℝ (basisVec i)).trans φ.tsupport_subset)
  have hFi : IntegrableOn (fun x => ∑ j, F x j * φ.partialDeriv j x) V :=
    integrable_finsetSum _ (fun j _ => htest (hFl j) j)
  have hJi : IntegrableOn (fun x => ∑ j, J x j * φ.partialDeriv j x) V :=
    integrable_finsetSum _ (fun j _ => htest (hJl j) j)
  have hz : (∫ x in V, ∑ j, J x j * φ.partialDeriv j x) = 0 :=
    integral_columnDivergence_dot_grad_eq_zero hV hw
      ((ae_restrict_mem hV.measurableSet).mono fun x hx => hs x hx) hDl φ
  have he (x : Vec d) : (∑ j, gaugedDrift a b ρ Dρ Dh x j * φ.partialDeriv j x) =
      (∑ j, F x j * φ.partialDeriv j x) - ∑ j, J x j * φ.partialDeriv j x := by
    simp only [gaugedDrift, F, J, sub_mul, Finset.sum_sub_distrib]
  refine ⟨hFi, ?_, ?_⟩
  · simp only [he]
    exact hFi.sub hJi
  · change (∫ x in V, ∑ j, F x j * φ.partialDeriv j x) = _
    simp only [he, integral_sub hFi hJi, hz, sub_zero]

end IsotropicDrift.Foundations
