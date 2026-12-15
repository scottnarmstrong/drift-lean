/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.SobolevAdapt.Density
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PDEFoundation.PDE.WeakDivergenceForm

/-! # Skew cancellation against a product test -/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {V : Set (Vec d)}

private theorem mul_test_tsupport (φ : WeakTestFunction V) (f : Vec d → ℝ) :
    tsupport (fun x => φ.toFun x * f x) ⊆ tsupport φ.toFun := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (by change φ.toFun x * f x = 0; rw [image_eq_zero_of_notMem_tsupport hn, zero_mul])

private noncomputable def mulSmoothTest (hV : IsOpen V) (φ : WeakTestFunction V)
    {f : Vec d → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) : WeakTestFunction V where
  toFun := fun x => φ.toFun x * f x
  contDiff := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ V
    · exact φ.contDiff.contDiffAt.mul ((hf x hx).contDiffAt (hV.mem_nhds hx))
    · have hn : (tsupport φ.toFun)ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds (fun hy => hx (φ.tsupport_subset hy))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact (show ∀ᶠ y in 𝓝 x, y ∉ tsupport φ.toFun from hn).mono
        fun y hy => by change φ.toFun y * f y = 0; rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  hasCompactSupport := φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (mul_test_tsupport φ f)
  tsupport_subset := (mul_test_tsupport φ f).trans φ.tsupport_subset

private theorem hessian_skew_sum (H : Mat d) (Q : Fin d → Fin d → ℝ)
    (hs : ∀ i j, H i j = -H j i) (hq : ∀ i j, Q i j = Q j i) :
    (∑ j, ∑ i, H i j * Q i j) = 0 := by
  have he (i j : Fin d) : H j i * Q j i = -(H i j * Q i j) := by
    rw [hs j i, hq j i, neg_mul]
  have h : (∑ j, ∑ i, H i j * Q i j) = -(∑ j, ∑ i, H i j * Q i j) := by
    calc
      _ = ∑ j, ∑ i, H j i * Q j i := Finset.sum_comm
      _ = ∑ j, ∑ i, -(H i j * Q i j) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => he i j
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith only [h]

private theorem partial_product (hV : IsOpen V) (φ : WeakTestFunction V)
    {u : Vec d → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u V) :
    ∃ ψ : Fin d → WeakTestFunction V,
      (∀ j x, (ψ j).toFun x = φ.toFun x * classicalGradient u x j) ∧
      (∀ x ∈ V, ∃ Q : Fin d → Fin d → ℝ, (∀ i j, Q i j = Q j i) ∧
        ∀ i j, (ψ j).partialDeriv i x =
          φ.partialDeriv i x * classicalGradient u x j + φ.toFun x * Q i j) := by
  let D (j : Fin d) (x : Vec d) := classicalGradient u x j
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ u) V := hu.fderiv_of_isOpen hV (by simp)
  have hD (j : Fin d) : ContDiffOn ℝ (⊤ : ℕ∞) (D j) V :=
    hF.clm_apply contDiffOn_const
  refine ⟨fun j => mulSmoothTest hV φ (hD j), fun j x => rfl, ?_⟩
  intro x hx
  let Q (i j : Fin d) := fderiv ℝ (fderiv ℝ u) x (basisVec i) (basisVec j)
  have hl := (hu x hx).contDiffAt (hV.mem_nhds hx)
  have hs := hl.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ (⊤ : ℕ∞))
  refine ⟨Q, fun i j => hs (basisVec i) (basisVec j), ?_⟩
  have hFd := ((hF x hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  intro i j
  have hDj : HasFDerivAt (D j)
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).comp
        (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec j)).hasFDerivAt.comp x hFd.hasFDerivAt
  have hφ := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (φ.toFun * D j) x (basisVec i) = _
  rw [(hφ.mul hDj).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul,
    WeakTestFunction.partialDeriv, D, Q]
  ring

private theorem integrate_skew_smooth (hV : IsOpen V) {H : Vec d → Mat d}
    {Dh : Fin d → Fin d → Vec d → Vec d}
    (hb : ∀ i j, MemLpOn V ⊤ (fun x => H x i j))
    (hw : ∀ i j, HasWeakGradientOn V (fun x => H x i j) (Dh i j))
    (hDh : ∀ i j, MemL2On V (fun x => Dh i j x i))
    (hs : ∀ x ∈ V, ∀ i j, H x i j = -H x j i)
    (φ : WeakTestFunction V) {u : Vec d → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u V)
    (hDu : MemVectorL2On V (classicalGradient u)) :
    (∫ x in V, ∑ j, ∑ i, H x i j * φ.partialDeriv i x * classicalGradient u x j) =
      -(∫ x in V, ∑ j, ∑ i, Dh i j x i * φ.toFun x * classicalGradient u x j) := by
  obtain ⟨ψ, hval, hgrad⟩ := partial_product hV φ hu
  have hφDh (i j : Fin d) : MemL2On V (fun x => Dh i j x i * φ.toFun x) :=
    (hDh i j).fun_mul (φ.memLp_toFun ⊤)
  have hw' (i j : Fin d) :
      (∫ x in V, H x i j * (ψ j).partialDeriv i x) =
        -(∫ x in V, Dh i j x i * φ.toFun x * classicalGradient u x j) := by
    have hh := hasWeakPartialDerivOn_iff_forall_testFunction.mp (hw i j i) (ψ j)
    simpa only [hval, ← mul_assoc] using hh
  have hleft (i j : Fin d) : IntegrableOn (fun x => H x i j * (ψ j).partialDeriv i x) V :=
    memLp_one_iff_integrable.mp ((hb i j).fun_mul ((ψ j).memLp_partialDeriv i 1))
  have hright (i j : Fin d) : IntegrableOn
      (fun x => Dh i j x i * φ.toFun x * classicalGradient u x j) V :=
    integrableOn_mul_of_memL2On (hφDh i j) (hDu j)
  calc
    _ = ∫ x in V, ∑ j, ∑ i, H x i j * (ψ j).partialDeriv i x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
      obtain ⟨Q, hsym, hq⟩ := hgrad x hx
      simp only [hq, mul_add, Finset.sum_add_distrib]
      have he (i j : Fin d) : H x i j * (φ.toFun x * Q i j) =
          φ.toFun x * (H x i j * Q i j) := by ring
      simp only [he, ← Finset.mul_sum, hessian_skew_sum (H x) Q (hs x hx) hsym,
        mul_zero, add_zero, mul_assoc]
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hleft i j)),
        integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hright i j))]
      simp_rw [integral_finsetSum _ (fun i _ => hleft i _),
        integral_finsetSum _ (fun i _ => hright i _), hw', Finset.sum_neg_distrib]

private theorem smooth_gradient_sequence (hV : IsOpen V) (u : H1Function V) :
    ∃ v : ℕ → H1Function V, (∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (v n).toFun V) ∧
      (∀ n, EqOn (v n).grad (classicalGradient (v n).toFun) V) ∧
      ∀ j, Tendsto (fun n => eLpNorm (fun x => (v n).grad x j - u.grad x j)
        2 (volumeOn V)) atTop (𝓝 0) := by
  have h (n : ℕ) := SobolevAdapt.exists_smooth_h1_approx hV u (ε := (2⁻¹ : ℝ≥0∞) ^ n)
    (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n)
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)))
  choose v hs hgrad _ hcoord using h
  have ht : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num))
  exact ⟨v, hs, hgrad, fun j =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
      (fun n => hcoord n j)⟩

/-- The skew part of the gauge identity against a smooth compact test. -/
theorem integral_skew_gradient_mul_test (hV : IsOpen V) {H : Vec d → Mat d}
    {Dh : Fin d → Fin d → Vec d → Vec d}
    (hb : ∀ i j, MemLpOn V ⊤ (fun x => H x i j))
    (hw : ∀ i j, HasWeakGradientOn V (fun x => H x i j) (Dh i j))
    (hDh : ∀ i j, MemL2On V (fun x => Dh i j x i))
    (hs : ∀ x ∈ V, ∀ i j, H x i j = -H x j i)
    (u : H1Function V) (φ : WeakTestFunction V) :
    (∫ x in V, ∑ j, ∑ i, H x i j * φ.partialDeriv i x * u.grad x j) =
      -(∫ x in V, ∑ j, ∑ i, Dh i j x i * φ.toFun x * u.grad x j) := by
  let F (x : Vec d) (j : Fin d) := ∑ i, H x i j * φ.partialDeriv i x
  let G (x : Vec d) (j : Fin d) := ∑ i, Dh i j x i * φ.toFun x
  have hF : MemVectorL2On V F := fun j =>
    memLp_finsetSum _ fun i _ => (hb i j).fun_mul (φ.memLp_partialDeriv i 2)
  have hG : MemVectorL2On V G := fun j =>
    memLp_finsetSum _ fun i _ => (hDh i j).fun_mul (φ.memLp_toFun ⊤)
  obtain ⟨v, hvs, hvg, ht⟩ := smooth_gradient_sequence hV u
  have hL := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm
    hF (fun n => (v n).gradMemL2) u.gradMemL2 ht
  have hR := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm
    hG (fun n => (v n).gradMemL2) u.gradMemL2 ht
  have hcl (n : ℕ) :
      (v n).grad =ᵐ[volumeOn V] classicalGradient (v n).toFun :=
    (ae_restrict_mem hV.measurableSet).mono fun x hx => hvg n hx
  have he (n : ℕ) : (∫ x in V, vecDot (F x) ((v n).grad x)) =
      -(∫ x in V, vecDot (G x) ((v n).grad x)) := by
    have hmem : MemVectorL2On V (classicalGradient (v n).toFun) := fun j =>
      (memLp_congr_ae ((hcl n).mono fun _ hx => congrFun hx j)).mp ((v n).gradMemL2 j)
    have h := integrate_skew_smooth hV hb hw hDh hs φ (hvs n) hmem
    have hf : (∫ x in V, vecDot (F x) ((v n).grad x)) =
        ∫ x in V, vecDot (F x) (classicalGradient (v n).toFun x) :=
      integral_congr_ae ((hcl n).mono fun x hx => congrArg (vecDot (F x)) hx)
    have hg : (∫ x in V, vecDot (G x) ((v n).grad x)) =
        ∫ x in V, vecDot (G x) (classicalGradient (v n).toFun x) :=
      integral_congr_ae ((hcl n).mono fun x hx => congrArg (vecDot (G x)) hx)
    rw [hf, hg]
    simpa only [vecDot, F, G, Finset.sum_mul] using h
  have hh := tendsto_nhds_unique hL (hR.neg.congr fun n => (he n).symm)
  simpa only [vecDot, F, G, Finset.sum_mul] using hh

end IsotropicDrift.Foundations
