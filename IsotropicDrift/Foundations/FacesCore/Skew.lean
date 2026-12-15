/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import IsotropicDrift.Foundations.SobolevAdapt.ColumnDivergence
import IsotropicDrift.Foundations.Gauge.Skew
import IsotropicDrift.Foundations.SobolevAdapt.Truncation
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Sobolev.Trace.Density.Glue

/-!
# Column divergence for the cube trial

The skew linear map in Section 8 and its affine
normalization in the paper.
-/

public section

open Filter MeasureTheory Set PDE PDE.Ch4Infra
open scoped BigOperators Topology

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

/-- The face potential is skew in its two matrix indices. -/
theorem faceSkew_apply_eq_neg (q t : Vec d) (i j : Fin d) :
    faceSkew q t i j = -faceSkew q t j i := by
  unfold faceSkew
  ring

/-- Column divergence of `L_q(Ψ)` expressed through the gradients of its coordinates. -/
@[expose] noncomputable def faceCurrent (q : Vec d) (D : Fin d → Vec d) : Vec d :=
  fun j => ∑ i, (D i i * q j - q i * D j i) / ((d : ℝ) - 1)

/-- The column convention gives `div L_q(x) = q`. -/
theorem faceCurrent_basis (hd : 2 ≤ d) (q : Vec d) :
    faceCurrent q basisVec = q := by
  classical
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  ext j
  unfold faceCurrent
  rw [← Finset.sum_div]
  simp only [Finset.sum_sub_distrib, basisVec, Pi.single_apply, ite_eq_left, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he (i : Fin d) : q i * (if i = j then 1 else 0) = if i = j then q j else 0 := by
    split_ifs with h
    · subst i; rw [mul_one]
    · rw [mul_zero]
  simp_rw [he]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), div_eq_iff (sub_ne_zero.mpr hd'.ne')]
  ring

/-- Subtracting the affine current subtracts the gradients of the coordinate functions. -/
theorem faceCurrent_sub (q : Vec d) (D E : Fin d → Vec d) :
    faceCurrent q (D - E) = faceCurrent q D - faceCurrent q E := by
  ext j
  simp only [faceCurrent, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private noncomputable def skewEntry {U : Set (Vec d)} (q : Vec d)
    (w : Fin d → H1Function U) (i j : Fin d) : H1Function U :=
  ((d : ℝ) - 1)⁻¹ • (q j • w i - q i • w j)

private theorem skewEntry_value {U : Set (Vec d)} (q : Vec d)
    (w : Fin d → H1Function U) (i j : Fin d) (x : Vec d) :
    skewEntry q w i j x = faceSkew q (fun k => w k x) i j := by
  simp only [skewEntry, H1Function.smul_toFun, H1Function.sub_toFun, faceSkew, div_eq_mul_inv]
  ring

private theorem skewEntry_current {U : Set (Vec d)} (q : Vec d)
    (w : Fin d → H1Function U) (j : Fin d) (x : Vec d) :
    (∑ i, (skewEntry q w i j).grad x i) = faceCurrent q (fun k => (w k).grad x) j := by
  simp only [faceCurrent, skewEntry, H1Function.smul_grad, H1Function.sub_grad,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The coordinate formula represents the distributional column divergence of `L_q(Ψ)`. -/
theorem hasColumnDivergenceOn_faceCurrent {U : Set (Vec d)} (q : Vec d)
    (w : Fin d → H1Function U) :
    SobolevAdapt.HasColumnDivergenceOn U (fun x => faceSkew q fun i => w i x)
      (fun x => faceCurrent q fun i => (w i).grad x) := by
  intro j φ
  let H := skewEntry q w
  have h (i : Fin d) : (∫ x in U, H i j x * φ.partialDeriv i x) =
      -(∫ x in U, (H i j).grad x i * φ x) :=
    hasWeakPartialDerivOn_iff_forall_testFunction.mp ((H i j).hasWeakGradient i) φ
  have hL (i : Fin d) : IntegrableOn (fun x => H i j x * φ.partialDeriv i x) U := by
    exact integrableOn_mul_of_memL2On (H i j).memL2 (φ.grad_memVectorL2On i)
  have hR (i : Fin d) : IntegrableOn (fun x => (H i j).grad x i * φ x) U :=
    integrableOn_mul_of_memL2On ((H i j).gradMemL2 i) φ.memL2On
  change (∫ x in U, ∑ i, faceSkew q (fun k => w k x) i j * φ.grad x i) = _
  simp_rw [← skewEntry_value, WeakTestFunction.grad_apply, ← skewEntry_current, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i)]
  simp_rw [h, Finset.sum_neg_distrib]

/-- A uniform bound for each coordinate of the gradient of the flattening
bounds the Euclidean norm of its trial current. -/
theorem vecEuclideanNorm_faceCurrent_le (hd : 2 ≤ d) (q : Vec d)
    (D : Fin d → Vec d) {M : ℝ} (hM : 0 ≤ M) (hD : ∀ i, vecEuclideanNorm (D i) ≤ M) :
    vecEuclideanNorm (faceCurrent q D) ≤ 2 * (d : ℝ) ^ 2 * M * vecEuclideanNorm q := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 1 ≤ (d : ℝ) - 1 := by linarith only [hd']
  have hentry (i j : Fin d) : |D i j| ≤ M :=
    (abs_apply_le_vecEuclideanNorm _ _).trans (hD i)
  have hsummand (i j : Fin d) :
      |(D i i * q j - q i * D j i) / ((d : ℝ) - 1)| ≤ 2 * (M * vecEuclideanNorm q) := by
    rw [abs_div, abs_of_nonneg (zero_le_one.trans hden)]
    refine (div_le_self (abs_nonneg _) hden).trans ?_
    calc
      _ ≤ |D i i * q j| + |q i * D j i| := abs_sub _ _
      _ = |D i i| * |q j| + |D j i| * |q i| := by rw [abs_mul, abs_mul, mul_comm |q i|]
      _ ≤ M * vecEuclideanNorm q + M * vecEuclideanNorm q := add_le_add
        (mul_le_mul (hentry i i) (abs_apply_le_vecEuclideanNorm _ _) (abs_nonneg _) hM)
        (mul_le_mul (hentry j i) (abs_apply_le_vecEuclideanNorm _ _) (abs_nonneg _) hM)
      _ = _ := by ring
  have hcoord (j : Fin d) : |faceCurrent q D j| ≤ (d : ℝ) * (2 * (M * vecEuclideanNorm q)) := by
    change |∑ i, (D i i * q j - q i * D j i) / ((d : ℝ) - 1)| ≤ _
    calc
      _ ≤ ∑ i : Fin d, |(D i i * q j - q i * D j i) / ((d : ℝ) - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, 2 * (M * vecEuclideanNorm q) := Finset.sum_le_sum fun i _ => hsummand i j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ ∑ j, |faceCurrent q D j| := vecEuclideanNorm_le_sum_abs _
    _ ≤ ∑ _j : Fin d, (d : ℝ) * (2 * (M * vecEuclideanNorm q)) := Finset.sum_le_sum fun j _ => hcoord j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- The skew current of a compact Sobolev correction is in `L²_sol,0`.
This gives the annihilation of all `H¹(Q)` gradients in Section 8. -/
theorem isSolenoidalZero_faceCurrent {U S : Set (Vec d)} (hU : IsOpen U)
    (hS : IsCompact S) (hSU : S ⊆ U) (q : Vec d) (w : Fin d → H1Function U)
    (hw : ∀ i x, x ∈ U → x ∉ S → w i x = 0) :
    IsSolenoidalZero U (fun x => faceCurrent q (fun i => (w i).grad x)) := by
  let H := skewEntry q w
  let J (x : Vec d) := faceCurrent q (fun i => (w i).grad x)
  have hm : MemVectorL2On U J := by
    intro j
    change MemLp (fun x => faceCurrent q (fun k => (w k).grad x) j) 2 (volumeOn U)
    simp_rw [← skewEntry_current]
    exact memLp_finsetSum _ fun i _ => (H i j).gradMemL2 i
  refine ⟨hm, ?_⟩
  intro ψ
  obtain ⟨χ, hχ, hχc, hχU, hχnear⟩ := TraceLane.exists_cutoff_near_compact hS hU hSU
  obtain ⟨L, hL, hLip⟩ := EucLip.of_contDiff_hasCompactSupport (hχ.of_le (by simp)) hχc
  obtain ⟨M, hM⟩ := hχc.exists_bound_iteratedFDeriv hχ 0
  have hb (x : Vec d) : |χ x| ≤ M := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM.2 0 le_rfl x
  let φ := mulLipH10 hU ψ hLip hL hb hχc hχU
  let φn (n : ℕ) : WeakTestFunction U :=
    ⟨φ.approx n, φ.approx_smooth n, φ.approx_hasCompactSupport n, φ.approx_support_subset n⟩
  have hloc (i j : Fin d) : LocallyIntegrableOn (fun x => (H i j).grad x i) U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (((H i j).gradMemL2 i).locallyIntegrable one_le_two)
  have hzero (n : ℕ) : (∫ x in U, vecDot (J x) ((φn n).grad x)) = 0 := by
    change (∫ x in U, ∑ j, faceCurrent q (fun k => (w k).grad x) j * ((φn n).grad x j)) = 0
    simp_rw [← skewEntry_current, WeakTestFunction.grad_apply]
    exact integral_columnDivergence_dot_grad_eq_zero hU
      (fun i j => (H i j).hasWeakGradient)
      (Eventually.of_forall fun x i j => by
        change skewEntry q w i j x = -skewEntry q w j i x
        rw [skewEntry_value, skewEntry_value, faceSkew_apply_eq_neg q _ i j])
      hloc (φn n)
  have hlim := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm
    hm (fun n => (φn n).grad_memVectorL2On) φ.toH1Function.gradMemL2 φ.tendsto_approx_grad
  have hφ : (∫ x in U, vecDot (J x) (φ.toH1Function.grad x)) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hzero n).symm)
  rw [← hφ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hU.measurableSet,
    ae_all_iff.mpr (fun i => SobolevAdapt.grad_ae_zero_on_level_set hU (w i) 0)] with x hx hgrad
  change vecDot (J x) (ψ.grad x) = vecDot (J x) (φ.toH1Function.grad x)
  by_cases hxS : x ∈ S
  · have hχx := (hχnear x hxS).self_of_nhds
    have hdχ : classicalGradient χ x = 0 := by
      ext i
      have he : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hχnear x hxS
      rw [classicalGradient_apply, he.fderiv_eq, fderiv_fun_const]
      rfl
    rw [mulLipH10_toH1Function, mulLip_grad]
    dsimp only
    rw [hχx, hdχ, smul_zero, add_zero, one_smul]
  · have hz : J x = 0 := by
      ext j
      change (∑ i, ((w i).grad x i * q j - q i * (w j).grad x i) / ((d : ℝ) - 1)) = 0
      simp only [fun i => hgrad i (hw i x hx hxS), Pi.zero_apply, zero_mul, mul_zero,
        sub_zero, zero_div, Finset.sum_const_zero]
    rw [hz]
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

end IsotropicDrift.Foundations.FacesCore
