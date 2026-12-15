/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PoincareForms.Domains
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.ConstitutiveCore.FluxPairing
import IsotropicDrift.Foundations.ConstitutiveCore.GridDual
import IsotropicDrift.Foundations.ConstitutiveCore.L2Sizes
import IsotropicDrift.Foundations.ConstitutiveCore.AffineReflection
import IsotropicDrift.Foundations.PoincareForms.ZeroPoincareCube
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# The flux on the inner cube

Extend the vector test by zero onto the retained grid, use its Poincaré
bound, and integrate the affine error term by parts (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

private theorem setIntegral_eq_of_eq_indicator {S R : Set (Vec d)}
    (hS : MeasurableSet S) (hSR : ∀ᵐ x ∂volume.restrict S, x ∈ R) {f g : Vec d → ℝ}
    (h : f = S.indicator g) : (∫ x in R, f x) = ∫ x in S, g x := by
  rw [h, setIntegral_indicator hS]
  apply setIntegral_congr_set
  have he := (ae_restrict_iff' hS).mp hSR
  filter_upwards [he] with x hx
  exact propext ⟨And.right, fun hs => ⟨hx hs, hs⟩⟩

private theorem exists_vector_poincare_cube (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) {L : ℝ}, 0 < L →
      let S := cube c L
      ∀ t : Fin d → H10Function S,
      Real.sqrt (∫ x in S, vecNormSq (fun i => (t i).toFun x)) ≤
        C * L * Real.sqrt (∑ i, ∫ x in S, vecNormSq ((t i).grad x)) := by
  obtain ⟨P, hP, hp⟩ := PoincareForms.exists_poincare_h10 d hd
  refine ⟨P * Real.sqrt d, mul_pos hP (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))), ?_⟩
  intro c L hL S t
  let A := P * Real.sqrt d * L
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hp' (i : Fin d) : (∫ x in S, (t i).toFun x ^ 2) ≤ A ^ 2 *
      ∫ x in S, vecNormSq ((t i).grad x) := by
    have h := hp S (PoincareForms.isOpen_cube c L) (Real.sqrt d * L)
      (PoincareForms.hasEuclideanDiameterLE_cube c hL) (t i)
    have hMem : MemVectorL2On S (t i).grad := (t i).gradMemL2
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hMem.memLp_vecEuclideanNorm.eLpNorm_ne_top) h
    change (eLpNorm (t i).toFun 2 (volume.restrict S)).toReal ≤
      (ENNReal.ofReal (P * (Real.sqrt d * L)) *
        eLpNorm (fun x => vecEuclideanNorm ((t i).grad x)) 2 (volume.restrict S)).toReal at h'
    rw [← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
      toReal_eLpNorm_two_eq_sqrt_sq (t i).memL2, toReal_eLpNorm_two_eq_sqrt_sq hMem.memLp_vecEuclideanNorm] at h'
    simp only [vecEuclideanNorm_sq] at h'
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), mul_pow,
      Real.sq_sqrt (integral_nonneg fun _ => vecNormSq_nonneg _)] at hsq
  calc
    _ = Real.sqrt (∑ i, ∫ x in S, (t i).toFun x ^ 2) := by
      simp only [vecNormSq_eq_sum_sq]
      rw [integral_finsetSum _ (fun i _ => (t i).memL2.integrable_sq)]
    _ ≤ Real.sqrt (∑ i, A ^ 2 * ∫ x in S, vecNormSq ((t i).grad x)) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hp' i)
    _ = _ := by rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]

/-- The unnormalized flux bound of Section 11, before substituting the
bounds for the signed means and for the affine error. -/
theorem exists_constitutive_inner_flux_estimate (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (c : Vec d) {H' l σ : ℝ}, 0 < H' → 0 < l → σ ∈ Icc (1 / 2 : ℝ) 2 →
      ∀ (y : Fin d → ℤ) (Z : Finset (Fin d → ℤ)),
      let U := cube c (2 * H')
      let S := cube c (7 / 4 * H')
      let Q := fun z => cube (latticePoint y + l • latticePoint z) l
      let R := ⋃ z ∈ Z, Q z
      (∀ z ∈ Z, Q z ⊆ U) → (∀ᵐ x ∂volume.restrict S, x ∈ R) →
      ∀ {q : Vec d → Vec d}, MemVectorL2On U q → ∀ (W : H1Function U) (pp : Vec d),
      let g := fun x => q x - σ • W.grad x
      ∀ {m A : ℝ},
      Real.sqrt (∑ z ∈ Z, l ^ d * vecNormSq (⨍ x in Q z, g x)) ≤ m →
      Real.sqrt (∫ x in R, vecNormSq (g x)) ≤ A →
      ∀ t : Fin d → H10Function S,
      |∫ x in S, vecDot (q x - σ • pp) (fun i => (t i).toFun x)| ≤
        C * (H' * m + l * A + Real.sqrt (∫ x in U, (W.toFun x - vecDot pp x) ^ 2)) *
          Real.sqrt (∑ i, ∫ x in S, vecNormSq ((t i).grad x)) := by
  obtain ⟨P, hP, hp⟩ := exists_vector_poincare_cube hd
  let K := (2 : ℝ) ^ d * Real.sqrt d
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let C := 1 + P * (7 / 4) + K + 2 * Real.sqrt d
  refine ⟨C, by
    dsimp only [C]
    have := Real.sqrt_nonneg (d : ℝ)
    have : 0 ≤ P * (7 / 4) := by positivity
    linarith only [hK, this, ‹0 ≤ Real.sqrt d›], ?_⟩
  intro c H' l σ hH' hl hσ y Z U S Q R hQU hSR q hq W pp g m A hm hA t
  have hU : IsOpen U := PoincareForms.isOpen_cube c _
  have hS : IsOpen S := PoincareForms.isOpen_cube c _
  have hRU : R ⊆ U := iUnion₂_subset hQU
  have hSU : S ⊆ U := fun _ hx => mem_univ_pi.mpr fun i => by
    obtain ⟨ha, hb⟩ := mem_univ_pi.mp hx i
    exact ⟨by linarith only [ha, hH'], by linarith only [hb, hH']⟩
  let tU (i : Fin d) := (t i).zeroExtend hU hS hSU
  let Y (x : Vec d) (i : Fin d) := (tU i).toFun x
  let DY (x : Vec d) (i : Fin d) := (tU i).grad x
  let J := Real.sqrt (∑ i, ∫ x in S, vecNormSq ((t i).grad x))
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hg : MemVectorL2On U g := fun i => (hq i).sub ((W.gradMemL2 i).const_mul σ)
  have rest {f : Vec d → Vec d} (hf : MemVectorL2On U f) {T : Set (Vec d)} (hTU : T ⊆ U) :
      MemVectorL2On T f := fun i => (hf i).mono_measure (Measure.restrict_mono_set volume hTU)
  have hc := abs_setIntegral_vecDot_le_grid_mean_oscillation y hl Z
    (g := g) (Y := Y) (DY := DY)
    (fun z hz => rest hg (hQU z hz)) (fun z hz => rest (fun i => (tU i).memL2) (hQU z hz))
    (fun z hz i => rest (tU i).gradMemL2 (hQU z hz))
    (fun z hz i j => ((tU i).toH1Function.hasWeakPartialDerivOn j).restrict
      (PoincareForms.isOpen_cube _ _) (hQU z hz))
  have hval (x : Vec d) (hx : x ∈ S) (i : Fin d) : Y x i = (t i).toFun x := by
    dsimp only [Y, tU]
    rw [H10Function.zeroExtend_toFun, indicator_of_mem hx]
  have hval₀ (x : Vec d) (hx : x ∉ S) : Y x = 0 := by
    funext i
    dsimp only [Y, tU]
    rw [H10Function.zeroExtend_toFun, indicator_of_notMem hx, Pi.zero_apply]
  have hYn : (∫ x in R, vecNormSq (Y x)) = ∫ x in S, vecNormSq (fun i => (t i).toFun x) := by
    apply setIntegral_eq_of_eq_indicator hS.measurableSet hSR
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, funext (hval x hx)]
    · rw [indicator_of_notMem hx, hval₀ x hx]
      simp only [vecNormSq_eq_sum_sq, Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero]
  have hDY (i : Fin d) : (∫ x in R, vecNormSq (DY x i)) = ∫ x in S, vecNormSq ((t i).grad x) := by
    apply setIntegral_eq_of_eq_indicator hS.measurableSet hSR
    funext x
    dsimp only [DY, tU]
    rw [H10Function.zeroExtend_grad]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp only [vecNormSq_eq_sum_sq, Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero]
  have he : (∫ x in R, vecDot (g x) (Y x)) = ∫ x in S, vecDot (g x) (fun i => (t i).toFun x) := by
    apply setIntegral_eq_of_eq_indicator hS.measurableSet hSR
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, funext (hval x hx)]
    · rw [indicator_of_notMem hx, hval₀ x hx]
      exact dotProduct_zero _
  let meanSize := Real.sqrt (∑ z ∈ Z, l ^ d * vecNormSq (⨍ x in Q z, g x))
  have hm₀ : 0 ≤ m := (Real.sqrt_nonneg _).trans hm
  have hA₀ : 0 ≤ A := (Real.sqrt_nonneg _).trans hA
  have hgrid : |∫ x in S, vecDot (g x) (fun i => (t i).toFun x)| ≤
      (P * (7 / 4) * H' * m + K * l * A) * J := by
    change |∫ x in R, vecDot (g x) (Y x)| ≤ meanSize * Real.sqrt (∫ x in R, vecNormSq (Y x)) +
      Real.sqrt (∫ x in R, vecNormSq (g x)) * (K * l * Real.sqrt (∑ i, ∫ x in R, vecNormSq (DY x i))) at hc
    simp only [he, hYn, hDY] at hc
    refine hc.trans ((add_le_add (mul_le_mul hm (hp c (by positivity) t) (Real.sqrt_nonneg _) hm₀)
      (mul_le_mul_of_nonneg_right hA (by positivity))).trans_eq ?_)
    dsimp only [J]
    ring
  obtain ⟨a, ha, hag⟩ := exists_h1_linear_datum hS
    (PoincareForms.isOpenBoundedConvexDomain_cube c (7 / 4 * H')).isBoundedDomain.isBounded pp
  let v : H1Function S := W.restrict hS hSU - a
  let u := fun x => W.toFun x - vecDot pp x
  have hv : v.toFun = u := by simp only [v, u, H1Function.sub_toFun, H1Function.restrict_toFun, ha]
  have hvg : v.grad = fun x => W.grad x - pp := by
    simp only [v, H1Function.sub_grad, H1Function.restrict_grad, hag]
  have hσ₀ : 0 ≤ σ := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hσ.1
  have hder := abs_setIntegral_gradient_zeroTrace_test_le v t
  have hder' : |σ * ∫ x in S, vecDot (v.grad x) (fun i => (t i).toFun x)| ≤
      (2 * Real.sqrt d * Real.sqrt (∫ x in U, u x ^ 2)) * J := by
    rw [abs_mul, abs_of_nonneg hσ₀]
    have hu : MemLp u 2 (volume.restrict U) := by
      obtain ⟨b, hb, _⟩ := exists_h1_linear_datum hU
        (PoincareForms.isOpenBoundedConvexDomain_cube c (2 * H')).isBoundedDomain.isBounded pp
      change MemLp (fun x => W.toFun x - vecDot pp x) 2 (volume.restrict U)
      rw [← hb]
      exact W.memL2.sub b.memL2
    have hu' := Real.sqrt_le_sqrt (setIntegral_mono_set hu.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hSU))
    rw [hv] at hder
    have h := hder.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu' (Real.sqrt_nonneg _)) hJ)
    exact (mul_le_mul hσ.2 h (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  let T (x : Vec d) (i : Fin d) := (t i).toFun x
  have hT : MemVectorL2On S T := fun i => (t i).memL2
  have he' : (∫ x in S, vecDot (q x - σ • pp) (T x)) =
      (∫ x in S, vecDot (g x) (T x)) + σ * ∫ x in S, vecDot (v.grad x) (T x) := by
    rw [← integral_const_mul, ← integral_add (integrableOn_vecDot_of_memVectorL2On (rest hg hSU) hT)
      ((integrableOn_vecDot_of_memVectorL2On v.gradMemL2 hT).const_mul σ)]
    congr 1
    funext x
    rw [hvg]
    change (q x - σ • pp) ⬝ᵥ T x = (q x - σ • W.grad x) ⬝ᵥ T x + σ * ((W.grad x - pp) ⬝ᵥ T x)
    rw [sub_dotProduct, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  change |∫ x in S, vecDot (q x - σ • pp) (T x)| ≤ _
  rw [he']
  refine (abs_add_le _ _).trans ((add_le_add hgrid hder').trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hJ
  have hsd : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hPC : 0 ≤ P * (7 / 4) := by positivity
  have ha := mul_le_mul_of_nonneg_right (show P * (7 / 4) ≤ C by dsimp only [C]; linarith only [hK, Real.sqrt_nonneg (d : ℝ)])
    (mul_nonneg hH'.le hm₀)
  have hb := mul_le_mul_of_nonneg_right (show K ≤ C by dsimp only [C]; linarith only [hPC, hsd]) (mul_nonneg hl.le hA₀)
  have hc' := mul_le_mul_of_nonneg_right (show 2 * Real.sqrt d ≤ C by dsimp only [C]; linarith only [hPC, hK])
    (Real.sqrt_nonneg (∫ x in U, u x ^ 2))
  dsimp only [u] at *
  have hexp : C * (H' * m + l * A + Real.sqrt (∫ x in U, (W.toFun x - vecDot pp x) ^ 2)) =
      C * (H' * m) + C * (l * A) + C * Real.sqrt (∫ x in U, (W.toFun x - vecDot pp x) ^ 2) := by ring
  rw [hexp]
  linarith only [ha, hb, hc']

end IsotropicDrift.Foundations.ConstitutiveCore
