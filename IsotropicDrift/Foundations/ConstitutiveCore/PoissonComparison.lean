/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Foundations.PoincareForms.Domains
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import PDEFoundation.Sobolev.H1.Pairing
public import IsotropicDrift.Foundations.Strips.PoissonCollar
import IsotropicDrift.Foundations.ConstitutiveCore.GridDual
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.InteriorGrid
import IsotropicDrift.Foundations.ConstitutiveCore.L2Sizes
import IsotropicDrift.Foundations.ConstitutiveCore.PoissonPairing
import IsotropicDrift.Foundations.NewtonForms.CubePoisson
import IsotropicDrift.Foundations.NewtonForms.CubePoissonForms
import IsotropicDrift.Foundations.Strips.PoissonStrip
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Interior Poisson duality

The signed grid means and the localized (L²) norm of the current
give the distance of the filled solution to its harmonic comparator
(Section 11). The Hessian and boundary slice estimates use
the same Dirichlet Poisson solution.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

/-- The estimate in Section 11 before inserting the signed means and the
bounds for the current and filled gradients. All norms are unnormalized. -/
theorem exists_constitutive_poisson_comparison_estimate (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (c : Vec d) {H' l σ : ℝ}, 0 < l → 40 * l ≤ H' →
      σ ∈ Icc (1 / 2 : ℝ) 2 →
      ∀ (y : Fin d → ℤ) (Z : Finset (Fin d → ℤ)),
      let U := cube c (2 * H')
      let Q := fun z => cube (latticePoint y + l • latticePoint z) l
      let R := ⋃ z ∈ Z, Q z
      let B := {x ∈ U | l ≤ Metric.infDist x (frontier U)}
      (∀ z ∈ Z, Q z ⊆ U ∧ ∀ x ∈ Q z, ∀ b ∈ frontier U, 2 * l ≤ dist x b) →
      (∀ᵐ x ∂volume.restrict (U \ R), x ∈ Strips.cubeBoundaryStrip c (2 * H') (3 * l)) →
      ∀ {q : Vec d → Vec d}, MemVectorL2On U q →
      (∀ ψ : H10Function U, ∫ x in U, vecDot (q x) (ψ.grad x) = 0) →
      ∀ W Vbar : H1Function U, SameTrace W Vbar →
      (∀ ψ : H10Function U, ∫ x in U, vecDot (Vbar.grad x) (ψ.grad x) = 0) →
      ∀ {m A : ℝ},
      Real.sqrt (∑ z ∈ Z, l ^ d * vecNormSq (⨍ x in Q z, q x - σ • W.grad x)) ≤ m →
      Real.sqrt (∫ x in B, vecNormSq (q x)) ≤ A →
      Real.sqrt (∫ x in U, vecNormSq (W.grad x)) ≤ A →
      Real.sqrt (∫ x in U, (W.toFun x - Vbar.toFun x) ^ 2) ≤
        C * (H' * m + Real.sqrt (l * H') * A) := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨C₀, hC₀, hslice⟩ := Strips.exists_cube_poisson_const_slice_bound d
  let K := (2 : ℝ) ^ d * Real.sqrt d
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let C := 2 + 6 * K + 5 * C₀
  refine ⟨C, by dsimp only [C]; linarith only [hK, hC₀], ?_⟩
  intro c H' l σ hl hH hσ y Z U Q R B hcube hcover q hq hq₀ W Vbar htr hbar m A hm hqA hWA
  have hH₀ : 0 < H' := (mul_pos (by norm_num) hl).trans_le hH
  have hσ₀ : 0 ≤ σ := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hσ.1
  have hA : 0 ≤ A := (Real.sqrt_nonneg _).trans hWA
  have hm₀ : 0 ≤ m := (Real.sqrt_nonneg _).trans hm
  let S := Strips.cubeBoundaryStrip c (2 * H') (3 * l)
  have hU := PoincareForms.isOpen_cube c (2 * H')
  have hUp := constitutive_cube_ne_univ hd c (2 * H')
  have hR : IsOpen R := isOpen_biUnion fun z _ => PoincareForms.isOpen_cube
    (latticePoint y + l • latticePoint z) l
  have hRU : R ⊆ U := iUnion₂_subset fun z hz => (hcube z hz).1
  have hS : MeasurableSet S := hU.measurableSet.inter
    (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hSU : S ⊆ U := fun _ hx => hx.1
  have hB : MeasurableSet B := hU.measurableSet.inter
    (isClosed_le continuous_const (Metric.continuous_infDist_pt _)).measurableSet
  have hBU : B ⊆ U := fun _ hx => hx.1
  have hDepth : ∀ x ∈ R, ∀ b ∈ frontier U, 2 * l ≤ dist x b := by
    intro x hx b hb
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
    exact (hcube z hz).2 x hxz b hb
  have hRB : R ⊆ B := by
    intro x hx
    obtain ⟨b, hb, _⟩ := exists_mem_frontier_infDist_compl_eq_dist (hRU hx) hUp
    have h := (Metric.le_infDist ⟨b, hb⟩).mpr (hDepth x hx)
    exact ⟨hRU hx, (show l ≤ 2 * l by linarith only [hl]).trans h⟩
  let g := fun x => q x - σ • W.grad x
  have hg : MemVectorL2On U g := fun i => (hq i).sub ((W.gradMemL2 i).const_mul σ)
  have rest {X F : Set (Vec d)} {f : Vec d → Vec d} (hf : MemVectorL2On F f)
      (hs : X ⊆ F) : MemVectorL2On X f :=
    fun i => (hf i).mono_measure (Measure.restrict_mono_set volume hs)
  have hgB : Real.sqrt (∫ x in B, vecNormSq (g x)) ≤ 3 * A := by
    refine (sqrt_setIntegral_vecNormSq_sub_smul_le (rest hq hBU)
      (rest W.gradMemL2 hBU) hσ₀).trans ?_
    have h := ((sqrt_setIntegral_vecNormSq_mono W.gradMemL2 hBU).trans hWA)
    have hσA := mul_le_mul hσ.2 h (Real.sqrt_nonneg _) (by norm_num)
    linarith only [hσA, hqA]
  let η := fun x => W.toFun x - Vbar.toFun x
  let J := Real.sqrt (∫ x in U, η x ^ 2)
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hη : MemLp η 2 (volume.restrict U) := W.memL2.sub Vbar.memL2
  obtain ⟨φ, hφ⟩ := NewtonForms.exists_cube_dirichlet_poisson c (by positivity : 0 < 2 * H')
    (lt_of_lt_of_le (by norm_num) hσ.1) hη
  obtain ⟨DH, hDHw, hDHm, hDH, hG⟩ :=
    NewtonForms.exists_cube_dirichlet_poisson_endgame_bounds c (by positivity : 0 < 2 * H') hσ.1 hη φ hφ
  change Real.sqrt (∑ i, ∑ j, ∫ x in U, DH x i j ^ 2) ≤ 2 * J at hDH
  change Real.sqrt (∫ x in U, vecNormSq (φ.grad x)) ≤ 2 * H' * J at hG
  have hDHU : Real.sqrt (∑ i, ∫ x in U, vecNormSq (DH x i)) ≤ 2 * J := by
    refine le_of_eq_of_le (congrArg Real.sqrt ?_) hDH
    apply Finset.sum_congr rfl
    intro i _
    simp only [vecNormSq_eq_sum_sq]
    exact integral_finsetSum _ (fun j _ => (hDHm i j).integrable_sq)
  obtain ⟨φ₁, φ₂, hφsum, hφR, hφB, hφS, hb⟩ :=
    exists_constitutive_poisson_cutoff_tests c hl hUp hR hRU hDepth φ
  have hb' : ∀ᵐ x ∂volume.restrict S,
      vecEuclideanNorm (φ₁.grad x) ≤ vecEuclideanNorm (φ.grad x) + l⁻¹ * |φ.toFun x| ∧
      vecEuclideanNorm (φ₂.grad x) ≤ vecEuclideanNorm (φ.grad x) + l⁻¹ * |φ.toFun x| :=
    ae_mono (Measure.restrict_mono_set volume hSU) hb
  have hSl := hslice c hl hH hσ hη φ hφ
  have hSc (v : H10Function U)
      (hv : ∀ᵐ x ∂volume.restrict S,
        vecEuclideanNorm (v.grad x) ≤ vecEuclideanNorm (φ.grad x) + l⁻¹ * |φ.toFun x|) :
      Real.sqrt (∫ x in S, vecNormSq (v.grad x)) ≤ C₀ * Real.sqrt (l * H') * J :=
    (sqrt_setIntegral_vecNormSq_le_grad_add_value (inv_nonneg.mpr hl.le)
      (rest v.gradMemL2 hSU) (rest φ.gradMemL2 hSU)
      (φ.memL2.mono_measure (Measure.restrict_mono_set volume hSU)) hv).trans hSl
  have hSl₁ := hSc φ₁ (hb'.mono fun _ h => h.1)
  have hSl₂ := hSc φ₂ (hb'.mono fun _ h => h.2)
  have hcell := abs_setIntegral_vecDot_le_grid_mean_oscillation y hl Z
    (g := g) (Y := φ.grad) (DY := DH)
    (fun z hz => rest hg (hcube z hz).1) (fun z hz => rest φ.gradMemL2 (hcube z hz).1)
    (fun z hz i => rest (hDHm i) (hcube z hz).1)
    (fun z hz i j => (hDHw i j).restrict (PoincareForms.isOpen_cube _ _) (hcube z hz).1)
  have hgradR := (sqrt_setIntegral_vecNormSq_mono φ.gradMemL2 hRU).trans hG
  have hhessR : Real.sqrt (∑ i, ∫ x in R, vecNormSq (DH x i)) ≤ 2 * J := by
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)).trans hDHU
    exact setIntegral_mono_set (integrableOn_vecNormSq_of_memVectorL2On (hDHm i))
      (Eventually.of_forall fun _ => vecNormSq_nonneg _) (Eventually.of_forall hRU)
  have hGrid : |∫ x in R, vecDot (g x) (φ.grad x)| ≤ 2 * H' * m * J + 6 * K * l * A * J := by
    have hmean := mul_le_mul hm hgradR (Real.sqrt_nonneg _) hm₀
    have hosc := mul_le_mul ((sqrt_setIntegral_vecNormSq_mono (rest hg hBU) hRB).trans hgB)
      (mul_le_mul_of_nonneg_left hhessR (mul_nonneg hK hl.le))
      (mul_nonneg (mul_nonneg hK hl.le) (Real.sqrt_nonneg _)) (by positivity)
    exact hcell.trans ((add_le_add hmean hosc).trans_eq (by ring))
  let T := (U \ R) ∩ B ∩ S
  have hTB : T ⊆ B := inter_subset_left.trans inter_subset_right
  have hTS : T ⊆ S := inter_subset_right
  have hStrip₁ : |∫ x in T, vecDot (g x) (φ₁.grad x)| ≤
      3 * A * (C₀ * Real.sqrt (l * H') * J) := by
    refine (abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul
      (rest hg (hTB.trans hBU)) (rest φ₁.gradMemL2 (hTS.trans hSU))).trans ?_
    exact mul_le_mul ((sqrt_setIntegral_vecNormSq_mono (rest hg hBU) hTB).trans hgB)
      ((sqrt_setIntegral_vecNormSq_mono (rest φ₁.gradMemL2 hSU) hTS).trans hSl₁)
      (Real.sqrt_nonneg _) (by positivity)
  have hStrip₂ : |σ * ∫ x in S, vecDot (W.grad x) (φ₂.grad x)| ≤
      2 * A * (C₀ * Real.sqrt (l * H') * J) := by
    rw [abs_mul, abs_of_nonneg hσ₀]
    have h := (abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul
      (rest W.gradMemL2 hSU) (rest φ₂.gradMemL2 hSU)).trans
      (mul_le_mul ((sqrt_setIntegral_vecNormSq_mono W.gradMemL2 hSU).trans hWA) hSl₂
        (Real.sqrt_nonneg _) hA)
    exact (mul_le_mul hσ.2 h (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hid := constitutive_poisson_pairing_identity hU.measurableSet hR.measurableSet hRU hS hSU
    hB hcover hq hq₀ W Vbar htr hbar φ φ₁ φ₂ hφ hφsum hφR hφB hφS
  have hlroot : l ≤ Real.sqrt (l * H') := (Real.le_sqrt hl.le (by positivity)).mpr
    (by have hh : l ≤ H' := by linarith only [hl, hH]
        rw [sq]; exact mul_le_mul_of_nonneg_left hh hl.le)
  have hrL := mul_le_mul_of_nonneg_right hlroot (show 0 ≤ 6 * K * A * J by positivity)
  have htot : (∫ x in U, η x ^ 2) ≤ C * (H' * m + Real.sqrt (l * H') * A) * J := by
    rw [show (fun x => η x ^ 2) = (fun x => (W.toFun x - Vbar.toFun x) * η x) by
      funext x; exact pow_two _]
    rw [hid]
    have hsum : - (∫ x in R, vecDot (g x) (φ.grad x)) -
        (∫ x in T, vecDot (g x) (φ₁.grad x)) + σ * ∫ x in S, vecDot (W.grad x) (φ₂.grad x) ≤
        (2 * H' * m * J + 6 * K * l * A * J) +
          (3 * A * (C₀ * Real.sqrt (l * H') * J)) + (2 * A * (C₀ * Real.sqrt (l * H') * J)) := by
      have ha := (neg_le_abs (∫ x in R, vecDot (g x) (φ.grad x))).trans hGrid
      have hb := (neg_le_abs (∫ x in T, vecDot (g x) (φ₁.grad x))).trans hStrip₁
      have hc := (le_abs_self (σ * ∫ x in S, vecDot (W.grad x) (φ₂.grad x))).trans hStrip₂
      exact add_le_add (add_le_add ha hb) hc
    refine hsum.trans ?_
    have ha := mul_nonneg (show 0 ≤ 6 * K + 5 * C₀ by positivity) (show 0 ≤ H' * m * J by positivity)
    have hb := mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (show 0 ≤ Real.sqrt (l * H') * A * J by positivity)
    dsimp only [C]
    nlinarith only [hrL, ha, hb]
  change J ≤ _
  rcases hJ.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (by dsimp only [C]; positivity) (by positivity)
  · apply le_of_mul_le_mul_right _ hpos
    rw [← pow_two, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact htot

end IsotropicDrift.Foundations.ConstitutiveCore
