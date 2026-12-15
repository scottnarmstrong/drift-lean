/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.ReflectionData
public import IsotropicDrift.Foundations.FacesCore.ReflectedSobolev
public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.FacesCore.ReflectionTest
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The reflected weak equation

The boundary normalization and cancellation in Section 8.
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped BigOperators ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

/-- The representative of `v` with `u + v − wᵃ = η ∈ H¹₀(Q)` has the
same weak gradient. This implements the normalization in the paper. -/
theorem exists_normalized_faces_potential {Q : Set (Vec d)} (u v w : H1Function Q)
    (η : H10Function Q) (h : ∀ᵐ x ∂volumeOn Q, u.grad x + v.grad x = w.grad x + η.grad x) :
    ∃ v' : H1Function Q, v'.grad =ᵐ[volumeOn Q] v.grad ∧
      (∀ x, u x + v' x - w x = η x) ∧
      ∀ x, u.grad x + v'.grad x - w.grad x = η.grad x := by
  let v' := w + η.toH1Function - u
  have hval (x : Vec d) : v' x = w x + η x - u x := rfl
  have hgrad (x : Vec d) : v'.grad x = w.grad x + η.grad x - u.grad x := rfl
  refine ⟨v', ?_, ?_, ?_⟩
  · filter_upwards [h] with x hx
    rw [hgrad, ← hx]
    abel
  · intro x
    rw [hval]
    ring
  · intro x
    rw [hgrad]
    abel

private theorem faceFlux_identity (ε : Fin d → SignType) (a : Mat d) (U V W Y : Vec d) :
    let D := faceTileMatrix ε
    let π := faceTileParity ε
    let A := faceOrientedCoeff ε a
    let G := if π = 1 then U - (1 / 2 : ℝ) • W else -V + (1 / 2 : ℝ) • W
    (2 : ℝ) • ((D * A * D) *ᵥ (D *ᵥ G) +
      (1 / 2 : ℝ) • (D *ᵥ (π • (A *ᵥ W) - Y))) =
        D *ᵥ (π • (a *ᵥ U + aᵀ *ᵥ V) + (a *ᵥ U - aᵀ *ᵥ V - Y)) := by
  dsimp only
  rcases faceTileParity_eq_one_or_neg_one ε with he | ho
  · simp only [faceOrientedCoeff, he, ite_true, one_smul, mulVec_mulVec, Matrix.mul_assoc,
      faceTileMatrix_mul_self, mul_one, mulVec_add, mulVec_sub, Matrix.mulVec_smul]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
    ring
  · simp only [faceOrientedCoeff, ho, (by norm_num : ¬ (-1 : ℝ) = 1), ite_false, neg_one_smul,
      mulVec_mulVec, Matrix.mul_assoc, faceTileMatrix_mul_self, mul_one, mulVec_add, mulVec_sub,
      mulVec_neg, Matrix.mulVec_smul]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring

private theorem split_vecDot_sign (π : ℝ) (R J G : Vec d) :
    vecDot (π • R + J) G = vecDot R (π • G) + vecDot J G := by
  change (π • R + J) ⬝ᵥ G = R ⬝ᵥ (π • G) + J ⬝ᵥ G
  rw [add_dotProduct, smul_dotProduct, dotProduct_smul]

private theorem vecDot_pair_sum {ι : Type*} [Fintype ι] (R J : Vec d)
    (b : ι → ℝ) (S : ι → Vec d) :
    (∑ i, vecDot (b i • R + J) (S i)) =
      vecDot R (∑ i, b i • S i) + vecDot J (∑ i, S i) := by
  simp_rw [split_vecDot_sign, Finset.sum_add_distrib]
  change (∑ i, R ⬝ᵥ (b i • S i)) + (∑ i, J ⬝ᵥ S i) = _
  rw [← dotProduct_sum, ← dotProduct_sum]
  rfl

/-- Equations for `u` and `v` and the solenoidal trace of `X₂ − Yᵃ`
give the weak equation across all reflected tiles, as in the paper. -/
theorem faceReflected_weakEquation {y : Vec d} {h : ℝ} (hh : 0 < h)
    {a : Vec d → Mat d} (u v w : H1Function (cube y h))
    (U : H1Function (cube y (3 * h))) (Y : Vec d → Vec d)
    (hU : ∀ ε, ∀ x ∈ faceTile y h ε, let z := reflectPoint y h ε x
      U.grad x = faceTileMatrix ε *ᵥ (if faceTileParity ε = 1 then
        u.grad z - (1 / 2 : ℝ) • w.grad z else -v.grad z + (1 / 2 : ℝ) • w.grad z))
    (hu : ∀ ψ : H10Function (cube y h), ∫ x in cube y h,
      vecDot (a x *ᵥ u.grad x) (ψ.grad x) = 0)
    (hv : ∀ ψ : H10Function (cube y h), ∫ x in cube y h,
      vecDot ((a x)ᵀ *ᵥ v.grad x) (ψ.grad x) = 0)
    (hXu : MemVectorL2On (cube y h) (fun x => a x *ᵥ u.grad x))
    (hXv : MemVectorL2On (cube y h) (fun x => (a x)ᵀ *ᵥ v.grad x))
    (hJ : IsSolenoidalZero (cube y h) (fun x => a x *ᵥ u.grad x - (a x)ᵀ *ᵥ v.grad x - Y x)) :
    ∀ φ : WeakTestFunction (cube y (3 * h)),
      (∫ x in cube y (3 * h), vecDot (faceReflectedCoeff y h a x *ᵥ U.grad x +
        faceReflectedForcing y h a w.grad Y x) (φ.grad x)) = 0 := by
  intro φ
  let Q := cube y h
  let Q3 := cube y (3 * h)
  let R (x : Vec d) := a x *ᵥ u.grad x + (a x)ᵀ *ᵥ v.grad x
  let J (x : Vec d) := a x *ᵥ u.grad x - (a x)ᵀ *ᵥ v.grad x - Y x
  let F (x : Vec d) := faceReflectedCoeff y h a x *ᵥ U.grad x + faceReflectedForcing y h a w.grad Y x
  let I (x : Vec d) := 2 * vecDot (F x) (φ.grad x)
  let S (ε : Fin d → SignType) (x : Vec d) := faceTileMatrix ε *ᵥ φ.grad (reflectPoint y h ε x)
  let rhs (ε : Fin d → SignType) (x : Vec d) := vecDot (faceTileParity ε • R x + J x) (S ε x)
  have hpt (ε : Fin d → SignType) (x : Vec d) (hx : x ∈ faceTile y h ε) :
      I x = rhs ε (reflectPoint y h ε x) := by
    have hF : (2 : ℝ) • F x = faceTileMatrix ε *ᵥ
        (faceTileParity ε • R (reflectPoint y h ε x) + J (reflectPoint y h ε x)) := by
      dsimp only [F, faceReflectedCoeff, faceReflectedForcing, R, J]
      rw [onFaceTiles_apply y hh _ ε hx, onFaceTiles_apply y hh _ ε hx, hU ε x hx]
      exact faceFlux_identity ε _ _ _ _ _
    have hf : (2 : ℝ) * vecDot (F x) (φ.grad x) = vecDot ((2 : ℝ) • F x) (φ.grad x) := by
      change _ = ((2 : ℝ) • F x) ⬝ᵥ φ.grad x
      rw [smul_dotProduct, smul_eq_mul]
      rfl
    dsimp only [I, rhs, S]
    rw [hf, hF, reflectPoint_involutive, ← vecDot_faceTileMatrix ε]
    rw [mulVec_mulVec, faceTileMatrix_mul_self, one_mulVec]
  have hR : MemVectorL2On Q R := fun i => (hXu i).add (hXv i)
  have hS (ε : Fin d → SignType) : MemVectorL2On Q (S ε) := by
    intro i
    simp only [S, faceTileMatrix_mulVec]
    apply MemLp.const_mul
    have hf := (φ.grad_memVectorL2On i).mono_measure
      (Measure.restrict_mono_set volume (faceTile_subset_threeCube y hh ε))
    exact hf.comp_measurePreserving (measurePreserving_reflectPoint_cube y h ε)
  have hrhs (ε : Fin d → SignType) : Integrable (rhs ε) (volumeOn Q) :=
    integrableOn_vecDot_of_memVectorL2On (fun i => ((hR i).const_mul _).add (hJ.1 i)) (hS ε)
  have hint (ε : Fin d → SignType) : Integrable I (volumeOn (faceTile y h ε)) := by
    apply ((measurePreserving_reflectPoint_tile y h ε).integrable_comp_of_integrable (hrhs ε)).congr
    exact ae_restrict_of_forall_mem (faceTile_isOpen y h ε).measurableSet fun x hx => (hpt ε x hx).symm
  have hei (ε : Fin d → SignType) : (∫ x in faceTile y h ε, I x) = ∫ x in Q, rhs ε x := by
    calc
      _ = ∫ x in faceTile y h ε, rhs ε (reflectPoint y h ε x) :=
        integral_congr_ae (ae_restrict_of_forall_mem (faceTile_isOpen y h ε).measurableSet (hpt ε))
      _ = _ := (measurePreserving_reflectPoint_tile y h ε).integral_comp
        (reflectPoint_measurableEmbedding y h ε) (rhs ε)
  obtain ⟨ψ, _, hψ⟩ := exists_faceTest_unsigned y h φ
  obtain ⟨ψ₀, _, hψ₀⟩ := exists_faceTest_signed y hh φ
  have hzeroR : (∫ x in Q, vecDot (R x) (ψ₀.grad x)) = 0 := by
    have he (x : Vec d) : vecDot (R x) (ψ₀.grad x) =
        vecDot (a x *ᵥ u.grad x) (ψ₀.grad x) + vecDot ((a x)ᵀ *ᵥ v.grad x) (ψ₀.grad x) :=
      add_dotProduct _ _ _
    simp_rw [he]
    rw [integral_add (integrableOn_vecDot_of_memVectorL2On hXu ψ₀.toH1Function.gradMemL2)
      (integrableOn_vecDot_of_memVectorL2On hXv ψ₀.toH1Function.gradMemL2), hu, hv, add_zero]
  have hzeroJ := hJ.2 ψ
  have hzero : (∫ x in Q3, I x) = 0 := by
    change (∫ x, I x ∂volumeOn Q3) = 0
    have hs : Summable (fun ε => ∫ x, ‖I x‖ ∂volumeOn (faceTile y h ε)) :=
      summable_of_hasFiniteSupport (Set.toFinite _)
    rw [restrict_threeCube_eq_sum_tiles y hh,
      integral_sum_measure (integrable_sum_measure hint hs), tsum_fintype]
    simp_rw [hei]
    rw [← integral_finsetSum _ (fun ε _ => hrhs ε)]
    have he (x : Vec d) : (∑ ε, rhs ε x) = vecDot (R x) (ψ₀.grad x) + vecDot (J x) (ψ.grad x) := by
      rw [hψ, hψ₀]
      exact vecDot_pair_sum _ _ _ _
    change (∫ x in Q, vecDot (J x) (ψ.grad x)) = 0 at hzeroJ
    rw [show (fun x => ∑ ε, rhs ε x) = fun x => vecDot (R x) (ψ₀.grad x) + vecDot (J x) (ψ.grad x) from
      funext he,
      integral_add (integrableOn_vecDot_of_memVectorL2On hR ψ₀.toH1Function.gradMemL2)
        (integrableOn_vecDot_of_memVectorL2On hJ.1 ψ.gradMemL2), hzeroR, hzeroJ, add_zero]
  change (∫ x in Q3, vecDot (F x) (φ.grad x)) = 0
  rw [show I = (fun x => 2 * vecDot (F x) (φ.grad x)) from rfl, integral_const_mul] at hzero
  linarith only [hzero]

end IsotropicDrift.Foundations.FacesCore
