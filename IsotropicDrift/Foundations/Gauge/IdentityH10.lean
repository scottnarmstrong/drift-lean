/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.Defs
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.Gauge.Integrability
import IsotropicDrift.Foundations.Gauge.SkewH10
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier

/-! # Gauge identity for zero-trace tests

On finite-measure open sets, the Dirichlet Sobolev embedding supplies the
test exponent for every first-order term.
-/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {V : Set (Vec d)}

private theorem dot_matVec_transpose (A : Mat d) (u v : Vec d) :
    vecDot (matVecMul A u) v = vecDot (matVecMul A.transpose v) u := by
  simp only [vecDot, matVecMul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem gauge_pointwise (a h : Vec d → Mat d) (b : Vec d → Vec d)
    (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d)
    (x : Vec d) (U P : Vec d) (t : ℝ) :
    vecDot (matVecMul (a x) U) (fun i => t * Dρ x i + ρ x * P i) +
        vecDot (fun j => ρ x * t * b x j) U =
      (vecDot (matVecMul (gaugedCoeff a ρ h x) U) P +
        vecDot (fun j => t * gaugedDrift a b ρ Dρ Dh x j) U) +
      (vecDot (matVecMul (h x) U) P + vecDot (fun j => t * ∑ i, Dh i j x i) U) := by
  have ha := dot_matVec_transpose (a x) U (Dρ x)
  have hleft : vecDot (matVecMul (a x) U) (fun i => t * Dρ x i + ρ x * P i) =
      t * vecDot (matVecMul (a x) U) (Dρ x) + ρ x * vecDot (matVecMul (a x) U) P := by
    simp only [vecDot, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  have hcoef (i : Fin d) : matVecMul (gaugedCoeff a ρ h x) U i =
      ρ x * matVecMul (a x) U i - matVecMul (h x) U i := by
    simp only [matVecMul_apply, gaugedCoeff, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
  rw [hleft, ha]
  simp only [vecDot, hcoef, gaugedDrift, sub_mul, add_mul, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc,
    mul_left_comm t]
  ring

private theorem memVectorL2_matVec (a : Vec d → Mat d) {u : Vec d → Vec d}
    (ha : ∀ i j, MemLpOn V ⊤ (fun x => a x i j)) (hu : MemVectorL2On V u) :
    MemVectorL2On V (fun x => matVecMul (a x) (u x)) :=
  fun i => memLp_finsetSum _ fun j _ => (ha i j).fun_mul (hu j)

/-- The first identity of `e.gauge.identity` for a zero-trace test. The
multiplied test belongs to (H^1_0), and the four weak-form terms are
integrable. The integrals use the product-rule gradient displayed here. -/
theorem gauge_weak_identity_h10 (hd : 3 ≤ d) (hV : IsOpen V) (hfin : volume V ≠ ⊤)
    {a h : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ}
    {Dh : Fin d → Fin d → Vec d → Vec d}
    (ha : ∀ i j, AEStronglyMeasurable (fun x => a x i j) (volumeOn V))
    (hM : ∀ᵐ x ∂volumeOn V, ∀ z, vecEuclideanNorm (matVecMul (a x) z) ≤
      M * vecEuclideanNorm z)
    (ρ : W1pFunction V (ENNReal.ofReal (2 * d)))
    (hρ : MemLpOn V ∞ ρ.toFun)
    (hb : ∀ j, MemLpOn V (ENNReal.ofReal (2 * d)) (fun x => b x j))
    (hh : ∀ i j, MemLpOn V ∞ (fun x => h x i j))
    (hw : ∀ i j, HasWeakGradientOn V (fun x => h x i j) (Dh i j))
    (hDh : ∀ i j, MemLpOn V (ENNReal.ofReal (2 * d)) (fun x => Dh i j x i))
    (hs : ∀ x ∈ V, ∀ i j, h x i j = -h x j i)
    (u : H1Function V) (φ : H10Function V) :
    let t := φ.toH1Function.toFun
    let Dt := φ.toH1Function.grad
    let P (x : Vec d) (i : Fin d) := t x * ρ.grad x i + ρ.toFun x * Dt x i
    let L₁ (x : Vec d) := vecDot (matVecMul (a x) (u.grad x)) (P x)
    let L₂ (x : Vec d) := vecDot (fun j => ρ.toFun x * t x * b x j) (u.grad x)
    let R₁ (x : Vec d) := vecDot (matVecMul (gaugedCoeff a ρ.toFun h x) (u.grad x)) (Dt x)
    let R₂ (x : Vec d) :=
      vecDot (fun j => t x * gaugedDrift a b ρ.toFun ρ.grad Dh x j) (u.grad x)
    MemH10 V (fun x => ρ.toFun x * t x) ∧
    HasWeakGradientOn V (fun x => ρ.toFun x * t x) P ∧
    IntegrableOn L₁ V ∧ IntegrableOn L₂ V ∧ IntegrableOn R₁ V ∧ IntegrableOn R₂ V ∧
    (∫ x in V, L₁ x + L₂ x) = ∫ x in V, R₁ x + R₂ x := by
  dsimp only
  let t := φ.toH1Function.toFun
  let Dt := φ.toH1Function.grad
  let p := ENNReal.ofReal (2 * (d : ℝ))
  let q := gaugeTestExponent d
  let : ENNReal.HolderTriple p q 2 := SobolevAdapt.holderTriple_two_mul_dim d hd
  let : IsFiniteMeasure (volumeOn V) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hfin.lt_top⟩
  have ht : MemLpOn V q t :=
    (SobolevAdapt.memLp_sobolevConjugate_two_of_h10 hd φ).mono_exponent (gaugeTestExponent_le hd)
  let w := SobolevAdapt.mulH1 hV hfin (gauge_two_le_exp hd) ρ hρ φ.toH1Function ht
  have hP : w.grad = (fun x i => t x * ρ.grad x i + ρ.toFun x * Dt x i) := by
    funext x i
    exact add_comm _ _
  have hA := memLp_top_matrix_entry ha hM
  have hJ (j : Fin d) : MemLpOn V p (fun x => ∑ i, Dh i j x i) :=
    memLp_finsetSum _ fun i _ => hDh i j
  have hB (j : Fin d) : MemLpOn V p (fun x => ρ.toFun x * b x j) := hρ.fun_mul (hb j)
  have hE (j : Fin d) : MemLpOn V p (fun x => gaugedDrift a b ρ.toFun ρ.grad Dh x j) :=
    ((memLp_finsetSum _ (fun i _ => (hA i j).fun_mul (ρ.gradMemLp i))).add (hB j)).sub (hJ j)
  have hC (i j : Fin d) : MemLpOn V ∞ (fun x => gaugedCoeff a ρ.toFun h x i j) :=
    (hρ.fun_mul (hA i j)).sub (hh i j)
  have hL₁ := integrableOn_vecDot_of_memVectorL2On (memVectorL2_matVec a hA u.gradMemL2)
    (hP ▸ w.gradMemL2)
  have hL₂ : IntegrableOn (fun x => vecDot (fun j => ρ.toFun x * t x * b x j) (u.grad x)) V := by
    apply integrableOn_vecDot_of_memVectorL2On _ u.gradMemL2
    intro j
    have he : (fun x => (ρ.toFun x * b x j) * t x) =ᵐ[volumeOn V]
        (fun x => ρ.toFun x * t x * b x j) := Filter.Eventually.of_forall fun x => by ring
    exact (memLp_congr_ae he).mp ((hB j).fun_mul ht)
  have hR₁ := integrableOn_vecDot_of_memVectorL2On
    (memVectorL2_matVec (gaugedCoeff a ρ.toFun h) hC u.gradMemL2) φ.toH1Function.gradMemL2
  have hR₂ := integrableOn_vecDot_of_memVectorL2On (F := fun x j =>
    t x * gaugedDrift a b ρ.toFun ρ.grad Dh x j)
    (fun j => (memLp_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)).mp ((hE j).fun_mul ht))
    u.gradMemL2
  have hS₁ := integrableOn_vecDot_of_memVectorL2On (memVectorL2_matVec h hh u.gradMemL2)
    φ.toH1Function.gradMemL2
  have hS₂ := integrableOn_vecDot_of_memVectorL2On (F := fun x j => t x * ∑ i, Dh i j x i)
    (fun j => (memLp_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)).mp ((hJ j).fun_mul ht))
    u.gradMemL2
  refine ⟨SobolevAdapt.memH10_mul hd hV hfin ρ hρ φ, hP ▸ w.hasWeakGradient,
    hL₁, hL₂, hR₁, hR₂, ?_⟩
  simp_rw [gauge_pointwise a h b ρ.toFun ρ.grad Dh]
  have hsum := integral_add (hR₁.add hR₂) (hS₁.add hS₂)
  have hskew := integral_add hS₁ hS₂
  simp only [Pi.add_apply] at hsum hskew
  rw [hsum, hskew, integral_skew_gradient_mul_h10 hd hV hfin hh hw hDh hs u φ,
    neg_add_cancel, add_zero]

end IsotropicDrift.Foundations
