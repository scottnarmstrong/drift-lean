/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.Gauge.Integrability
import PDEFoundation.Ambient.CoefficientField
import PDEFoundation.Ambient.EllipticNormalization

/-!
# Qualitative Dirichlet coefficients at the comparison stage

The paper, Section 15 and
e.ellipticity.sk in Section 6.
-/

public section

open Filter MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction
open IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)}

private theorem ae_abs_entry_le {g : Vec d → ℝ}
    (hg : MemLp g ⊤ (volume.restrict U)) :
    ∀ᵐ x ∂volume.restrict U, |g x| ≤ (eLpNorm g ⊤ (volume.restrict U)).toReal := by
  have h := ae_le_eLpNormEssSup (f := g) (μ := volume.restrict U)
  rw [← eLpNorm_exponent_top hg.aestronglyMeasurable] at h
  exact h.mono fun x hx => by
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    exact ENNReal.toReal_mono hg.eLpNorm_ne_top hx

private theorem op_bound_of_entrywise {A : Mat d} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, |A i j| ≤ B) (v : Vec d) :
    vecEuclideanNorm (matVecMul A v) ≤ (Real.sqrt d * (d : ℝ) * B) * vecEuclideanNorm v := by
  refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans ?_
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hN : 0 ≤ (d : ℝ) * (B * vecEuclideanNorm v) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB (vecEuclideanNorm_nonneg _))
  apply (pi_norm_le_iff_of_nonneg hN).2
  intro i
  rw [Real.norm_eq_abs, matVecMul_apply]
  calc
    _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _j : Fin d, B * vecEuclideanNorm v := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (h i j) (abs_apply_le_vecEuclideanNorm v j) (abs_nonneg _) hB
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem diag_gaugedCoeff {a h : Mat d} (hs : h.transpose = -h) (ρ : ℝ) (v : Vec d) :
    vecDot v (matVecMul (symmPart (ρ • a - h)) v) = ρ * vecDot v (matVecMul a v) := by
  have hd : vecDot v (matVecMul h v) = 0 := by
    change v ⬝ᵥ h.mulVec v = 0
    have he := Matrix.dotProduct_mulVec v h v
    rw [← Matrix.mulVec_transpose, hs, Matrix.neg_mulVec, neg_dotProduct,
      dotProduct_comm (h.mulVec v) v] at he
    linarith only [he]
  rw [vecDot_symmPart_matVecMul]
  change v ⬝ᵥ (ρ • a - h).mulVec v = ρ * (v ⬝ᵥ a.mulVec v)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  change ρ * (v ⬝ᵥ a.mulVec v) - vecDot v (matVecMul h v) = _
  rw [hd, sub_zero]

/-- The stage data in Section 15 give measurable bounded diffusion,
qualitative coercivity and L^{2d} drift on the bounded comparison domain.
The separate symmetric form bound retains the pointwise density floor in
e.ellipticity.sk as used in Section 15. -/
theorem stage_coefficients_qualitative (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty) {Lam : ℝ} (hLam : 1 ≤ Lam)
    {a h : Vec d → Mat d} {b Dρ : Vec d → Vec d} {ρ : Vec d → ℝ}
    {Dh : Fin d → Fin d → Vec d → Vec d}
    (hReal : InRealizationSpace Lam ⟨a, fun _ => b⟩)
    (hpos : ∀ x, 0 < ρ x) (hCont : Continuous ρ)
    (hρ : IsW1pLocWithGrad (2 * d : ℕ) ρ Dρ)
    (hh : ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => h x i j) (Dh i j))
    (hskew : ∀ x, (h x).transpose = -h x) :
    let c := gaugedCoeff a ρ h
    let e := gaugedDrift a b ρ Dρ Dh
    MemLp ρ ⊤ (volume.restrict U) ∧
      (∀ i : Fin d, MemLp (fun x => e x i) (2 * d : ℕ) (volume.restrict U)) ∧
      (∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
        ρ x * vecNormSq v ≤ vecDot v (matVecMul (symmPart (c x)) v)) ∧
      AEStronglyMeasurable c (volume.restrict U) ∧
      ∃ k M : ℝ, 0 < k ∧ IsBoundedCoercive c U k M := by
  intro c e
  have hK := hUb.isCompact_closure
  have hm := Measure.restrict_mono_set (volume : Measure (Vec d)) (subset_closure (s := U))
  have hp : ENNReal.ofReal (2 * (d : ℝ)) = (2 * d : ℕ) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ENNReal.ofReal_natCast]
  have hd' : (d : ℝ) < 2 * (d : ℝ) := by
    have h : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    linarith only [h]
  have hb i := ((hReal.2.2 0 _ hK i).mono_measure hm)
  have Da i := ((hρ.2.2 _ hK i).mono_measure hm)
  have Ha i j := (((hh i j).2.2 _ hK i).mono_measure hm)
  have hAe : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecNormSq v ≤ vecDot v (matVecMul (a x) v) ∧
        Lam⁻¹ * vecNormSq v ≤ vecDot v (matVecMul (a x)⁻¹ v) := ae_restrict_of_ae hReal.2.1
  have hMeasA : AEStronglyMeasurable a (volume.restrict U) :=
    hReal.1.mono_measure (Measure.restrict_le_self (s := U))
  have hA i j : AEStronglyMeasurable (fun x => a x i j) (volume.restrict U) := by
    have h : Continuous (fun A : Mat d => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact h.comp_aestronglyMeasurable hMeasA
  have hM : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecEuclideanNorm (matVecMul (a x) v) ≤ Lam * vecEuclideanNorm v :=
    hAe.mono fun x hx v => vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix
      ⟨zero_lt_one, hLam, fun ξ => by simpa only [one_mul] using (hx ξ).1, fun ξ => (hx ξ).2⟩ v
  have hAb i j := memLp_top_matrix_entry hA hM i j
  have hlocal {v : Vec d → ℝ} (hv : W1pLoc univ (2 * d : ℕ) v) :
      MemLp v ⊤ (volume.restrict U) := by
    rw [← hp] at hv
    exact (memLpLocOn_top_of_w1pLoc (by omega) isOpen_univ hd' hv _ hK (subset_univ _)).mono_measure hm
  have hρb := hlocal hρ.1
  have hC (i j : Fin d) : MemLp (fun x => c x i j) ⊤ (volume.restrict U) :=
    (hρb.fun_mul (hAb i j)).sub (hlocal (hh i j).1)
  have he (j : Fin d) : MemLp (fun x => e x j) (2 * d : ℕ) (volume.restrict U) := by
    change MemLp (fun x => (∑ i, a x i j * Dρ x i) + ρ x * b x j - ∑ i, Dh i j x i)
      (2 * d : ℕ) (volume.restrict U)
    exact ((memLp_finsetSum _ fun i _ => (hAb i j).fun_mul (Da i)).add
      (hρb.fun_mul (hb j))).sub (memLp_finsetSum _ fun i _ => Ha i j)
  have hCmeas : AEStronglyMeasurable c (volume.restrict U) := by
    change AEStronglyMeasurable (fun x i j => c x i j) (volume.restrict U)
    apply AEMeasurable.aestronglyMeasurable
    exact aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => (hC i j).aemeasurable
  have hCfloor : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      ρ x * vecNormSq v ≤ vecDot v (matVecMul (symmPart (c x)) v) :=
    hAe.mono fun x hx v => by
      change ρ x * vecNormSq v ≤ vecDot v (matVecMul (symmPart (ρ x • a x - h x)) v)
      rw [diag_gaugedCoeff (hskew x)]
      exact mul_le_mul_of_nonneg_left (hx v).1 (hpos x).le
  refine ⟨hρb, he, hCfloor, hCmeas, ?_⟩
  obtain ⟨x₀, hx₀, hMin⟩ := hK.exists_isMinOn (hne.mono subset_closure) hCont.continuousOn
  let V (i j : Fin d) := (eLpNorm (fun x => c x i j) ⊤ (volume.restrict U)).toReal
  let B := ∑ i : Fin d, ∑ j : Fin d, V i j
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hTop : ∀ᵐ x ∂volume.restrict U, ∀ i j, |c x i j| ≤ B := by
    have h := ae_all_iff.mpr fun i : Fin d => ae_all_iff.mpr fun j : Fin d => ae_abs_entry_le (hC i j)
    filter_upwards [h] with x hx i j
    exact (hx i j).trans ((Finset.single_le_sum (f := V i) (fun _ _ => ENNReal.toReal_nonneg)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, V i j)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) (Finset.mem_univ i)))
  have hCM := hTop.mono fun x hx v => op_bound_of_entrywise hB hx v
  have hCEll : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      ρ x₀ * vecNormSq v ≤ vecDot v (matVecMul (c x) v) := by
    filter_upwards [hCfloor, ae_restrict_mem hU.measurableSet] with x hx hxU v
    rw [← vecDot_symmPart_matVecMul]
    exact (mul_le_mul_of_nonneg_right (hMin (subset_closure hxU)) (vecNormSq_nonneg _)).trans (hx v)
  exact ⟨ρ x₀, _, hpos x₀, isBoundedCoercive_of hCmeas hCM hCEll⟩

end IsotropicDrift.Foundations.DirichletCore
