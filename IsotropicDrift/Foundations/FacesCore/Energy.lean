/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import IsotropicDrift.Frozen.Defs.IsCGData
public import IsotropicDrift.Frozen.Defs.Mat2
public import IsotropicDrift.Frozen.Defs.VecPair
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
import IsotropicDrift.Foundations.CoarseGrainedMore.Potentials
import IsotropicDrift.Foundations.CoarseGrainedMore.AdmissibleIdentity
import IsotropicDrift.Foundations.GaugeSens.BlockIdentities
import PDEFoundation.Ambient.MatrixPerturbation
import PDEFoundation.Ambient.EllipticNormalization

/-!
# Energy of the trial and minimizer

The trial bounds the minimum in Section 8. The energy
identity for the two potentials then controls their exterior gradients.
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ} {U K : Set (Vec d)} {a : Vec d → Mat d}

/-- The qualitative coefficient assumptions in `d.obstacle`(d) give the
coarse-grained energy its domain of definition. -/
theorem isCGData_of_isNearIdentityOff {cEff : ℝ} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (h : IsNearIdentityOff cEff U K a) : IsCGData U a :=
  ⟨hU, hb, h.1, h.2.1, h.2.2.1⟩

private theorem half_le_symmPart_of_close {c : Mat d} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hc : IsMatrixPerturbationLE ε c 1) (ξ : Vec d) :
    (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart c) ξ) := by
  rw [vecDot_symmPart_matVecMul]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hε]) (vecNormSq_nonneg ξ)).trans
    (one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE hc ξ)

private theorem abs_entry_le_two_of_close {c : Mat d} {ε : ℝ} (hε : ε ≤ 1)
    (hc : IsMatrixPerturbationLE ε c 1) : ∀ i j, |c i j| ≤ 2 := by
  refine abs_apply_le_of_norm_matVecMul_le ?_
  intro ξ
  exact (vecEuclideanNorm_matVecMul_le_one_add_delta_mul_of_isMatrixPerturbationLE hc ξ).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hε]) (vecEuclideanNorm_nonneg _))

private theorem sum_elim_norm_sq (x y : Vec d) :
    (∑ i : Fin d ⊕ Fin d, (Sum.elim x y i) ^ 2) = vecNormSq x + vecNormSq y := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, vecNormSq_eq_sum_sq]

private theorem vecNormSq_add_le_of_norm_add_le (x y : Vec d) {b : ℝ}
    (h : vecEuclideanNorm x + vecEuclideanNorm y ≤ b) :
    vecNormSq x + vecNormSq y ≤ b ^ 2 := by
  have h₁ := vecEuclideanNorm_sq x
  have h₂ := vecEuclideanNorm_sq y
  have ht : 0 ≤ vecEuclideanNorm x * vecEuclideanNorm y :=
    mul_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _)
  have hc : (vecEuclideanNorm x + vecEuclideanNorm y) ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _)) h 2
  nlinarith only [h₁, h₂, ht, hc]

/-- The vanishing trial in the paper gives the quadratic energy bound in
Section 8. The numerical factor depends only on dimension. -/
theorem coarseGrained_bound_of_trial (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hK : MeasurableSet K) {ε C : ℝ} (hε : 2 * ε ≤ 1 / 8)
    (ha : IsNearIdentityOff ε U K a) {A : Mat2 d} (hA : IsCoarseGrained U a A)
    (p q : Vec d) (φ : H10Function U) {g : Vec d → Vec d} (hg : IsSolenoidalZero U g)
    (hzero : ∀ᵐ x ∂volumeOn U, x ∈ K → p + φ.grad x = 0 ∧ q + g x = 0)
    (hbound : ∀ᵐ x ∂volumeOn U, vecEuclideanNorm (p + φ.grad x) + vecEuclideanNorm (q + g x) ≤
      C * Real.sqrt (vecNormSq p + vecNormSq q)) :
    vec2 p q ⬝ᵥ (A *ᵥ vec2 p q) ≤
      ((1 + (d : ℝ) ^ 2 * 2 ^ 2) * 5 * C ^ 2) * (vecNormSq p + vecNormSq q) := by
  obtain ⟨μ, M, hEll⟩ := (isCGData_iff_exists_ellipticOn.mp (isCGData_of_isNearIdentityOff hU hb ha)).2.2
  let X (x : Vec d) := Sum.elim (p + φ.grad x) (q + g x)
  let D := ((1 + (d : ℝ) ^ 2 * 2 ^ 2) * 5 * C ^ 2) * (vecNormSq p + vecNormSq q)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))
  have hX := memLp_admissible hb p q φ hg
  have hInt := hEll.integrable_pairing hX hX
  have hC : ∀ᵐ x ∂volumeOn U, x ∉ K → IsMatrixPerturbationLE (2 * ε) (a x) 1 := by
    apply (ae_restrict_iff' hK.compl).mp
    rw [volumeOn, Measure.restrict_restrict hK.compl, inter_comm]
    exact ha.2.2.2
  have hp : ∀ᵐ x ∂volumeOn U, X x ⬝ᵥ (blockMatrix (a x) *ᵥ X x) ≤ D := by
    filter_upwards [hC, hzero, hbound] with x hcx hz hx
    by_cases hxK : x ∈ K
    · obtain ⟨h₁, h₂⟩ := hz hxK
      have hX0 : X x = 0 := by
        ext i
        cases i <;> simp only [X, h₁, h₂, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
      rw [hX0, zero_dotProduct]
      exact hD
    · have hc := hcx hxK
      have he := blockMatrix_quadratic_le (by norm_num : (0 : ℝ) < 1 / 2)
        (abs_entry_le_two_of_close (hε.trans (by norm_num)) hc)
        (half_le_symmPart_of_close (hε.trans (by norm_num)) hc) (X x)
      dsimp only [X] at he
      rw [sum_elim_norm_sq, show (1 : ℝ) + 2 / (1 / 2) = 5 by norm_num] at he
      refine he.trans ?_
      have hn := vecNormSq_add_le_of_norm_add_le (p + φ.grad x) (q + g x) hx
      rw [mul_pow, Real.sq_sqrt (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))] at hn
      dsimp only [D]
      rw [mul_assoc ((1 + (d : ℝ) ^ 2 * 2 ^ 2) * 5)]
      exact mul_le_mul_of_nonneg_left hn (by positivity)
  have hvol : volume U ≠ 0 := (hU.measure_pos volume hne).ne'
  have hf := hb.measure_lt_top (μ := (volume : Measure (Vec d)))
  have : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hf.ne
  have havg : (⨍ x in U, X x ⬝ᵥ (blockMatrix (a x) *ᵥ X x)) ≤ D := by
    have hh := integral_mono_ae hInt (integrable_const D) hp
    rw [← setAverage_const hvol hf.ne D, setAverage_eq, setAverage_eq]
    exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hv : (⨍ x in U, (1 / 2 : ℝ) * (X x ⬝ᵥ (blockMatrix (a x) *ᵥ X x))) ∈ cgEnergies U a p q :=
    ⟨φ, g, hg, rfl⟩
  have hh := (hA.2 p q).2 hv
  change (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) ≤ _ at hh
  rw [setAverage_eq, integral_const_mul, smul_eq_mul] at hh
  rw [setAverage_eq, smul_eq_mul] at havg
  linarith only [hh, havg, show (volume.real U)⁻¹ * ((1 / 2 : ℝ) *
    ∫ x in U, X x ⬝ᵥ (blockMatrix (a x) *ᵥ X x)) = (1 / 2 : ℝ) *
      ((volume.real U)⁻¹ * ∫ x in U, X x ⬝ᵥ (blockMatrix (a x) *ᵥ X x)) by ring]

/-- The unweighted exterior energy is bounded by the weighted energy of the
minimizer (Section 8). -/
theorem exteriorEnergy_le_of_minimizer (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hK : MeasurableSet K) {ε : ℝ} (hε : 2 * ε ≤ 1 / 8)
    (ha : IsNearIdentityOff ε U K a) {A : Mat2 d} (p q : Vec d)
    (φ : H10Function U) {g : Vec d → Vec d} (hg : IsSolenoidalZero U g)
    (henergy : (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) =
      ⨍ x in U, (1 / 2 : ℝ) *
        (vec2 (p + φ.grad x) (q + g x) ⬝ᵥ (blockMatrix (a x) *ᵥ vec2 (p + φ.grad x) (q + g x))))
    (u v : H1Function U)
    (huv : ∀ᵐ x ∂volumeOn U, p + φ.grad x = u.grad x + v.grad x)
    (hflux : ∀ᵐ x ∂volumeOn U, q + g x = a x *ᵥ u.grad x - (a x)ᵀ *ᵥ v.grad x) :
    (∫ x in U \ K, vecNormSq (u.grad x) + vecNormSq (v.grad x)) ≤
      volume.real U * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) := by
  obtain ⟨μ, M, he⟩ := (isCGData_iff_exists_ellipticOn.mp (isCGData_of_isNearIdentityOff hU hb ha)).2.2
  let X (x : Vec d) := vec2 (p + φ.grad x) (q + g x)
  let E (x : Vec d) := X x ⬝ᵥ (blockMatrix (a x) *ᵥ X x)
  let N (x : Vec d) := vecNormSq (u.grad x) + vecNormSq (v.grad x)
  have hX : ∀ α, MemLp (fun x => X x α) 2 (volumeOn U) := memLp_admissible hb p q φ hg
  have hE : Integrable E (volumeOn U) := he.integrable_pairing hX hX
  have hEformula : ∀ᵐ x ∂volumeOn U,
      E x = 2 * (u.grad x ⬝ᵥ (symmPart (a x) *ᵥ u.grad x)) +
        2 * (v.grad x ⬝ᵥ (symmPart (a x) *ᵥ v.grad x)) := by
    filter_upwards [he.elliptic, huv, hflux] with x hx h₁ h₂
    dsimp only [E, X]
    rw [h₁, h₂, ← cgBlock_eq_blockMatrix]
    exact GaugeSens.cgBlock_quad_potentials (a x) (isUnit_det_symmPart he.pos hx) _ _
  have hC : ∀ᵐ x ∂volumeOn U, x ∉ K → IsMatrixPerturbationLE (2 * ε) (a x) 1 := by
    apply (ae_restrict_iff' hK.compl).mp
    rw [volumeOn, Measure.restrict_restrict hK.compl, inter_comm]
    exact ha.2.2.2
  have hineq : ∀ᵐ x ∂volumeOn U, Kᶜ.indicator N x ≤ E x := by
    filter_upwards [hEformula, hC, he.elliptic] with x hx hc hell
    by_cases hk : x ∈ K
    · rw [indicator_of_notMem (show x ∉ Kᶜ from fun h => h hk), hx]
      exact add_nonneg (mul_nonneg (by norm_num) ((mul_nonneg he.pos.le (vecNormSq_nonneg _)).trans (hell _)))
        (mul_nonneg (by norm_num) ((mul_nonneg he.pos.le (vecNormSq_nonneg _)).trans (hell _)))
    · rw [indicator_of_mem (show x ∈ Kᶜ from hk), hx]
      have hu := half_le_symmPart_of_close (hε.trans (by norm_num)) (hc hk) (u.grad x)
      have hv := half_le_symmPart_of_close (hε.trans (by norm_num)) (hc hk) (v.grad x)
      change (1 / 2 : ℝ) * vecNormSq (u.grad x) ≤ u.grad x ⬝ᵥ (symmPart (a x) *ᵥ u.grad x) at hu
      change (1 / 2 : ℝ) * vecNormSq (v.grad x) ≤ v.grad x ⬝ᵥ (symmPart (a x) *ᵥ v.grad x) at hv
      dsimp only [N]
      linarith only [hu, hv]
  have hN : Integrable N (volumeOn U) := by
    apply Integrable.add
    · simp only [vecNormSq_eq_sum_sq]
      exact integrable_finsetSum _ fun i _ => by
        rw [show (fun x => u.grad x i ^ 2) = (fun x => u.grad x i) * (fun x => u.grad x i) by funext x; exact pow_two _]
        exact (u.gradMemL2 i).integrable_mul (u.gradMemL2 i)
    · simp only [vecNormSq_eq_sum_sq]
      exact integrable_finsetSum _ fun i _ => by
        rw [show (fun x => v.grad x i ^ 2) = (fun x => v.grad x i) * (fun x => v.grad x i) by funext x; exact pow_two _]
        exact (v.gradMemL2 i).integrable_mul (v.gradMemL2 i)
  have h := integral_mono_ae (hN.indicator hK.compl) hE hineq
  rw [integral_indicator hK.compl, volumeOn, Measure.restrict_restrict hK.compl, inter_comm] at h
  change (∫ x in U \ K, N x) ≤ ∫ x in U, E x at h
  have hval : (∫ x in U, E x) = volume.real U * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) := by
    by_cases hV : volume.real U = 0
    · rw [hV, zero_mul]
      have hv0 : volume U = 0 := (ENNReal.toReal_eq_zero_iff _).mp hV |>.resolve_right hb.measure_lt_top.ne
      simp only [Measure.restrict_eq_zero.mpr hv0, integral_zero_measure]
    · change (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) = ⨍ x in U, (1 / 2 : ℝ) * E x at henergy
      rw [setAverage_eq, integral_const_mul, smul_eq_mul, inv_mul_eq_div, eq_div_iff hV] at henergy
      rw [mul_comm (volume.real U)]
      linarith only [henergy, show (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) * volume.real U =
        (1 / 2 : ℝ) * ((vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) * volume.real U) by ring]
  exact h.trans_eq hval

end IsotropicDrift.Foundations.FacesCore
