/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.Minimizer
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
public import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Integrated minimizer estimates

The gradient is controlled by the global floor. The current only needs
a quantitative estimate off the filling plateaux, where both the floor
and the coefficient bounds are dimensional
(Section 11).
-/

public section

open MeasureTheory Matrix Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {Q E : Set (Vec d)}

/-- The first component of the minimizer energy controls the gradient
with the same floor as the symmetric part (Section 11). -/
theorem floor_mul_vecNormSq_le_blockQuad {c : Mat d} {lam : ℝ} (h : 0 < lam)
    (hf : ∀ v : Vec d, lam * vecNormSq v ≤ cgSymmNormSq c v) (a b : Vec d) :
    lam * vecNormSq a ≤ vec2 a b ⬝ᵥ (cgBlock c *ᵥ vec2 a b) := by
  change lam * vecNormSq a ≤ Sum.elim a b ⬝ᵥ (blockMatrix c *ᵥ Sum.elim a b)
  rw [dotProduct_blockMatrix_mulVec]
  let w := (symmPart c)⁻¹ *ᵥ (b - skewPart c *ᵥ a)
  have hi : (symmPart c) *ᵥ w = b - skewPart c *ᵥ a := by
    dsimp only [w]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_symmPart h hf), one_mulVec]
  change lam * vecNormSq a ≤ cgSymmNormSq c a + w ⬝ᵥ (b - skewPart c *ᵥ a)
  rw [← hi]
  exact (hf a).trans (le_add_of_nonneg_right ((mul_nonneg h.le (vecNormSq_nonneg w)).trans (hf w)))

private theorem nonneg_blockQuad {c : Mat d} {lam : ℝ} (h : 0 < lam)
    (hf : ∀ v : Vec d, lam * vecNormSq v ≤ cgSymmNormSq c v) (a b : Vec d) :
    0 ≤ vec2 a b ⬝ᵥ (cgBlock c *ᵥ vec2 a b) :=
  (mul_nonneg h.le (vecNormSq_nonneg a)).trans (floor_mul_vecNormSq_le_blockQuad h hf a b)

/-- Unnormalized energy bounds for the gradient and exterior current of
a minimizer whose block energy average is at most eight (Section 11).
The exterior also has an independent floor and entry bound. -/
theorem minimizer_energy_bounds {c : Vec d → Mat d} {a b : Vec d → Vec d}
    {lam M : ℝ} (hc : EllipticOn Q c lam M) (hQ : Bornology.IsBounded Q)
    (ha : MemVectorL2On Q a) (hb : MemVectorL2On Q b)
    (havg : (⨍ x in Q, vec2 (a x) (b x) ⬝ᵥ (cgBlock (c x) *ᵥ vec2 (a x) (b x))) ≤ 8)
    (hEQ : E ⊆ Q)
    (hEcoeff : ∀ᵐ x ∂volume.restrict E,
      (∀ i j, |c x i j| ≤ 2) ∧ (∀ v : Vec d, (1 / 2) * vecNormSq v ≤ cgSymmNormSq (c x) v)) :
    lam * (∫ x in Q, vecNormSq (a x)) ≤ 8 * volume.real Q ∧
    (∫ x in E, vecNormSq (b x)) ≤ 16 * (1 + 8 * (d : ℝ) ^ 2) * volume.real Q := by
  let q := fun x => vec2 (a x) (b x) ⬝ᵥ (cgBlock (c x) *ᵥ vec2 (a x) (b x))
  have hm : ∀ i, MemLp (fun x => vec2 (a x) (b x) i) 2 (volume.restrict Q) := by
    intro i
    cases i with
    | inl i => exact ha i
    | inr i => exact hb i
  have hq : IntegrableOn q Q := hc.integrable_pairing hm hm
  have h0 : ∀ᵐ x ∂volume.restrict Q, 0 ≤ q x := hc.elliptic.mono fun x hx =>
    nonneg_blockQuad hc.pos hx _ _
  have hInt : ∫ x in Q, q x ≤ 8 * volume.real Q := by
    by_cases hz : volume Q = 0
    · simp only [Measure.restrict_eq_zero.mpr hz, integral_zero_measure, measureReal_def,
        hz, ENNReal.toReal_zero, mul_zero, le_refl]
    · have hv := ENNReal.toReal_pos hz hQ.measure_lt_top.ne
      change (⨍ x in Q, q x) ≤ 8 at havg
      rw [setAverage_eq, smul_eq_mul] at havg
      exact ((inv_mul_le_iff₀ hv).mp havg).trans_eq (mul_comm _ _)
  constructor
  · rw [← integral_const_mul]
    exact (integral_mono_ae ((integrableOn_vecNormSq_of_memVectorL2On ha).const_mul _) hq
      (hc.elliptic.mono fun x hx => floor_mul_vecNormSq_le_blockQuad hc.pos hx _ _)).trans hInt
  · let C := 1 + 8 * (d : ℝ) ^ 2
    have hC : 0 < C := by dsimp only [C]; positivity
    have hpt : ∀ᵐ x ∂volume.restrict E, vecNormSq (b x) ≤ 2 * C * q x := by
      filter_upwards [hEcoeff] with x hx
      have hbnd := blockMatrix_coercive (show 0 < (1 / 2 : ℝ) by norm_num)
        hx.1 hx.2 (Sum.elim (a x) (b x))
      have hsum : (∑ α, (Sum.elim (a x) (b x) α) ^ 2) = vecNormSq (a x) + vecNormSq (b x) := by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, vecNormSq_eq_sum_sq]
      rw [hsum, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hbnd
      have hz : 0 ≤ vecNormSq (a x) := vecNormSq_nonneg _
      change (1 / 2) * (vecNormSq (a x) + vecNormSq (b x)) ≤
        q x * (1 + 2 * (d : ℝ) ^ 2 * 2 ^ 2) at hbnd
      rw [show 1 + 2 * (d : ℝ) ^ 2 * 2 ^ 2 = C by dsimp only [C]; ring] at hbnd
      linarith only [hbnd, hz]
    have hbE : MemVectorL2On E b := fun i => (hb i).mono_measure (Measure.restrict_mono_set volume hEQ)
    calc
      _ ≤ ∫ x in E, (2 * C) * q x :=
        integral_mono_ae (integrableOn_vecNormSq_of_memVectorL2On hbE) ((hq.mono_set hEQ).const_mul _) hpt
      _ = (2 * C) * ∫ x in E, q x := integral_const_mul _ _
      _ ≤ (2 * C) * ∫ x in Q, q x := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hq h0 (Eventually.of_forall hEQ)) (by positivity)
      _ ≤ (2 * C) * (8 * volume.real Q) := mul_le_mul_of_nonneg_left hInt (by positivity)
      _ = _ := by dsimp only [C]; ring

end IsotropicDrift.Foundations.ConstitutiveCore
