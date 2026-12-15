/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Inversion
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import Mathlib.Algebra.Order.Star.Real

/-!
# The energy identity for admissible fields

The paper, Lemma `l.cg`(a), Section 6: for every admissible
`X = (p + ∇φ, q + g)`,
`⨍_U X · A_c X = 2 p · q + ⨍_U |X₁ - Θ|²_{s_c}` with `Θ = s_c⁻¹ (X₂ - k_c X₁)`.
Only boundedness and openness of `U` are used (no Poincaré–Wirtinger inequality).
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}

/-- `Θ = s_c⁻¹ (X₂ - k_c X₁)` (Section 6). -/
@[expose] noncomputable def cgTheta (m : PDE.Mat d) (a b : PDE.Vec d) : PDE.Vec d :=
  (PDE.symmPart m)⁻¹ *ᵥ (b - PDE.skewPart m *ᵥ a)

/-- `|ξ|²_{s_c} = ξ · s_c ξ`. -/
@[expose] noncomputable def cgSymmNormSq (m : PDE.Mat d) (ξ : PDE.Vec d) : ℝ :=
  ξ ⬝ᵥ (PDE.symmPart m *ᵥ ξ)

theorem dotProduct_skewPart_self (m : PDE.Mat d) (a : PDE.Vec d) :
    a ⬝ᵥ (PDE.skewPart m *ᵥ a) = 0 := by
  have h : a ⬝ᵥ (PDE.skewPart m *ᵥ a) = -(a ⬝ᵥ (PDE.skewPart m *ᵥ a)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have : (PDE.skewPart m)ᵀ = -PDE.skewPart m := PDE.matTranspose_skewPart m
    rw [this, neg_mulVec, dotProduct_neg, dotProduct_comm]
  linarith only [h]

/-- Pointwise: `X · A_c X = 2 X₁ · X₂ + |X₁ - Θ|²_s`. -/
theorem blockQuad_eq_two_dot_add (m : PDE.Mat d) (hs : IsUnit (PDE.symmPart m).det)
    (a b : PDE.Vec d) :
    Sum.elim a b ⬝ᵥ (blockMatrix m *ᵥ Sum.elim a b) =
      2 * (a ⬝ᵥ b) + cgSymmNormSq m (a - cgTheta m a b) := by
  unfold cgSymmNormSq cgTheta
  rw [dotProduct_blockMatrix_mulVec]
  set s := PDE.symmPart m with hsdef
  set w : PDE.Vec d := b - PDE.skewPart m *ᵥ a with hw
  set Θ : PDE.Vec d := s⁻¹ *ᵥ w with hΘ
  have hsΘ : s *ᵥ Θ = w := by
    rw [hΘ, mulVec_mulVec, mul_nonsing_inv _ hs, one_mulVec]
  have hsym : sᵀ = s := PDE.matTranspose_symmPart m
  have hΘs : Θ ⬝ᵥ (s *ᵥ a) = a ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, hsΘ, dotProduct_comm]
  have haw : a ⬝ᵥ w = a ⬝ᵥ b := by
    rw [hw, dotProduct_sub, dotProduct_skewPart_self, sub_zero]
  have haΘ : a ⬝ᵥ (s *ᵥ Θ) = a ⬝ᵥ w := by rw [hsΘ]
  have e : (a - Θ) ⬝ᵥ (s *ᵥ (a - Θ)) =
      a ⬝ᵥ (s *ᵥ a) - a ⬝ᵥ (s *ᵥ Θ) - Θ ⬝ᵥ (s *ᵥ a) + Θ ⬝ᵥ (s *ᵥ Θ) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  rw [e, hsΘ, hΘs]
  linarith only [haw]

/-- The doubled field `(p + ∇φ, q + g)` is in `L²` componentwise. -/
theorem memLp_admissible (hUb : Bornology.IsBounded U) (p q : PDE.Vec d) (φ : PDE.H10Function U) {g : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U g) (α : Fin d ⊕ Fin d) :
    MemLp (fun x => Sum.elim (p + φ.toH1Function.grad x) (q + g x) α) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  cases α with
  | inl i => exact (memLp_const (p i)).add (φ.toH1Function.gradMemL2 i)
  | inr i => exact (memLp_const (q i)).add (hg.1 i)

/-- **Energy identity for admissible fields** (`l.cg`(a), integrated form):
`∫_U X · A_c X = 2 |U| p · q + ∫_U |X₁ - Θ|²_{s_c}`. -/
theorem setIntegral_admissible_energy (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (h : EllipticOn U c μ M) (p q : PDE.Vec d) (φ : PDE.H10Function U)
    {g : PDE.Vec d → PDE.Vec d} (hg : IsSolenoidalZero U g) :
    ∫ x in U, Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)) =
      2 * (volume.real U * (p ⬝ᵥ q)) +
        ∫ x in U, cgSymmNormSq (c x) ((p + φ.toH1Function.grad x) -
          cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x)) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  set a : PDE.Vec d → PDE.Vec d := fun x => p + φ.toH1Function.grad x with ha
  set b : PDE.Vec d → PDE.Vec d := fun x => q + g x with hb
  have hmem := memLp_admissible hUb p q φ hg
  have hQ := h.integrable_pairing hmem hmem
  have hab : Integrable (fun x => a x ⬝ᵥ b x) (volume.restrict U) :=
    integrable_finsetSum _ fun i _ =>
      (hmem (Sum.inl i)).integrable_mul (hmem (Sum.inr i))
  have hae : ∀ᵐ x ∂volume.restrict U,
      Sum.elim (a x) (b x) ⬝ᵥ (blockMatrix (c x) *ᵥ Sum.elim (a x) (b x)) =
        2 * (a x ⬝ᵥ b x) + cgSymmNormSq (c x) (a x - cgTheta (c x) (a x) (b x)) := by
    filter_upwards [h.elliptic] with x hx
    exact blockQuad_eq_two_dot_add (c x) (isUnit_det_symmPart h.pos hx) (a x) (b x)
  have hR : Integrable (fun x => cgSymmNormSq (c x) (a x - cgTheta (c x) (a x) (b x)))
      (volume.restrict U) := by
    refine (hQ.sub (hab.const_mul 2)).congr ?_
    filter_upwards [hae] with x hx
    simp only [Pi.sub_apply]
    rw [hx]
    ring
  rw [integral_congr_ae hae, integral_add (hab.const_mul 2) hR, integral_const_mul]
  congr 2
  exact setIntegral_vecDot_admissible hU hUb φ hg p q

end IsotropicDrift.Foundations
