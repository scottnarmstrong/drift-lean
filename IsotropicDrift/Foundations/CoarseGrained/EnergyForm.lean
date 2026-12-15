/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.L2Spaces
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Holder
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrained.H10Linear

/-!
# The energy form on the doubled `L²` space

The symmetric bilinear form `(X, Y) ↦ ∫_U X · A_c Y` on the product of `2d` copies of
`L²(U)`, its coercivity, and the integrability of the energy density.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}

/-- The Hilbert space `L²(U)^{2d}`. -/
noncomputable abbrev DoubledL2 (U : Set (PDE.Vec d)) :=
  PiLp 2 (fun _ : Fin d ⊕ Fin d => ScalarL2 U)

/-- Measurability, boundedness and ellipticity of a coefficient field on `U`. -/
structure EllipticOn (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d) (μ M : ℝ) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable c (volume.restrict U)
  pos : 0 < μ
  bound : ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
    PDE.vecEuclideanNorm (PDE.matVecMul (c x) ξ) ≤ M * PDE.vecEuclideanNorm ξ
  elliptic : ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
    μ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (c x)) ξ)

namespace EllipticOn

variable {μ M : ℝ}

theorem memLp_blockMatrix (h : EllipticOn U c μ M) (α β : Fin d ⊕ Fin d) :
    MemLp (fun x => blockMatrix (c x) α β) ∞ (volume.restrict U) := by
  refine memLp_top_of_bound (aestronglyMeasurable_blockMatrix h.aestronglyMeasurable α β)
    ((1 + (d : ℝ) ^ 2 * M ^ 2) * (1 + 2 / μ)) ?_
  filter_upwards [h.bound, h.elliptic] with x hb he
  rw [Real.norm_eq_abs]
  exact abs_blockMatrix_apply_le h.pos (abs_apply_le_of_norm_matVecMul_le hb) he α β

/-- The energy density of two square integrable doubled fields is integrable. -/
theorem integrable_pairing (h : EllipticOn U c μ M)
    {Y Z : PDE.Vec d → Fin d ⊕ Fin d → ℝ}
    (hY : ∀ α, MemLp (fun x => Y x α) 2 (volume.restrict U))
    (hZ : ∀ α, MemLp (fun x => Z x α) 2 (volume.restrict U)) :
    Integrable (fun x => Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x)) (volume.restrict U) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => ?_
  have hm : MemLp (fun x => blockMatrix (c x) α β * Z x β) 2 (volume.restrict U) :=
    (h.memLp_blockMatrix α β).mul (hZ β)
  exact (hY α).integrable_mul hm

private noncomputable def mulL2 (h : EllipticOn U c μ M) (α β : Fin d ⊕ Fin d) :
    ScalarL2 U →L[ℝ] ScalarL2 U :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict U) ∞ 2 2
    ((h.memLp_blockMatrix α β).toLp _)

private theorem coeFn_mulL2 (h : EllipticOn U c μ M) (α β : Fin d ⊕ Fin d) (f : ScalarL2 U) :
    (h.mulL2 α β f : PDE.Vec d → ℝ) =ᵐ[volume.restrict U]
      fun x => blockMatrix (c x) α β * f x := by
  have h1 := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    ((h.memLp_blockMatrix α β).toLp _) f
  filter_upwards [h1, (h.memLp_blockMatrix α β).coeFn_toLp] with x e1 e2
  refine Eq.trans e1 ?_
  rw [e2]
  rfl

/-- The energy form `(X, Y) ↦ ∫_U Y · A_c X`. -/
noncomputable def form (h : EllipticOn U c μ M) :
    DoubledL2 U →L[ℝ] DoubledL2 U →L[ℝ] ℝ :=
  ∑ α, ∑ β, (innerSL ℝ).bilinearComp
    ((h.mulL2 α β).comp (PiLp.proj 2 (fun _ : Fin d ⊕ Fin d => ScalarL2 U) β))
    (PiLp.proj 2 (fun _ : Fin d ⊕ Fin d => ScalarL2 U) α)

/-- The energy form computed on arbitrary representatives. -/
theorem form_apply (h : EllipticOn U c μ M) {X Y : DoubledL2 U}
    {Z W : PDE.Vec d → Fin d ⊕ Fin d → ℝ}
    (hZ : ∀ α, (fun x => Z x α) =ᵐ[volume.restrict U] (X α : PDE.Vec d → ℝ))
    (hW : ∀ α, (fun x => W x α) =ᵐ[volume.restrict U] (Y α : PDE.Vec d → ℝ)) :
    h.form X Y = ∫ x in U, W x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x) := by
  have hZm : ∀ α, MemLp (fun x => Z x α) 2 (volume.restrict U) := fun α =>
    (Lp.memLp (X α)).ae_eq (hZ α).symm
  have hWm : ∀ α, MemLp (fun x => W x α) 2 (volume.restrict U) := fun α =>
    (Lp.memLp (Y α)).ae_eq (hW α).symm
  have hterm : ∀ α β, Integrable
      (fun x => W x α * (blockMatrix (c x) α β * Z x β)) (volume.restrict U) := by
    intro α β
    have hm : MemLp (fun x => blockMatrix (c x) α β * Z x β) 2 (volume.restrict U) :=
      (h.memLp_blockMatrix α β).mul (hZm β)
    exact (hWm α).integrable_mul hm
  have hsum : ∫ x in U, W x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x) =
      ∑ α, ∑ β, ∫ x in U, W x α * (blockMatrix (c x) α β * Z x β) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hterm α β]
    exact Finset.sum_congr rfl fun α _ => integral_finsetSum _ fun β _ => hterm α β
  rw [hsum]
  simp only [form, _root_.sum_apply]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  change inner ℝ (h.mulL2 α β (X β)) (Y α) = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_mulL2 α β (X β), hZ β, hW α] with x e1 e2 e3
  rw [e1, e2, e3]
  simp [mul_comm]

private theorem form_apply_coeFn (h : EllipticOn U c μ M) (X Y : DoubledL2 U) :
    h.form X Y = ∫ x in U, (fun α => (Y α : PDE.Vec d → ℝ) x) ⬝ᵥ
      (blockMatrix (c x) *ᵥ fun α => (X α : PDE.Vec d → ℝ) x) :=
  h.form_apply (fun _ => Filter.EventuallyEq.rfl) (fun _ => Filter.EventuallyEq.rfl)

theorem form_comm (h : EllipticOn U c μ M) (X Y : DoubledL2 U) :
    h.form X Y = h.form Y X := by
  rw [form_apply_coeFn, form_apply_coeFn]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_blockMatrix (c x)).eq, dotProduct_comm]

/-- The energy form is coercive. -/
theorem form_coercive (h : EllipticOn U c μ M) (X : DoubledL2 U) :
    μ / (1 + 2 * (d : ℝ) ^ 2 * M ^ 2) * ‖X‖ ^ 2 ≤ h.form X X := by
  set κ : ℝ := μ / (1 + 2 * (d : ℝ) ^ 2 * M ^ 2) with hκ
  have hsq : ∀ α, Integrable (fun x => (X α : PDE.Vec d → ℝ) x ^ 2) (volume.restrict U) :=
    fun α => (Lp.memLp (X α)).integrable_sq
  have hnorm : ‖X‖ ^ 2 = ∫ x in U, ∑ α, (X α : PDE.Vec d → ℝ) x ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, integral_finsetSum _ fun α _ => hsq α]
    refine Finset.sum_congr rfl fun α _ => ?_
    have := norm_toLp_sq (Lp.memLp (X α))
    rwa [Lp.toLp_coeFn] at this
  rw [hnorm, form_apply_coeFn, ← integral_const_mul]
  refine integral_mono_ae ((integrable_finsetSum _ fun α _ => hsq α).const_mul κ)
    (h.integrable_pairing (fun α => Lp.memLp (X α)) (fun α => Lp.memLp (X α))) ?_
  filter_upwards [h.bound, h.elliptic] with x hb he
  exact blockMatrix_coercive h.pos (abs_apply_le_of_norm_matVecMul_le hb) he _

theorem coercivity_pos (h : EllipticOn U c μ M) :
    0 < μ / (1 + 2 * (d : ℝ) ^ 2 * M ^ 2) :=
  div_pos h.pos (by positivity)

end EllipticOn

end IsotropicDrift.Foundations
