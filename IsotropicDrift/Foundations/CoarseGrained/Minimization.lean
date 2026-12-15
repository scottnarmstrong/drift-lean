/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Data.Matrix.Mul

/-!
# Minimisation of a coercive quadratic form over a closed subspace
-/

public section

namespace IsotropicDrift.Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a coercive form `B` and a closed subspace `W`, every `X₀` has a correction `w ∈ W`
such that `X₀ + w` is `B`-orthogonal to `W`. -/
theorem exists_mem_forall_form_add_eq_zero (B : H →L[ℝ] H →L[ℝ] ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hB : ∀ X, κ * ‖X‖ ^ 2 ≤ B X X) (W : Submodule ℝ H) (hW : IsClosed (W : Set H))
    (X₀ : H) : ∃ w ∈ W, ∀ v ∈ W, B (X₀ + w) v = 0 := by
  have : CompleteSpace W := hW.completeSpace_coe
  set BW : W →L[ℝ] W →L[ℝ] ℝ := B.bilinearComp W.subtypeL W.subtypeL with hBW
  have hco : IsCoercive BW := by
    refine ⟨κ, hκ, fun u => ?_⟩
    have h := hB (u : H)
    rw [mul_assoc, ← pow_two]
    exact h
  set r : W := (InnerProductSpace.toDual ℝ W).symm ((B X₀).comp W.subtypeL) with hr
  set w : W := hco.continuousLinearEquivOfBilin.symm (-r) with hw
  refine ⟨w, w.2, fun v hv => ?_⟩
  have h1 : BW w ⟨v, hv⟩ = inner ℝ (-r) (⟨v, hv⟩ : W) := by
    rw [← hco.continuousLinearEquivOfBilin_apply, hw, ContinuousLinearEquiv.apply_symm_apply]
  have h2 : inner ℝ r (⟨v, hv⟩ : W) = B X₀ v := by
    rw [hr, InnerProductSpace.toDual_symm_apply]
    rfl
  have h3 : B w v = -B X₀ v := by
    rw [inner_neg_left, h2] at h1
    exact h1
  rw [map_add, add_apply, h3, add_neg_cancel]

omit [CompleteSpace H] in
/-- A point which is `B`-orthogonal to `W` minimises the quadratic form on its affine
translate of `W`. -/
theorem form_self_le_of_orthogonal (B : H →L[ℝ] H →L[ℝ] ℝ) (hsymm : ∀ X Y, B X Y = B Y X)
    (hpos : ∀ X, 0 ≤ B X X) {W : Submodule ℝ H} {X Y : H} (horth : ∀ v ∈ W, B X v = 0)
    (hY : Y - X ∈ W) : B X X ≤ B Y Y := by
  have hYX : Y = X + (Y - X) := by abel
  have h0 : B X (Y - X) = 0 := horth _ hY
  have h : B Y Y = B X X + B (Y - X) (Y - X) := by
    conv_lhs => rw [hYX]
    rw [map_add, map_add, add_apply, add_apply, hsymm (Y - X) X, h0]
    ring
  rw [h]
  exact le_add_of_nonneg_right (hpos _)

variable {ι : Type*} [Fintype ι]

omit [CompleteSpace H] in
/-- The quadratic form of the Gram matrix of a finite family. -/
theorem dotProduct_gram_mulVec (B : H →L[ℝ] H →L[ℝ] ℝ) (Z : ι → H) (k : ℝ) (P : ι → ℝ) :
    P ⬝ᵥ (Matrix.mulVec (Matrix.of fun α β => k * B (Z α) (Z β)) P) =
      k * B (∑ β, P β • Z β) (∑ β, P β • Z β) := by
  have h : B (∑ β, P β • Z β) (∑ β, P β • Z β) =
      ∑ α, ∑ β, P α * (P β * B (Z α) (Z β)) := by
    rw [map_sum B, sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul B, smul_apply, map_sum (B (Z α)), smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul (B (Z α)), smul_eq_mul]
  rw [h]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  ring

/-- Minimisers over the affine translates `∑ β, P β • E β + W` of a closed subspace can be
chosen linearly in `P`. -/
theorem exists_linear_minimizer (B : H →L[ℝ] H →L[ℝ] ℝ) (hsymm : ∀ X Y, B X Y = B Y X)
    {κ : ℝ} (hκ : 0 < κ) (hB : ∀ X, κ * ‖X‖ ^ 2 ≤ B X X) (W : Submodule ℝ H)
    (hW : IsClosed (W : Set H)) (E : ι → H) :
    ∃ Z : ι → H, ∀ P : ι → ℝ,
      (∑ β, P β • Z β) - (∑ β, P β • E β) ∈ W ∧
        ∀ Y : H, Y - (∑ β, P β • E β) ∈ W →
          B (∑ β, P β • Z β) (∑ β, P β • Z β) ≤ B Y Y := by
  have hw : ∀ β, ∃ w ∈ W, ∀ v ∈ W, B (E β + w) v = 0 := fun β =>
    exists_mem_forall_form_add_eq_zero B hκ hB W hW (E β)
  choose w hwW horth using hw
  refine ⟨fun β => E β + w β, fun P => ?_⟩
  have hsub : (∑ β, P β • (E β + w β)) - (∑ β, P β • E β) = ∑ β, P β • w β := by
    simp only [smul_add, Finset.sum_add_distrib, add_sub_cancel_left]
  have hmem : (∑ β, P β • (E β + w β)) - (∑ β, P β • E β) ∈ W := by
    rw [hsub]
    exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (hwW β)
  refine ⟨hmem, fun Y hY => ?_⟩
  have hpos : ∀ X, 0 ≤ B X X := fun X =>
    le_trans (mul_nonneg hκ.le (sq_nonneg _)) (hB X)
  have hX : ∀ v ∈ W, B (∑ β, P β • (E β + w β)) v = 0 := by
    intro v hv
    rw [map_sum B, sum_apply]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [map_smul B, smul_apply, horth β v hv, smul_zero]
  refine form_self_le_of_orthogonal B hsymm hpos hX ?_
  have h := Submodule.sub_mem W hY hmem
  rwa [sub_sub_sub_cancel_right] at h

end IsotropicDrift.Foundations
