/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.ExistsUnique
public import Homogenization.Book.Ch02.Block
public import Homogenization.Book.Ch02.DoubledResponse
public import Homogenization.Ambient.BlockMatrix
import Homogenization.Book.Ch02.Theorems.DoubledMu

/-!
# Comparison with CoarseGraining's coarse block matrix

On a nonempty bounded open convex set (`Homogenization.Book.Ch02.Domain`) the matrix
characterised by `IsCoarseGrained` is the library's
`Homogenization.Book.Ch02.coarseBlockMatrix`, read as a matrix indexed by
`Fin d ⊕ Fin d` through `Homogenization.toFullBlockMat`.
-/

public section

open MeasureTheory Matrix
open Homogenization.Book.Ch02

namespace IsotropicDrift.Foundations

variable {d : ℕ}

private def toLibH1 {U : Set (PDE.Vec d)} (u : PDE.H1Function U) :
    Homogenization.H1Function U where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2
  gradMemL2 := u.gradMemL2
  hasWeakGradient := u.hasWeakGradient

private def ofLibH1 {U : Set (PDE.Vec d)} (u : Homogenization.H1Function U) :
    PDE.H1Function U where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2
  gradMemL2 := u.gradMemL2
  hasWeakGradient := u.hasWeakGradient

private def toLibH10 {U : Set (PDE.Vec d)} (u : PDE.H10Function U) :
    Homogenization.H10Function U where
  toH1Function := toLibH1 u.toH1Function
  approx := u.approx
  approx_smooth := u.approx_smooth
  approx_hasCompactSupport := u.approx_hasCompactSupport
  approx_support_subset := u.approx_support_subset
  tendsto_approx := u.tendsto_approx
  tendsto_approx_grad := u.tendsto_approx_grad

private def ofLibH10 {U : Set (PDE.Vec d)} (u : Homogenization.H10Function U) :
    PDE.H10Function U where
  toH1Function := ofLibH1 u.toH1Function
  approx := u.approx
  approx_smooth := u.approx_smooth
  approx_hasCompactSupport := u.approx_hasCompactSupport
  approx_support_subset := u.approx_support_subset
  tendsto_approx := u.tendsto_approx
  tendsto_approx_grad := u.tendsto_approx_grad

/-- The pointwise block matrix agrees with the library's block matrix field. -/
theorem toFullBlockMat_blockMatrixField {U : Domain d} (a : CoeffOn U) (x : PDE.Vec d) :
    Homogenization.toFullBlockMat (blockMatrixField a x) = blockMatrix (a.toCoeffField x) := by
  ext α β
  cases α <;> cases β <;> rfl

private theorem blockEnergyDensityAt_eq {U : Domain d} (a : CoeffOn U) (x y z : PDE.Vec d) :
    blockEnergyDensityAt a (y, z) x =
      (1 / 2 : ℝ) *
        (Sum.elim y z ⬝ᵥ (blockMatrix (a.toCoeffField x) *ᵥ Sum.elim y z)) := by
  have h : Homogenization.toFullBlockVec (y, z) = Sum.elim y z := by
    funext α
    cases α <;> rfl
  unfold blockEnergyDensityAt
  rw [← Homogenization.dotProduct_toFullBlockVec,
    Homogenization.toFullBlockVec_blockMatVecMul, toFullBlockMat_blockMatrixField, h]

private theorem doubledMuValue_eq_setAverage {U : Domain d} (a : CoeffOn U)
    (X : DoubledField d) (φ : PDE.H10Function U.carrier) (p q : PDE.Vec d)
    (g : PDE.Vec d → PDE.Vec d)
    (hpot : X.potential =ᵐ[volume.restrict U.carrier] fun x => p + φ.toH1Function.grad x)
    (hflux : X.flux =ᵐ[volume.restrict U.carrier] fun x => q + g x) :
    doubledMuValue U a X =
      ⨍ x in U.carrier, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (a.toCoeffField x) *ᵥ
            Sum.elim (p + φ.toH1Function.grad x) (q + g x))) := by
  rw [setAverage_eq, smul_eq_mul]
  change (volume.real U.carrier)⁻¹ * ∫ x in U.carrier, blockEnergyDensityAt a (X.eval x) x = _
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hpot, hflux] with x h1 h2
  rw [show X.eval x = (p + φ.toH1Function.grad x, q + g x) from Prod.ext h1 h2,
    blockEnergyDensityAt_eq]

/-- The two variational problems have the same set of energies. -/
theorem cgEnergies_eq_doubledMuValueSet {U : Domain d} (a : CoeffOn U) (p q : PDE.Vec d) :
    cgEnergies U.carrier a.toCoeffField p q = doubledMuValueSet U a (p, q) := by
  ext e
  constructor
  · rintro ⟨φ, g, hg, rfl⟩
    set X : DoubledField d :=
      { potential := fun x => p + φ.toH1Function.grad x
        flux := fun x => q + g x } with hX
    refine ⟨X, ⟨?_, ?_⟩, ?_⟩
    · have hsub : (fun x => X.potential x - p) = φ.toH1Function.grad := by
        funext x
        simp [hX]
      change Homogenization.Book.Ch01.PotentialZeroTraceFieldOn U.carrier
        (fun x => X.potential x - p)
      rw [hsub]
      exact ⟨MemLp.of_eval fun i => φ.toH1Function.gradMemL2 i, toLibH10 φ,
        Filter.EventuallyEq.rfl⟩
    · have hsub : (fun x => X.flux x - q) = g := by
        funext x
        simp [hX]
      change Homogenization.Book.Ch01.SolenoidalZeroNormalTraceFieldOn U.carrier
        (fun x => X.flux x - q)
      rw [hsub]
      exact ⟨MemLp.of_eval hg.1, fun ψ => hg.2 (ofLibH1 ψ)⟩
    · exact (doubledMuValue_eq_setAverage a X φ p q g Filter.EventuallyEq.rfl
        Filter.EventuallyEq.rfl).symm
  · rintro ⟨X, ⟨⟨_, u, hu⟩, hflux⟩, rfl⟩
    refine ⟨ofLibH10 u, fun x => X.flux x - q,
      ⟨fun i => hflux.1.eval i, fun ψ => hflux.2 (toLibH1 ψ)⟩, ?_⟩
    refine doubledMuValue_eq_setAverage a X (ofLibH10 u) p q _ ?_ ?_
    · filter_upwards [hu] with x hx
      change X.potential x = p + u.toH1Function.grad x
      rw [← hx]
      exact (add_sub_cancel p (X.potential x)).symm
    · exact Filter.Eventually.of_forall fun x => (add_sub_cancel q (X.flux x)).symm

/-- The library's coarse block matrix satisfies the variational characterisation. -/
theorem isCoarseGrained_coarseBlockMatrix (U : Domain d) (a : CoeffOn U) :
    IsCoarseGrained U.carrier a.toCoeffField
      (Homogenization.toFullBlockMat (coarseBlockMatrix U a)) := by
  refine ⟨?_, fun p q => ?_⟩
  · refine Matrix.IsSymm.ext fun α β => ?_
    have h := isSymmetricBlockMat_coarseBlockMatrix U a β α
    cases α <;> cases β <;> exact h
  have hq : (1 / 2 : ℝ) * (Sum.elim p q ⬝ᵥ
        (Homogenization.toFullBlockMat (coarseBlockMatrix U a) *ᵥ Sum.elim p q)) =
      doubledMu U a (p, q) := by
    have h : Homogenization.toFullBlockVec (p, q) = Sum.elim p q := by
      funext α
      cases α <;> rfl
    rw [(doubledMuTheory U a).mu_quadratic, ← Homogenization.dotProduct_toFullBlockVec,
      Homogenization.toFullBlockVec_blockMatVecMul, h]
  rw [hq, cgEnergies_eq_doubledMuValueSet]
  obtain ⟨X, hX⟩ := (doubledMuTheory U a).minimizer_exists (p, q)
  rw [← hX.doubledMuValue_eq_doubledMu]
  refine ⟨⟨X, hX.1, rfl⟩, ?_⟩
  rintro m ⟨Y, hY, rfl⟩
  exact hX.2 Y hY

/-- **Comparison theorem.**  On a nonempty bounded open convex set, the coarse-grained
matrix is the library's `coarseBlockMatrix`. -/
theorem coarseGrained_eq_coarseBlockMatrix {U : Domain d} {a : CoeffOn U}
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hA : IsCoarseGrained U.carrier a.toCoeffField A) :
    A = Homogenization.toFullBlockMat (coarseBlockMatrix U a) :=
  hA.unique (isCoarseGrained_coarseBlockMatrix U a)

/-- A bounded measurable elliptic field on a convex domain is a library coefficient field. -/
theorem exists_coeffOn_of_ellipticOn {U : Domain d} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}
    (h : EllipticOn U.carrier c μ M) : ∃ a : CoeffOn U, a.toCoeffField = c := by
  have hμ := h.pos
  refine ⟨{
    toCoeffField := c
    lam := μ
    Lam := max μ (M ^ 2 / μ)
    lam_pos := hμ
    lam_le_Lam := le_max_left _ _
    aeStronglyMeasurable := fun i j => ?_
    aeElliptic := ?_ }, rfl⟩
  · have hij : AEStronglyMeasurable (fun x => c x i j) (volume.restrict U.carrier) :=
      (continuous_id.matrix_elem i j).comp_aestronglyMeasurable h.aestronglyMeasurable
    refine hij.congr ?_
    filter_upwards [ae_restrict_mem U.measurableSet] with x hx
    rw [Homogenization.restrictCoeffField_apply_of_mem hx]
  · change ∀ᵐ x ∂volume.restrict U.carrier, _
    filter_upwards [h.bound, h.elliptic] with x hb he
    have hquad : ∀ ξ : PDE.Vec d,
        ξ ⬝ᵥ (PDE.symmPart (c x) *ᵥ ξ) = ξ ⬝ᵥ (c x *ᵥ ξ) := by
      intro ξ
      have hs : PDE.symmPart (c x) = (1 / 2 : ℝ) • (c x + (c x)ᵀ) :=
        PDE.symmPart_eq_smul_add_transpose (c x)
      have ht : ξ ⬝ᵥ ((c x)ᵀ *ᵥ ξ) = ξ ⬝ᵥ (c x *ᵥ ξ) := by
        rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
      rw [hs, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, ht, smul_eq_mul]
      ring
    have hlow : ∀ ξ : PDE.Vec d, μ * PDE.vecNormSq ξ ≤ ξ ⬝ᵥ (c x *ᵥ ξ) := fun ξ =>
      (he ξ).trans_eq (hquad ξ)
    have hdet : IsUnit (c x).det := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      obtain ⟨v, hv, hcv⟩ := exists_mulVec_eq_zero_iff.2 h0
      have h' := hlow v
      rw [hcv, dotProduct_zero] at h'
      exact hv (PDE.vecNormSq_eq_zero
        (le_antisymm (nonpos_of_mul_nonpos_right h' hμ) (PDE.vecNormSq_nonneg v)))
    refine ⟨hμ, le_max_left _ _, hlow, fun ξ => ?_⟩
    set η : PDE.Vec d := (c x)⁻¹ *ᵥ ξ with hη
    have hcη : c x *ᵥ η = ξ := by
      rw [hη, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    have hsq : PDE.vecNormSq ξ ≤ M ^ 2 * PDE.vecNormSq η := by
      have h1 : PDE.vecEuclideanNorm ξ ≤ M * PDE.vecEuclideanNorm η := by
        have := hb η
        rwa [show PDE.matVecMul (c x) η = ξ from hcη] at this
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [mul_pow, PDE.vecEuclideanNorm,
        Real.sq_sqrt (PDE.vecNormSq_nonneg _),
        Real.sq_sqrt (PDE.vecNormSq_nonneg _)] at h2
    have hL : 0 < max μ (M ^ 2 / μ) := lt_of_lt_of_le hμ (le_max_left _ _)
    have hη2 : μ * PDE.vecNormSq η ≤ ξ ⬝ᵥ η := by
      have := hlow η
      rwa [hcη, dotProduct_comm] at this
    change (max μ (M ^ 2 / μ))⁻¹ * PDE.vecNormSq ξ ≤ ξ ⬝ᵥ η
    rw [inv_mul_le_iff₀ hL]
    calc PDE.vecNormSq ξ ≤ M ^ 2 * PDE.vecNormSq η := hsq
      _ = M ^ 2 / μ * (μ * PDE.vecNormSq η) := by field_simp
      _ ≤ max μ (M ^ 2 / μ) * (ξ ⬝ᵥ η) :=
        mul_le_mul (le_max_right _ _) hη2
          (mul_nonneg hμ.le (PDE.vecNormSq_nonneg _)) hL.le

end IsotropicDrift.Foundations
