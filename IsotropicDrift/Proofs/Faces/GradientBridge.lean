/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import PDEFoundation.Ambient.EllipticNormalization
public import PDEFoundation.Measure.NormalizedLp
public import IsotropicDrift.Proofs.FixedObstacle.RetainedLabels
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Entrance
import PDEFoundation.Sobolev.H1.MeanEnergyOperator
import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Sobolev.H1.Pairing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The Section 8 standing assumptions and the ball-estimate interfaces -/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem radius_tail_threshold {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α)
    {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      Summable (fun j => S.r j ^ (-s)) ∧ ∑' j, S.r j ^ (-s) ≤ v := by
  let b := (3 : ℝ) ^ (-s)
  have hb : b < 1 := by
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hs)
  have hb₀ : 0 ≤ b := Real.rpow_nonneg (by norm_num) _
  have hlim : Tendsto (fun n : ℕ => b ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_le_nhds (mul_pos hv (sub_pos.mpr hb))))
  refine ⟨N, fun S hS => ?_⟩
  have hτ := hierarchy_tau_pos (K := K) hα
  obtain ⟨hsum, hsum_le⟩ := Scales.summable_radius_rpow_neg (m₀ := S.mBase) hτ S.one_le_mBase hs
  have hbase : (3 : ℝ) ^ (-(S.mBase : ℝ) * s) ≤ v * (1 - b) := by
    simpa only [b, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      neg_mul, mul_comm (S.mBase : ℝ)] using hN S.mBase hS
  have hsum' : Summable (fun j => S.r j ^ (-s)) := by
    simpa only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent, Scales.radius] using
      (summable_nat_add_iff 2).mpr hsum
  refine ⟨hsum', ?_⟩
  refine (hsum'.tsum_le_tsum (fun j => ?_) hsum).trans
    (hsum_le.trans ((div_le_iff₀ (sub_pos.mpr hb)).mpr hbase))
  apply Real.rpow_le_rpow_of_nonpos (by unfold Scales.radius; positivity) _ (neg_nonpos.mpr hs.le)
  unfold Scales.radius
  simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
  exact pow_le_pow_right₀ (by norm_num)
    ((Scales.exponent_strictMono hτ S.one_le_mBase).monotone (Nat.le_add_right _ _))

/-- The hierarchy-scale prefix supplies Section 8 standing assumptions. -/
theorem face_kit_standing (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ), κ.Standing ⟨K, E, α, S, η, Λ⟩ := by
  have hc : ForHierarchyScales d fun K _ _ => K.cEff ≤ κ.cStar := by
    unfold ForHierarchyScales EventuallyDim EventuallyScales
    apply Eventually.of_forall
    intro γA
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds κ.cStar_pos)] with
      cEff hc
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ K _ hC _ _ _ _ _ _ _ _ _ _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => hC ▸ hc
  have hg := holeScale_small (d := d) κ.gStar_pos
  let D := 2 * cRad d * cAttach d
  have hD : 0 < D := by unfold D cRad cAttach mAttach; positivity
  have hs : ForHierarchyScales d fun K α S =>
      κ.RStar ≤ K.rSep / D - 1 ∧
      Summable (fun j => S.r j ^ (-((d : ℝ) * K.tau α / 8))) ∧
      (∑' j, S.r j ^ (-((d : ℝ) * K.tau α / 8))) ≤ κ.vStar ∧
      κ.mThr K α ≤ S.mBase := by
    apply forHierarchyScales_of_threshold ((κ.RStar + 1) * D)
    intro K hR α hα _
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hτ := hierarchy_tau_pos (K := K) hα
    obtain ⟨N, hN⟩ := radius_tail_threshold (K := K) hα
      (s := (d : ℝ) * K.tau α / 8) (by positivity) κ.vStar_pos
    refine ⟨max N (κ.mThr K α), fun S hS => ?_⟩
    obtain ⟨hsum, hv⟩ := hN S ((le_max_left _ _).trans hS)
    exact ⟨le_sub_iff_add_le.mpr ((le_div_iff₀ hD).mpr hR), hsum, hv,
      (le_max_right _ _).trans hS⟩
  exact (hc.and (hg.and hs)).mono fun _ _ _ ⟨hc, hg, hR, hsum, hv, hm⟩ _ _ _ =>
    ⟨hd, hc, hR, hg.1.le, hsum, hv, hm⟩

/-- The coefficient flux and the forcing lie in `L²`, so smooth tests extend to
all zero-boundary Sobolev tests. -/
theorem face_h10_of_weakTest {O K : Set (Vec d)} {ε : ℝ} {a : Vec d → Mat d}
    (ha : IsNearIdentityOff ε O K a) (u : H1Function O) {F : Vec d → Vec d}
    (hF : VecMemLp 2 O F)
    (h : ∀ ψ : WeakTestFunction O, ∫ x in O, vecDot (a x *ᵥ u.grad x + F x) (ψ.grad x) = 0)
    (φ : H10Function O) :
    ∫ x in O, vecDot (a x *ᵥ u.grad x + F x) (φ.grad x) = 0 := by
  obtain ⟨M, hM⟩ := ha.2.1
  have hb : ∀ᵐ x ∂volumeOn O, ∀ ξ, vecEuclideanNorm (matVecMul (a x) ξ) ≤
      max 0 M * vecEuclideanNorm ξ :=
    hM.mono fun _ hx ξ => (hx ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (vecEuclideanNorm_nonneg _))
  have hflux : MemVectorL2On O (fun x => a x *ᵥ u.grad x) :=
    memVectorL2On_matVecMul_of_ae_operator_bound u.gradMemL2
      (fun i j => (continuous_id.matrix_elem i j).comp_aestronglyMeasurable ha.1)
      (le_max_left _ _) hb
  have hsum : MemVectorL2On O (fun x => a x *ᵥ u.grad x + F x) :=
    fun i => (hflux i).add (hF i)
  have hlim := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm hsum
    (fun n => (φ.toWeakTestFunction n).grad_memVectorL2On) φ.gradMemL2 φ.tendsto_approx_grad
  have hconst : (fun n => ∫ x in O, vecDot (a x *ᵥ u.grad x + F x) ((φ.toWeakTestFunction n).grad x)) =
      (fun _ : ℕ => 0) := funext fun n => h (φ.toWeakTestFunction n)
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The two formulas for the normalized forcing size agree almost everywhere. -/
theorem face_sourceSize_eq_normalizer {O K : Set (Vec d)} {ε : ℝ}
    {a : Vec d → Mat d} (ha : IsNearIdentityOff ε O K a) (F : Vec d → Vec d) :
    sourceSize a F =ᵐ[volumeOn O]
      fun x => vecEuclideanNorm (matVecMul (ellipticNormalizer (a x)) (F x)) := by
  obtain ⟨c, hc, hco⟩ := ha.2.2.1
  filter_upwards [hco] with x hx
  let S := symmPart (a x)
  let T := ellipticNormalizer (a x)
  have hS : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (matTranspose_symmPart _) ?_
    intro ξ hξ
    have hξ' : 0 < vecNormSq ξ := lt_of_le_of_ne (vecNormSq_nonneg _) (by
      intro he
      exact hξ (vecNormSq_eq_zero he.symm))
    exact (mul_pos hc hξ').trans_le (hx ξ)
  have hT : T.transpose = T := ellipticNormalizer_transpose hS
  have hinv : S⁻¹ = T.transpose * T := by
    rw [show S = T⁻¹ * T⁻¹ᵀ from (nonsingInv_ellipticNormalizer_mul_transpose hS).symm]
    apply Matrix.inv_eq_left_inv
    have hunit := (Matrix.isUnit_iff_isUnit_det T).mp (ellipticNormalizer_isUnit hS)
    change T.transpose * T * (T⁻¹ * T⁻¹ᵀ) = 1
    rw [hT, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hunit,
      Matrix.transpose_nonsing_inv, hT, Matrix.mul_nonsing_inv _ hunit]
  unfold sourceSize vecEuclideanNorm
  congr 1
  change F x ⬝ᵥ (S⁻¹ *ᵥ F x) = (T *ᵥ F x) ⬝ᵥ (T *ᵥ F x)
  rw [hinv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

end IsotropicDrift.Construction

end
