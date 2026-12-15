/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBounds.EnergyIdentity
import PDEFoundation.Sobolev.H1.Pairing

/-!
# The energy estimate `e.upd.trialenergy` for a Dirichlet solution (Section 11)

For a zero-data Dirichlet solution of `-∇·(A∇u + F) = 0` in `B`, with `A` nonnegative on `B` and
`ξ·Aξ ≥ ½|ξ|²` off `U`, and `F = 0` on `U`: `∫_{B∖U}|∇u|² ≤ 4 ∫_{B∖U}|F|²`.
-/

public section

open MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {B U : Set (Vec d)} {A : Vec d → Mat d} {F : Vec d → Vec d}

private theorem vecDot_add_left' (x y z : Vec d) : vecDot (x + y) z = vecDot x z + vecDot y z := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem young_dot (x y : Vec d) :
    |vecDot x y| ≤ vecNormSq x + vecNormSq y / 4 := by
  have h := abs_le_add_halves_of_sq_le_mul (u := vecDot x y) (A := 2 * vecNormSq x)
    (B := vecNormSq y / 2) (by
      have := sq_vecDot_le_vecNormSq_mul_vecNormSq x y
      linarith only [this]) (by have := vecNormSq_nonneg x; positivity)
    (by have := vecNormSq_nonneg y; positivity)
  linarith only [h]

private theorem integrableOn_vecNormSq {S : Set (Vec d)} {G : Vec d → Vec d}
    (hG : VecMemLp 2 S G) : IntegrableOn (fun x => vecNormSq (G x)) S := by
  simp only [vecNormSq_eq_sum_sq]
  exact integrable_finsetSum _ fun i _ => (hG i).integrable_sq

/-- `∫_{B∖U}|∇u|² ≤ 4 ∫_{B∖U}|F|²`. -/
theorem dirichlet_energy_sq_le (hB : IsOpen B) (hU : MeasurableSet U)
    {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hsol : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (hF2 : VecMemLp 2 B F)
    (hnn : ∀ᵐ x ∂volume.restrict B, ∀ ξ, 0 ≤ vecDot ξ (matVecMul (A x) ξ))
    (hhalf : ∀ᵐ x ∂volume.restrict B, x ∉ U → ∀ ξ,
      vecNormSq ξ / 2 ≤ vecDot ξ (matVecMul (A x) ξ))
    (hzero : ∀ᵐ x ∂volume.restrict B, x ∈ U → F x = 0) :
    ∫ x in B \ U, vecNormSq (Du x) ≤ 4 * ∫ x in B \ U, vecNormSq (F x) := by
  have hDu : VecMemLp 2 B Du := hsol.2.2.2.2.1
  obtain ⟨hint, hzeroint⟩ := dirichlet_energy_identity hB hsol
  have hPint : IntegrableOn (fun x => vecDot (F x) (Du x)) B :=
    integrableOn_vecDot_of_memVectorL2On hF2 hDu
  have hsplit : ∀ x, vecDot (matVecMul (A x) (Du x) + F x) (Du x) =
      vecDot (Du x) (matVecMul (A x) (Du x)) + vecDot (F x) (Du x) := fun x => by
    rw [vecDot_add_left', vecDot_comm (matVecMul (A x) (Du x)) (Du x)]
  simp only [hsplit] at hint hzeroint
  have hQint : IntegrableOn (fun x => vecDot (Du x) (matVecMul (A x) (Du x))) B := by
    exact (hint.sub hPint).congr_fun (fun x _ => by simp) hB.measurableSet
  have hQP : ∫ x in B, vecDot (Du x) (matVecMul (A x) (Du x)) =
      -∫ x in B, vecDot (F x) (Du x) := by
    rw [integral_add hQint hPint] at hzeroint
    linarith only [hzeroint]
  have hDsq : IntegrableOn (fun x => vecNormSq (Du x)) B := integrableOn_vecNormSq hDu
  have hFsq : IntegrableOn (fun x => vecNormSq (F x)) B := integrableOn_vecNormSq hF2
  have hsub : B \ U ⊆ B := Set.sdiff_subset
  have hmeas : MeasurableSet (B \ U) := hB.measurableSet.diff hU
  -- the three inequalities
  have h1 : ∫ x in B \ U, vecNormSq (Du x) / 2 ≤
      ∫ x in B \ U, vecDot (Du x) (matVecMul (A x) (Du x)) := by
    refine integral_mono_ae ((hDsq.mono_set hsub).div_const 2) (hQint.mono_set hsub) ?_
    have h := ae_restrict_of_ae_restrict_of_subset hsub hhalf
    filter_upwards [h, ae_restrict_mem hmeas] with x hx hxm
    exact hx hxm.2 (Du x)
  have h2 : ∫ x in B \ U, vecDot (Du x) (matVecMul (A x) (Du x)) ≤
      ∫ x in B, vecDot (Du x) (matVecMul (A x) (Du x)) :=
    setIntegral_mono_set hQint (hnn.mono fun x hx => hx (Du x)) (Filter.Eventually.of_forall hsub)
  have h3 : ∫ x in B, vecDot (F x) (Du x) = ∫ x in B \ U, vecDot (F x) (Du x) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hB.nullMeasurableSet hsub ?_
    filter_upwards [(ae_restrict_iff' hB.measurableSet).mp hzero] with x hx hxd
    have : F x = 0 := hx hxd.1 (by
      by_contra hxU
      exact hxd.2 ⟨hxd.1, hxU⟩)
    simp [this, vecDot]
  have h4 : -∫ x in B \ U, vecDot (F x) (Du x) ≤
      ∫ x in B \ U, (vecNormSq (F x) + vecNormSq (Du x) / 4) := by
    rw [← integral_neg]
    refine integral_mono_ae ((hPint.mono_set hsub).neg) (((hFsq.mono_set hsub).add
      ((hDsq.mono_set hsub).div_const 4))) (Filter.Eventually.of_forall fun x => ?_)
    have := young_dot (F x) (Du x)
    have := neg_le_abs (vecDot (F x) (Du x))
    linarith only [this, ‹|vecDot (F x) (Du x)| ≤ _›]
  rw [integral_div] at h1
  rw [integral_add (hFsq.mono_set hsub) ((hDsq.mono_set hsub).div_const 4), integral_div] at h4
  linarith only [h1, h2, h3, hQP, h4]

private theorem aesm_vecEuclideanNorm {S : Set (Vec d)} {G : Vec d → Vec d}
    (hG : VecMemLp 2 S G) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (G x)) (volume.restrict S) := by
  have h : ∀ i, AEStronglyMeasurable (fun x => G x i) (volume.restrict S) :=
    fun i => (hG i).aestronglyMeasurable
  have hs : AEStronglyMeasurable (fun x => ∑ i, (G x i) ^ 2) (volume.restrict S) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (h i).pow 2
  have := Real.continuous_sqrt.comp_aestronglyMeasurable hs
  simpa only [vecEuclideanNorm, vecNormSq_eq_sum_sq] using this

/-- `‖G‖_{L²(S)}² = ∫_S |G|²`. -/
theorem vecLpNorm_two_sq {S : Set (Vec d)} {G : Vec d → Vec d} (hG : VecMemLp 2 S G) :
    vecLpNorm 2 S G ^ 2 = ENNReal.ofReal (∫ x in S, vecNormSq (G x)) := by
  have hm := aesm_vecEuclideanNorm hG
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hm
  have hint : Integrable (fun x => vecNormSq (G x)) (volume.restrict S) := integrableOn_vecNormSq hG
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => vecNormSq_nonneg _)]
  unfold vecLpNorm
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h ⊢
  rw [← ENNReal.rpow_natCast]
  refine (by simpa using h : _ = _).trans (lintegral_congr fun x => ?_)
  have hn : 0 ≤ vecEuclideanNorm (G x) := Real.sqrt_nonneg _
  rw [Real.enorm_eq_ofReal hn, ← ENNReal.ofReal_pow hn]
  congr 1
  exact Real.sq_sqrt (vecNormSq_nonneg _)

/-- The `L²` form of the energy estimate: `‖X‖_{L²(S)} ≤ 2 ‖Y‖_{L²(S)}` from `∫|X|² ≤ 4 ∫|Y|²`. -/
theorem vecLpNorm_two_le_of_sq {S : Set (Vec d)} {X Y : Vec d → Vec d}
    (hX : VecMemLp 2 S X) (hY : VecMemLp 2 S Y)
    (h : ∫ x in S, vecNormSq (X x) ≤ 4 * ∫ x in S, vecNormSq (Y x)) :
    vecLpNorm 2 S X ≤ 2 * vecLpNorm 2 S Y := by
  have h1 : vecLpNorm 2 S X ^ 2 ≤ (2 * vecLpNorm 2 S Y) ^ 2 := by
    rw [mul_pow, vecLpNorm_two_sq hX, vecLpNorm_two_sq hY,
      show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h
  by_contra hlt
  exact absurd h1 (not_le.mpr (ENNReal.pow_lt_pow_left (by norm_num) (not_le.mp hlt)))
