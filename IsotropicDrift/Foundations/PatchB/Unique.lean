/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchB.UniqueCore
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.Enlargements
import IsotropicDrift.Foundations.PatchCore.ExteriorFloor
import IsotropicDrift.Foundations.PatchCore.ExteriorObstacle
import IsotropicDrift.Foundations.PatchCore.Sobolev
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Measure.BallVolume

/-!
# Uniqueness of the unit-trace solution `u` (Section 11)
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchB

open Construction PDE

variable {d : ℕ}

private theorem ball_bounded (x : Vec d) (r : ℝ) : Bornology.IsBounded (eBall x r) :=
  Metric.isBounded_ball.subset (fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt (show vecEuclideanNorm (y - x) < r from hy))

private theorem volume_half {x : Vec d} {R : ℝ} (hd : 3 ≤ d) (hR : 0 < R)
    {D : Set (Vec d)} (hD : D ⊆ eBall x (1.01 * R)) :
    (volume D).toReal ^ (1 / (2 * (d : ℝ))) ≤
      ((volume (euclideanBall (0 : Vec d) 1)).toReal ^ (1 / (2 * (d : ℝ))) *
        (1.01 : ℝ) ^ (1 / 2 : ℝ)) * R ^ (1 / 2 : ℝ) := by
  have ht : 0 < 1.01 * R := mul_pos (by norm_num) hR
  have hball : eBall x (1.01 * R) = euclideanBall x (1.01 * R) :=
    Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt ht).symm
  have hv := ENNReal.toReal_mono (volume_euclideanBall_ne_top _ ht.le)
    (measure_mono (hD.trans hball.subset))
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  calc
    _ ≤ (volume (euclideanBall x (1.01 * R))).toReal ^ (1 / (2 * (d : ℝ))) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hv (by positivity)
    _ = _ := by
      rw [volume_euclideanBall_toReal_eq_unit_mul_of_pos x ht,
        Real.mul_rpow (pow_nonneg ht.le _) ENNReal.toReal_nonneg,
        ← Real.rpow_natCast (1.01 * R) d,
        ← Real.rpow_mul ht.le, show (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 by
          field_simp, Real.mul_rpow (by norm_num) hR.le, mul_comm, mul_assoc]

/-- The smallness condition of `unique_of_energy` from `κ_D < 1/2` and `C_d ≥ Λ V C₀`. -/
private theorem small_real {Λ V C₀ cD ρ1 ρ2 m vol R2 : ℝ} (hΛ : 0 ≤ Λ) (hV : 0 < V)
    (hC₀ : 0 < C₀) (hρ1 : 0 < ρ1) (hρ12 : ρ1 ≤ ρ2) (hm : 0 ≤ m) (hvol : vol ≤ V * R2)
    (hR2 : 0 ≤ R2) (hCU : Λ * V * C₀ ≤ cD)
    (hsm : cD * ρ2 * R2 * m < 1 / 2) : Λ * (m * vol) < (2 * C₀)⁻¹ * ρ1⁻¹ := by
  have hpos : 0 < 2 * C₀ * ρ1 := by positivity
  have hcD : 0 ≤ cD := (mul_nonneg (mul_nonneg hΛ hV.le) hC₀.le).trans hCU
  have key : (Λ * (m * vol)) * (2 * C₀ * ρ1) < 1 := by
    calc (Λ * (m * vol)) * (2 * C₀ * ρ1) ≤ (Λ * (m * (V * R2))) * (2 * C₀ * ρ1) := by gcongr
      _ = 2 * ρ1 * (Λ * V * C₀) * (m * R2) := by ring
      _ ≤ 2 * ρ1 * cD * (m * R2) := by gcongr
      _ ≤ 2 * ρ2 * cD * (m * R2) := by gcongr
      _ = 2 * (cD * ρ2 * R2 * m) := by ring
      _ < 1 := by linarith only [hsm]
  rw [show (2 * C₀)⁻¹ * ρ1⁻¹ = 1 / (2 * C₀ * ρ1) by field_simp, lt_div_iff₀ hpos]
  exact key

/-- Uniqueness of `u ∈ 1 + H¹₀(B_{1.8})` once `C_d ≥ C_U C₀`: the difference `z` of two solutions
satisfies `∫ ∇z·σ_𝐜∇z = -∫_D z 𝐯·∇z ≤ (C_U C₀ / C_d) ∫ ∇z·σ_𝐜∇z` (Section 11). -/
theorem patch_b_unique (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ CU : ℝ, 0 < CU ∧ ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam C₀ : ℝ), 1 ≤ C₀ →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      κ.Standing p →
      ∀ ext : Set (Label d) → (Vec d → ℝ) → Vec d → ℝ, ExtSpec κ p ext →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C₀ n H tr D a ρ Dρ h Dh → CU * C₀ ≤ E.cDepth →
      ∀ vv : Vec d → Vec d, VecMemLp (2 * d : ℕ) D.carrier vv →
        E.cDepth * S.r n ^ (2 * K.delta1 α) * D.rootRadius ^ (1 / 2 : ℝ) *
          (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal < 1 / 2 →
      ∀ (u u' : Vec d → ℝ) (Du Du' : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose)
          (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
          u Du →
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose)
          (vecIndicator D.carrier (fun x => u' x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
          u' Du' →
        u' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] u ∧
          Du' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] Du := by
  obtain ⟨Λ, hΛ, hSob⟩ := PatchCore.patch_sobolev_after_extension hd κ
  let V := (volume (euclideanBall (0 : Vec d) 1)).toReal ^ (1 / (2 * (d : ℝ))) *
    (1.01 : ℝ) ^ (1 / 2 : ℝ)
  have hV : 0 < V :=
    mul_pos (Real.rpow_pos_of_pos (volume_euclideanBall_toReal_pos _ zero_lt_one) _)
      (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨Λ * V, mul_pos hΛ hV, ?_⟩
  have hδ : ForHierarchyScales d fun K α _ => 0 ≤ K.delta1 α := by
    apply forHierarchyScales_of_threshold 0
    intro K _ α hα _
    exact ⟨0, fun _ _ => div_nonneg (hierarchy_tau_pos hα).le (by positivity)⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (PatchCore.patch_enlargement_pairs hd)
      (ForHierarchyScales.and (PatchCore.patch_fixed_exterior_obstacle hd) hδ)))
  intro K α S ⟨hRoots, hPairs, hExterior, hδpos⟩ E η Lam C₀ hC₀ n H hH D hD tr htr p hκ ext hExt
    a ρ Dρ h Dh hp hCU vv hvv hsmallD u u' Du Du' hu hu'
  obtain ⟨⟨β, hβ, _, hr, _⟩, _, _, hDb⟩ := hRoots n H hH D hD
  have hR : 0 < D.rootRadius := by
    rw [hr]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  obtain ⟨_, _, hUV, hVU', hU'⟩ := hPairs E η Lam n H hH D hD tr htr
  obtain ⟨Bs, hBs, hK, hdis⟩ := hExterior E η Lam n H hH D hD
  have hB := eBall_isOpen D.rootCenter (1.8 * D.rootRadius)
  have hBfin : volume (eBall D.rootCenter (1.8 * D.rootRadius)) ≠ ⊤ :=
    (ball_bounded _ _).measure_lt_top.ne
  have hDm : MeasurableSet D.carrier := by
    have hu : IsOpen (ballsUnion (obstacleBalls 2.50 (holeList H))) :=
      isOpen_iUnion fun Q => isOpen_iUnion fun _ => eBall_isOpen Q.center Q.radius
    obtain ⟨x, _, he⟩ := hD.1
    rw [← he]
    exact hu.connectedComponentIn.measurableSet
  have hDsub : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius) \ obstacleSet Bs :=
    fun x hx => ⟨eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR.le) (hDb hx),
      fun hxK => Set.disjoint_left.mp hdis hx hxK⟩
  have hr1 : 1 ≤ S.r n := hierarchy_radius_one_le S n
  have hRf : 0 < S.r n := zero_lt_one.trans_le hr1
  have hlam : 0 < (2 * C₀)⁻¹ * S.r n ^ (-(K.delta1 α)) :=
    mul_pos (inv_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le hC₀)))
      (Real.rpow_pos_of_pos hRf _)
  have hfloor : ∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius) \ obstacleSet Bs),
      ∀ v : Vec d, (2 * C₀)⁻¹ * S.r n ^ (-(K.delta1 α)) * vecNormSq v ≤
        vecDot v (matVecMul (gaugedCoeff a ρ h x).transpose v) := by
    rw [show obstacleSet Bs = closure (⋃ D' ∈ {D' ∈ holeSet H | D' ≠ D}, D'.carrier) from hK]
    have := PatchCore.patch_floor_on_exterior hD hp (hUV.trans (hVU'.trans hU')) hC₀ hr1 hδpos
      K.cEff_le
    filter_upwards [this] with x hx v
    rw [← Truncation.vecDot_matVecMul_symmPart]
    exact hx v
  obtain ⟨μ, M, hμ, hcoef⟩ := PatchCore.patch_coeff_transpose_boundedCoercive hp
  have hSob' (z : H10Function (eBall D.rootCenter (1.8 * D.rootRadius))) :
      (eLpNorm z.toFun (sobolevTwoStar d) (volume.restrict D.carrier)).toReal ≤
        Λ * (vecLpNorm 2 (eBall D.rootCenter (1.8 * D.rootRadius) \ obstacleSet Bs)
          z.grad).toReal := by
    have hs := hSob p n Bs hκ hBs ext hExt _ D.carrier hB hDm hDsub z
    have hm := z.toH1Function.gradMemL2.memLp_vecEuclideanNorm.mono_measure
      (Measure.restrict_mono_set _ (show eBall D.rootCenter (1.8 * D.rootRadius) \
        obstacleSet Bs ⊆ eBall D.rootCenter (1.8 * D.rootRadius) from sdiff_subset))
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.eLpNorm_ne_top) hs
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hΛ.le] at ht
  have hsmall : Λ * ((vecLpNorm (2 * d : ℕ) D.carrier vv).toReal *
      (volume D.carrier).toReal ^ (1 / (2 * (d : ℝ)))) <
      (2 * C₀)⁻¹ * S.r n ^ (-(K.delta1 α)) := by
    rw [Real.rpow_neg hRf.le]
    exact small_real hΛ.le hV (zero_lt_one.trans_le hC₀) (Real.rpow_pos_of_pos hRf _)
      (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδpos]))
      ENNReal.toReal_nonneg (volume_half hd hR hDb) (Real.rpow_nonneg hR.le _) hCU hsmallD
  exact unique_of_energy hd hDm hDsub sdiff_subset hBfin hμ hcoef hfloor hΛ.le hSob' hvv hsmall hu hu'

end IsotropicDrift.Foundations.PatchB

end
