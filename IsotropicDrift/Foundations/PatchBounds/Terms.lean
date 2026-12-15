/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchBounds.Unpack
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.PatchCore.Transfer
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Common facts for the two bounds

Terms of the form `s · cᵗ∇ω` (Section 11), the uniqueness of `d_F` and its gradient
on the ball `B_{1.65}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore RoughDrift

variable {d : ℕ} {p : ConstructionParams d} {C₀ : ℝ} {n tr : ℕ} {H : Set (Label d)}
  {D j : Hole d} {a : Vec d → Mat d} {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d}
  {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}
  {F : Vec d → Vec d} {dF dF' : Vec d → ℝ} {DdF DdF' : Vec d → Vec d}

/-- The triangle inequality for `vecLpNorm`. -/
theorem patch_vecLpNorm_add_le {q : ℝ≥0∞} (hq : 1 ≤ q) {W : Set (Vec d)}
    {A B : Vec d → Vec d} (hA : AEStronglyMeasurable A (volume.restrict W))
    (hB : AEStronglyMeasurable B (volume.restrict W)) :
    vecLpNorm q W (fun x => A x + B x) ≤ vecLpNorm q W A + vecLpNorm q W B := by
  have hnA : AEStronglyMeasurable (fun x => vecEuclideanNorm (A x)) (volume.restrict W) :=
    continuous_vecEuclideanNorm.comp_aestronglyMeasurable hA
  have hnB : AEStronglyMeasurable (fun x => vecEuclideanNorm (B x)) (volume.restrict W) :=
    continuous_vecEuclideanNorm.comp_aestronglyMeasurable hB
  refine le_trans ?_ (eLpNorm_add_le hq)
  refine eLpNorm_mono_ae_real
    (continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hA.add hB)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
  exact vecEuclideanNorm_add_le _ _

/-- A term `s · cᵗ G` with `G = σ ∇ζ_j`, `|σ| ≤ 1`, is supported in `A_j` and has
`L^{2d}` norm at most `(14 / R_j) ‖s‖_{L^{2d}(A_j ∖ K)}`. -/
theorem patch_masked_term (g : PatchGeometry p n H D)
    (hj : j ∈ insert D (patchNeighbors p H D))
    (hp : PatchHyp p C₀ n H tr D a ρ Dρ h Dh)
    (hU : ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩) ⊆
      ⋃ D' ∈ holes p H, D'.carrier)
    {s : Vec d → ℝ} (hs : AEStronglyMeasurable s (volume.restrict
      (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H))))
    {G : Vec d → Vec d} {σ : ℝ} (hσ : |σ| ≤ 1)
    (hG : G =ᵐ[volume] fun x => σ • classicalGradient (holeCutoff p H j) x) (q : ℝ≥0∞) :
    AEStronglyMeasurable (fun x => s x • matTVec (gaugedCoeff a ρ h x) (G x)) volume ∧
      (∀ᵐ x ∂volume, x ∉ clearA j.rootCenter j.rootRadius →
        s x • matTVec (gaugedCoeff a ρ h x) (G x) = 0) ∧
      vecLpNorm q univ (fun x => s x • matTVec (gaugedCoeff a ρ h x) (G x)) ≤
        ENNReal.ofReal (14 / j.rootRadius) * eLpNorm s q (volume.restrict
          (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H))) := by
  let E := clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)
  let T : Vec d → Vec d := fun x => s x • matTVec (gaugedCoeff a ρ h x) (G x)
  have hR := g.radius_pos j (g.hole j hj)
  have hEm : MeasurableSet E :=
    (patch_isOpen_annulus _ _ _).measurableSet.diff isClosed_closure.measurableSet
  have hE18 : E ⊆ eBall D.rootCenter (1.8 * D.rootRadius) :=
    sdiff_subset.trans ((patch_clearA_sub_clearAplus g hj).trans
      ((patch_clearAplus_sub g hj).trans (patch_ball_sub_equation g)))
  -- off `E` the term vanishes
  have hzero : ∀ᵐ x ∂volume, x ∉ E → T x = 0 := by
    filter_upwards [hG, patch_ae_classicalGradient_support g hj] with x hx hsupp hxE
    have h0 : classicalGradient (holeCutoff p H j) x = 0 := by
      by_contra h
      exact hxE (hsupp h)
    have h1 : G x = 0 := by rw [hx, h0, smul_zero]
    change s x • matTVec (gaugedCoeff a ρ h x) (G x) = 0
    have h2 : matTVec (gaugedCoeff a ρ h x) (0 : Vec d) = 0 := by
      funext i
      simp only [matTVec, matVecMul, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [h1, h2, smul_zero]
  -- measurability
  have hGm : AEStronglyMeasurable G (volume.restrict E) := by
    have h := (patch_cutoff_gradient g hj).2
    have hc : AEStronglyMeasurable (classicalGradient (holeCutoff p H j))
        (volume.restrict E) :=
      (aemeasurable_pi_iff.mpr fun i =>
        ((h i).mono_measure (Measure.restrict_mono_set _ (subset_univ E))
          ).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    exact (hc.const_smul σ).congr (ae_restrict_of_ae hG.symm)
  have hcm : AEStronglyMeasurable (gaugedCoeff a ρ h) (volume.restrict E) :=
    (aestronglyMeasurable_patch_coeff hp).mono_measure (Measure.restrict_mono_set _ hE18)
  have hMm : AEStronglyMeasurable (fun x => matTVec (gaugedCoeff a ρ h x) (G x))
      (volume.restrict E) := by
    refine (aemeasurable_pi_iff.mpr fun i => ?_).aestronglyMeasurable
    change AEMeasurable (fun x => ∑ k, gaugedCoeff a ρ h x k i * G x k) (volume.restrict E)
    exact Finset.aemeasurable_fun_sum _ fun k _ =>
      ((continuous_id.matrix_elem k i).comp_aestronglyMeasurable hcm).aemeasurable.mul
        (aemeasurable_pi_iff.mp hGm.aemeasurable k)
  have hTE : AEStronglyMeasurable T (volume.restrict E) := hs.smul hMm
  have hind : E.indicator T =ᵐ[volume] T := by
    filter_upwards [hzero] with x hx
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE]
    · rw [indicator_of_notMem hxE, hx hxE]
  have hTm : AEStronglyMeasurable T volume :=
    ((aestronglyMeasurable_indicator_iff hEm).mpr hTE).congr hind
  refine ⟨hTm, ?_, ?_⟩
  · filter_upwards [hzero] with x hx hxA
    exact hx fun h => hxA h.1
  -- the bound
  have hbound : ∀ᵐ x ∂volume.restrict E,
      vecEuclideanNorm (T x) ≤ (14 / j.rootRadius) * ‖s x‖ := by
    filter_upwards [ae_restrict_of_ae (patch_ae_matTVec_le hp), ae_restrict_of_ae hG,
      ae_restrict_mem hEm] with x hc hx hxE
    have hxU : x ∉ ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩) := by
      intro h
      have := hU h
      rw [g.carrier_balls] at this
      exact hxE.2 (subset_closure this)
    have hGx : vecEuclideanNorm (G x) ≤ 7 / j.rootRadius := by
      rw [hx, vecEuclideanNorm_smul]
      exact (mul_le_mul hσ (patch_norm_classicalGradient_le g hj x)
        (vecEuclideanNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h1 := hc (hE18 hxE) hxU (G x)
    change vecEuclideanNorm (s x • matTVec (gaugedCoeff a ρ h x) (G x)) ≤ _
    rw [vecEuclideanNorm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hGx
      (by norm_num))) (abs_nonneg _)).trans_eq ?_
    ring
  have hrestrict : vecLpNorm q univ T = vecLpNorm q E T := by
    unfold vecLpNorm
    rw [Measure.restrict_univ, ← eLpNorm_indicator_eq_eLpNorm_restrict hEm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hzero] with x hx
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE]
    · rw [indicator_of_notMem hxE, hx hxE, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  change vecLpNorm q univ T ≤ ENNReal.ofReal (14 / j.rootRadius) * eLpNorm s q (volume.restrict E)
  rw [hrestrict]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hTE) ?_ _
  filter_upwards [hbound] with x hx
  rwa [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]

/-- `∇d_F ∈ L^{2d}(B_{1.65})` for `d_F ∈ W^{1,2d}_loc(B_{1.8})`. -/
theorem patch_grad_memLp (g : PatchGeometry p n H D)
    (hreg : IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) dF DdF) :
    VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) DdF := by
  have hR := g.radius_pos D (g.hole D (mem_insert D _))
  let S : Set (Vec d) := {x | vecEuclideanNorm (x - D.rootCenter) ≤ 1.65 * D.rootRadius}
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const) ?_
    exact (Metric.isBounded_closedBall (x := D.rootCenter)
      (r := 1.65 * D.rootRadius)).subset fun x hx => by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_le_vecEuclideanNorm _).trans hx
  have hSB : S ⊆ eBall D.rootCenter (1.8 * D.rootRadius) := fun x hx =>
    lt_of_le_of_lt (show vecEuclideanNorm (x - D.rootCenter) ≤ _ from hx)
      (mul_lt_mul_of_pos_right (by norm_num) hR)
  intro i
  refine (hreg.2.2 S hS hSB i).mono_measure (Measure.restrict_mono_set _ fun x hx => ?_)
  exact (show vecEuclideanNorm (x - D.rootCenter) < _ from hx).le

/-- Two solutions of the equation for `d_F` agree a.e. with their gradients
(Section 11). -/
theorem patch_dF_unique (hd : 3 ≤ d) (g : PatchGeometry p n H D)
    (hp : PatchHyp p C₀ n H tr D a ρ Dρ h Dh) (hF : VecMemLp (2 * d : ℕ) D.carrier F)
    (h1 : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF)
    (h2 : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) dF' DdF') :
    dF =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] dF' ∧
      DdF =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] DdF' := by
  obtain ⟨μ, M, hμ, hA⟩ := patch_coeff_transpose_boundedCoercive hp
  exact patch_dirichlet_unique hd (eBall_isOpen _ _) (patch_isBounded_eBall _ _) hμ hA
    (patch_indicator_memVectorL2 hd g hF) h1 h2

end IsotropicDrift.Foundations.PatchBounds
