/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.ExteriorFloor
import IsotropicDrift.Foundations.PatchCore.Sobolev
import IsotropicDrift.Foundations.PatchCore.Truncation
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Proofs.Holes.ComponentTopology
import PDEFoundation.Measure.BallVolume

/-!
# The maximum bound for the patch Dirichlet solution

The argument of Section 11 applied to the transposed gauged
coefficient under the source floor and the exponent-two extension.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE RoughDrift

variable {d : ℕ}

private theorem patch_ball_bounded (x : Vec d) (r : ℝ) : Bornology.IsBounded (eBall x r) :=
  Metric.isBounded_ball.subset (fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt (show vecEuclideanNorm (y - x) < r from hy))

private theorem patchIndicator_eq_indicator (D : Set (Vec d)) (F : Vec d → Vec d) :
    vecIndicator D F = D.indicator F := by
  classical
  funext x
  by_cases hx : x ∈ D
  · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
  · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx]

private theorem patchVolume_half {x : Vec d} {R : ℝ} (hd : 3 ≤ d) (hR : 0 < R)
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

/-- View the homogeneous source equation of Section 11 as a
term-by-term weak equation for the truncation theorem. -/
theorem patch_dirichlet_to_weakSolution {B : Set (Vec d)} {a : Vec d → Mat d} {μ M : ℝ}
    (ha : IsBoundedCoercive a B μ M) (u : H10Function B) {F : Vec d → Vec d}
    (hF : MemVectorL2On B F)
    (hsol : IsDirichletSolution B a F (fun _ => 0) (fun _ => 0) (fun _ => 0) u u.grad) :
    IsWeakDivergenceFormH10SolutionOn a B u.toH1Function 0 F := by
  intro v
  have hg := v.toH1Function.gradMemL2
  have hI := integrableOn_vecDot_of_memVectorL2On
    (ha.memVectorL2On_matVecMul u.toH1Function.gradMemL2) hg
  have hFI := integrableOn_vecDot_of_memVectorL2On hF hg
  have h := (hsol.2.2.2.2.2.2.2 v).2.2
  have he : (fun x => vecDot (matVecMul (a x) (u.grad x) + F x) (v.grad x)) =
      (fun x => vecDot (matVecMul (a x) (u.grad x)) (v.grad x)) +
        (fun x => vecDot (F x) (v.grad x)) := by
    funext x
    simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [he] at h
  change (∫ x in B, vecDot (matVecMul (a x) (u.grad x)) (v.grad x) +
    vecDot (F x) (v.grad x)) = _ at h
  rw [integral_add hI hFI] at h
  simp only [zero_mul, integral_zero] at h
  refine ⟨⟨hI, ?_, hFI⟩, ?_⟩
  · simp only [Pi.zero_apply, zero_mul]
    exact integrable_zero _ _ _
  · simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub]
    exact eq_neg_of_add_eq_zero_left h

/-- The uniform maximum estimate of Section 11 for the actual
Dirichlet solution. The factor `C₀` records the floor coefficient
`(2 * C₀)⁻¹` used in `PatchHyp`. -/
theorem patch_dirichlet_maximum (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ConstructionParams d) (C₀ : ℝ) (n tr : ℕ)
        (H : Set (Label d)) (D : Hole d), D ∈ holeSet H →
      0 < D.rootRadius → D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) →
      ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩) ⊆
        ⋃ D' ∈ holeSet H, D'.carrier →
      1 ≤ C₀ → 1 ≤ p.S.r n → 0 ≤ p.K.delta1 p.α → p.K.cEff ≤ 1 / 16 →
      κ.Standing p →
      ∀ (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
        obstacleSet Bs = closure (⋃ D' ∈ {D' ∈ holeSet H | D' ≠ D}, D'.carrier) →
        Disjoint D.carrier (obstacleSet Bs) →
      ∀ ext : Set (Label d) → (Vec d → ℝ) → Vec d → ℝ, ExtSpec κ p ext →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C₀ n H tr D a ρ Dρ h Dh →
      ∀ F : Vec d → Vec d, VecMemLp (2 * d : ℕ) D.carrier F →
      let B := eBall D.rootCenter (1.8 * D.rootRadius)
      ∃ u : H10Function B,
        IsDirichletSolution B (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) u u.grad ∧
        ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) * eLpNorm u.toFun ⊤ (volume.restrict B) ≤
          ENNReal.ofReal (C * C₀ * p.S.r n ^ (p.K.delta1 p.α)) *
            vecLpNorm (2 * d : ℕ) D.carrier F := by
  obtain ⟨Ct, hCt, htrunc⟩ := patch_dirichlet_truncation hd
  obtain ⟨Λ, hΛ, hSob⟩ := patch_sobolev_after_extension hd κ
  let V := (volume (euclideanBall (0 : Vec d) 1)).toReal ^ (1 / (2 * (d : ℝ))) *
    (1.01 : ℝ) ^ (1 / 2 : ℝ)
  have hV : 0 < V :=
    mul_pos (Real.rpow_pos_of_pos (volume_euclideanBall_toReal_pos _ zero_lt_one) _)
      (Real.rpow_pos_of_pos (by norm_num) _)
  let C := 2 * Ct * Λ * V
  have hC : 0 < C := mul_pos (mul_pos (mul_pos (by norm_num) hCt) hΛ) hV
  refine ⟨C, hC, ?_⟩
  intro p C₀ n tr H D hD hR hDb hU hC₀ hr hδ heff hκ Bs hBs hK hdis ext hExt a ρ Dρ h Dh hp F hF
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  let E := B \ obstacleSet Bs
  let A := fun x => (gaugedCoeff a ρ h x).transpose
  let lam := (2 * C₀)⁻¹ * p.S.r n ^ (-(p.K.delta1 p.α))
  have hB := eBall_isOpen D.rootCenter (1.8 * D.rootRadius)
  have hBb := patch_ball_bounded D.rootCenter (1.8 * D.rootRadius)
  have hDm : MeasurableSet D.carrier := by
    have hu : IsOpen (ballsUnion (obstacleBalls 2.50 (holeList H))) :=
      isOpen_iUnion fun Q => isOpen_iUnion fun _ => eBall_isOpen Q.center Q.radius
    obtain ⟨x, _, he⟩ := hD.1
    rw [← he]
    exact hu.connectedComponentIn.measurableSet
  have hDsub : D.carrier ⊆ E :=
    fun x hx => ⟨eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR.le) (hDb hx),
      fun hxK => Set.disjoint_left.mp hdis hx hxK⟩
  have hEm : MeasurableSet E := hB.measurableSet.diff isClosed_closure.measurableSet
  have hRf : 0 < p.S.r n := zero_lt_one.trans_le hr
  have hlam : 0 < lam := mul_pos
    (inv_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le hC₀)))
    (Real.rpow_pos_of_pos hRf _)
  have hfloor :
      ∀ᵐ x ∂volume.restrict E, ∀ v : Vec d,
        lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v) := by
    rw [show E = B \ closure (⋃ D' ∈ {D' ∈ holeSet H | D' ≠ D}, D'.carrier) from
      congrArg (B \ ·) hK]
    exact patch_floor_on_exterior hD hp hU hC₀ hr hδ heff
  obtain ⟨μ, M, hμ, hA⟩ := patch_coeff_transpose_boundedCoercive hp
  have hAm : AEMeasurable A (volume.restrict B) := by
    change AEMeasurable (fun x (i j : Fin d) => A x i j) (volume.restrict B)
    exact aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      (hA.meas i j).aemeasurable
  have hco : ∀ᵐ x ∂volume.restrict B, ∀ v : Vec d,
      μ * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v) := by
    simpa only [Truncation.vecDot_matVecMul_symmPart] using hA.coercive
  obtain ⟨u, hsol⟩ := exists_patch_dirichlet_solution_of_patchHyp hd hD hp F hF
  refine ⟨u, hsol, ?_⟩
  have hSob' (z : H10Function B) :
      (eLpNorm z.toFun (sobolevTwoStar d) (volume.restrict D.carrier)).toReal ≤
        Λ * (vecLpNorm 2 E z.grad).toReal := by
    have hs := hSob p n Bs hκ hBs ext hExt B D.carrier hB hDm hDsub z
    have hm := z.toH1Function.gradMemL2.memLp_vecEuclideanNorm.mono_measure
      (Measure.restrict_mono_set _ (show E ⊆ B from sdiff_subset))
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.eLpNorm_ne_top) hs
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hΛ.le] at ht
  have hFp : MemLp (vecIndicator D.carrier F) (2 * d : ℕ) volume := by
    rw [patchIndicator_eq_indicator]
    exact (memLp_indicator_iff_restrict hDm).mpr (memLp_pi_iff.mpr hF)
  have hpCast : ((2 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (d : ℝ)) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hFLp : MemLp (fun x => vecEuclideanNorm (vecIndicator D.carrier F x))
      (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict B) := by
    rw [← hpCast]
    exact RoughGradient.memLp_vecEuclideanNorm (memLp_pi_iff.mp
      (hFp.mono_measure Measure.restrict_le_self))
  have h2 : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  have hF2 : MemVectorL2On B (vecIndicator D.carrier F) :=
    memLp_pi_iff.mp ((hFp.mono_measure Measure.restrict_le_self).mono_exponent h2)
  have hFzero : ∀ᵐ x ∂volume.restrict (B \ D.carrier), vecIndicator D.carrier F x = 0 := by
    filter_upwards [ae_restrict_mem (hB.measurableSet.diff hDm)] with x hx
    rw [patchIndicator_eq_indicator, indicator_of_notMem hx.2]
  have hN := htrunc B E D.carrier hB hBb hEm hDm hDsub sdiff_subset A μ lam Λ hμ hlam hΛ.le hAm
    ⟨M, hA.bound⟩ hco hfloor hSob' _ (hFp.mono_measure Measure.restrict_le_self).aestronglyMeasurable
    hFLp hFzero u (patch_dirichlet_to_weakSolution hA u hF2 hsol)
  have hNorm : vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator D.carrier F) =
      vecLpNorm (2 * d : ℕ) D.carrier F := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hDm] with x hx
    rw [patchIndicator_eq_indicator, indicator_of_mem hx]
  rw [hNorm] at hN
  have hVolume := patchVolume_half hd hR hDb
  have hlamInv : lam⁻¹ = (2 * C₀) * p.S.r n ^ (p.K.delta1 p.α) := by
    simp only [lam, mul_inv, inv_inv, Real.rpow_neg hRf.le]
  have hscale : D.rootRadius ^ (-(1 / 2 : ℝ)) * D.rootRadius ^ (1 / 2 : ℝ) = 1 := by
    rw [Real.rpow_neg hR.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hR _).ne']
  have hmul := mul_le_mul_of_nonneg_left hN
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) from bot_le)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)] at hmul
  refine hmul.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  calc
    _ ≤ D.rootRadius ^ (-(1 / 2 : ℝ)) * (Ct * Λ * lam⁻¹ * (V * D.rootRadius ^ (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hVolume (mul_nonneg (mul_nonneg hCt.le hΛ.le)
          (inv_nonneg.mpr hlam.le))) (Real.rpow_nonneg hR.le _)
    _ = (D.rootRadius ^ (-(1 / 2 : ℝ)) * D.rootRadius ^ (1 / 2 : ℝ)) *
        (Ct * Λ * lam⁻¹ * V) := by ring
    _ = _ := by rw [hscale, hlamInv, one_mul]; dsimp only [C]; ring

end IsotropicDrift.Foundations.PatchCore
