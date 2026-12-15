/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchBounds.Weights
public import IsotropicDrift.Construction.KitSpec
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.CutoffCurrent
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Foundations.PatchCore.DivergenceTest
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The current `Y` and the data of the annular lifts

The facts of Section 11 about `Y = cᵗ∇(d_F + v) + 1_D F + ξ`: off `K` it equals
`cᵗ∇d_F`; `|c| ≤ 2` off `U`; the data `f_j` of the lifts have zero mean, so they belong to the
domain of `L_{A_j}`, and `‖f_j‖_{L^{2d}(A_j ∖ K)} ≤ (14/R_j) ‖∇d_F‖_{L^{2d}(A_j ∖ K)}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore RoughDrift

variable {d : ℕ} {p : ConstructionParams d} {C₀ : ℝ} {n tr : ℕ} {H : Set (Label d)}
  {D j : Hole d} {a : Vec d → Mat d} {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d}
  {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}
  {F : Vec d → Vec d} {v : Vec d → ℝ} {Dv ξ : Vec d → Vec d}
  {dF : Vec d → ℝ} {DdF : Vec d → Vec d}

/-- The current `Y = cᵗ∇(d_F + v) + 1_D F + ξ` of Section 11. -/
@[expose] noncomputable def patchCurrent (c : Vec d → Mat d) (D : Hole d)
    (F Dv ξ DdF : Vec d → Vec d) :
    Vec d → Vec d :=
  fun x => matTVec (c x) (DdF x + Dv x) + vecIndicator D.carrier F x + ξ x

/-- The annuli of the correction lie in the ball `B_{1.65}`. -/
theorem patch_clearAplus_sub (g : PatchGeometry p n H D)
    (hj : j ∈ insert D (patchNeighbors p H D)) :
    clearAplus j.rootCenter j.rootRadius ⊆ eBall D.rootCenter (1.65 * D.rootRadius) :=
  fun _ hx => g.ball_sub j hj hx.2

/-- `A_j ⊆ A_j⁺`. -/
theorem patch_clearA_sub_clearAplus (g : PatchGeometry p n H D)
    (hj : j ∈ insert D (patchNeighbors p H D)) :
    clearA j.rootCenter j.rootRadius ⊆ clearAplus j.rootCenter j.rootRadius := by
  intro x hx
  have hR := g.radius_pos j (g.hole j hj)
  exact ⟨(mul_lt_mul_of_pos_right (by norm_num : (1.08 : ℝ) < 1.10) hR).trans hx.1,
    hx.2.trans (mul_lt_mul_of_pos_right (by norm_num : (1.60 : ℝ) < 1.62) hR)⟩

/-- Euclidean annuli are open. -/
theorem patch_isOpen_annulus (x : Vec d) (r s : ℝ) : IsOpen (eAnnulus x r s) := by
  have hc : Continuous (fun y : Vec d => vecEuclideanNorm (y - x)) :=
    continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- `B_{1.65} ⊆ B_{1.8}`. -/
theorem patch_ball_sub_equation (g : PatchGeometry p n H D) :
    eBall D.rootCenter (1.65 * D.rootRadius) ⊆ eBall D.rootCenter (1.8 * D.rootRadius) :=
  eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num)
    (g.radius_pos D (g.hole D (mem_insert D _))).le)

/-- Every hole lies in the obstacle `K`. -/
theorem patch_carrier_sub_obstacle (g : PatchGeometry p n H D) {D' : Hole d}
    (hD' : D' ∈ holes p H) : D'.carrier ⊆ obstacleSet (holeBalls p H) := by
  refine fun x hx => subset_closure ?_
  rw [← g.carrier_balls]
  exact mem_iUnion₂_of_mem hD' hx

/-- `|c| ≤ 2` a.e. on `B_{1.8}` off `K`, as a bound on `cᵗ` (Section 11). -/
theorem patch_ae_matTVec_le (hp : PatchHyp p C₀ n H tr D a ρ Dρ h Dh) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ eBall D.rootCenter (1.8 * D.rootRadius) →
      x ∉ ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩) →
        ∀ w : Vec d, vecEuclideanNorm (matTVec (gaugedCoeff a ρ h x) w) ≤
          2 * vecEuclideanNorm w := by
  have hUm : MeasurableSet
      (ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩)) :=
    (isOpen_biUnion fun _ _ => eBall_isOpen _ _).measurableSet
  have hae := hp.2.2.2.2.2.2.2.2.2.2
  rw [ae_restrict_iff' (((eBall_isOpen _ _).measurableSet).diff hUm)] at hae
  filter_upwards [hae] with x hx hxB hxU w
  have hδ : 0 ≤ 2 * p.K.cEff := mul_nonneg (by norm_num) p.K.cEff_pos.le
  have ht := RoughGradient.vecEuclideanNorm_matVecMul_transpose_le hδ (hx ⟨hxB, hxU⟩) w
  have he : matTVec (gaugedCoeff a ρ h x) w =
      matVecMul (gaugedCoeff a ρ h x - 1).transpose w + w := by
    ext i
    simp only [matTVec, matVecMul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.sub_apply, Pi.add_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      sub_add_cancel]
  rw [he]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  have hc : 2 * p.K.cEff ≤ 1 := by linarith only [p.K.cEff_le]
  have := mul_le_mul_of_nonneg_right hc (vecEuclideanNorm_nonneg w)
  linarith only [ht, this]

/-- Off `K` the current is `cᵗ∇d_F` (Section 11). -/
theorem patch_ae_current_off (g : PatchGeometry p n H D) {c : Vec d → Mat d}
    (hdata : PatchData D c F v Dv ξ) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ obstacleSet (holeBalls p H) →
      patchCurrent c D F Dv ξ DdF x = matTVec (c x) (DdF x) := by
  obtain ⟨_, _, _, _, _, ⟨S, _, hSD, hS⟩, _⟩ := hdata
  filter_upwards [hS] with x hx hxK
  have hxD : x ∉ D.carrier := fun h =>
    hxK (patch_carrier_sub_obstacle g (g.hole D (mem_insert D _)) h)
  have h0 := hx fun h => hxD (hSD h)
  classical
  simp only [patchCurrent, h0.2.1, h0.2.2, add_zero, vecIndicator, ite_eq_right hxD]

/-- Euclidean balls are bounded. -/
theorem patch_isBounded_eBall (x : Vec d) (r : ℝ) : Bornology.IsBounded (eBall x r) :=
  (Metric.isBounded_ball (x := x) (r := r)).subset (fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt hy)

/-- Lebesgue measure on a Euclidean ball is finite. -/
theorem patch_isFiniteMeasure_ball (x : Vec d) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (eBall x r)) :=
  isFiniteMeasure_restrict.mpr (patch_isBounded_eBall x r).measure_lt_top.ne

/-- The relation `IsDirichletSolution` does not depend on the representatives. -/
theorem patch_isDirichletSolution_congr {B : Set (Vec d)} {A : Vec d → Mat d}
    {G : Vec d → Vec d} {u w : Vec d → ℝ} {Du Dw : Vec d → Vec d}
    (h : IsDirichletSolution B A G (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (hu : u =ᵐ[volume.restrict B] w) (hg : Du =ᵐ[volume.restrict B] Dw) :
    IsDirichletSolution B A G (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨z, hz, hzv, hzg⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4.ae_eq hu, fun i => (h5 i).ae_eq (hg.mono fun x hx => by rw [hx]),
    SobolevAdapt.hasWeakGradientOn_congr_ae h6 hu hg,
    ⟨z, hz, hzv.trans (hu.mono fun x hx => by simp only [hx]),
      hzg.trans (hg.mono fun x hx => by simp only [hx])⟩, fun ψ => ?_⟩
  have he : (fun x => vecDot (matVecMul (A x) (Du x) + G x) (ψ.grad x)) =ᵐ[volume.restrict B]
      fun x => vecDot (matVecMul (A x) (Dw x) + G x) (ψ.grad x) :=
    hg.mono fun x hx => by simp only [hx]
  obtain ⟨ha, hb, hc⟩ := h8 ψ
  exact ⟨ha.congr he, hb, (integral_congr_ae he).symm.trans hc⟩

/-- The load `1_D F` is square integrable on the equation ball. -/
theorem patch_indicator_memVectorL2 (hd : 3 ≤ d) (g : PatchGeometry p n H D)
    (hF : VecMemLp (2 * d : ℕ) D.carrier F) :
    MemVectorL2On (eBall D.rootCenter (1.8 * D.rootRadius)) (vecIndicator D.carrier F) := by
  classical
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  have := patch_isFiniteMeasure_ball D.rootCenter (1.8 * D.rootRadius)
  have hDm : MeasurableSet D.carrier := by
    have hD := g.hole D (mem_insert D _)
    have hu : IsOpen (ballsUnion (obstacleBalls 2.50 (holeList H))) :=
      isOpen_iUnion fun Q => isOpen_iUnion fun _ =>
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const
    obtain ⟨x, _, he⟩ := hD.1
    rw [← he]
    exact hu.connectedComponentIn.measurableSet
  intro i
  have hI : MemLp (D.carrier.indicator (fun x => F x i)) (2 * d : ℕ) volume :=
    (memLp_indicator_iff_restrict hDm).mpr (hF i)
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  apply ((hI.mono_measure Measure.restrict_le_self).mono_exponent hq).ae_eq
  exact ae_of_all _ fun x => by
    change D.carrier.indicator (fun y => F y i) x = vecIndicator D.carrier F x i
    by_cases hx : x ∈ D.carrier
    · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
    · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]

/-- `Y ∈ L²(B_{1.8})` is solenoidal: it annihilates every zero-trace gradient
(Section 11). -/
theorem patch_current_test (hd : 3 ≤ d) (g : PatchGeometry p n H D)
    (hp : PatchHyp p C₀ n H tr D a ρ Dρ h Dh) (hdata : PatchData D (gaugedCoeff a ρ h) F v Dv ξ)
    (hsol : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF)
    (φ : H10Function (eBall D.rootCenter (1.8 * D.rootRadius))) :
    ∫ x in eBall D.rootCenter (1.8 * D.rootRadius),
      vecDot (patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF x) (φ.grad x) = 0 := by
  classical
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  have := patch_isFiniteMeasure_ball D.rootCenter (1.8 * D.rootRadius)
  have hF := patch_indicator_memVectorL2 hd g hdata.1
  obtain ⟨u, hu, hug⟩ := patch_h10_of_dirichlet_solution hsol
  obtain ⟨μ, M, _, hA⟩ := patch_coeff_transpose_boundedCoercive hp
  have hsol' := patch_isDirichletSolution_congr hsol hu.symm hug.symm
  have h0 := patch_current_integral_eq_zero hA hd hdata u hF hsol' φ
  refine (integral_congr_ae ?_).trans h0
  filter_upwards [hug] with x hx
  simp only [patchCurrent, hx]

private theorem patch_cutoff_compact (g : PatchGeometry p n H D)
    (hj : j ∈ insert D (patchNeighbors p H D)) :
    HasCompactSupport (holeCutoff p H j) ∧
      tsupport (holeCutoff p H j) ⊆ eBall D.rootCenter (1.8 * D.rootRadius) := by
  have hR := g.radius_pos j (g.hole j hj)
  have hsub : tsupport (holeCutoff p H j) ⊆
      eBall j.rootCenter (1.39 * j.rootRadius) := g.support j hj
  refine ⟨?_, hsub.trans ((eBall_mono_radius _
    (mul_le_mul_of_nonneg_right (by norm_num) hR.le)).trans
      ((g.ball_sub j hj).trans (patch_ball_sub_equation g)))⟩
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
    ((Metric.isBounded_ball (x := j.rootCenter) (r := 1.39 * j.rootRadius)).subset
      fun y hy => ?_)
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm _).trans_lt (hsub hy)

/-- The datum `∇ζ_j · Y` has zero mean on `A_j ∖ K` (Section 11). -/
theorem patch_integral_cutoff_current (hd : 3 ≤ d) (g : PatchGeometry p n H D)
    (hj : j ∈ insert D (patchNeighbors p H D))
    (hp : PatchHyp p C₀ n H tr D a ρ Dρ h Dh) (hdata : PatchData D (gaugedCoeff a ρ h) F v Dv ξ)
    (hsol : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF) :
    ∫ x in clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H),
      vecDot (classicalGradient (holeCutoff p H j) x)
        (patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF x) = 0 := by
  have hR := g.radius_pos j (g.hole j hj)
  obtain ⟨hc, hs⟩ := patch_cutoff_compact g hj
  have hAm : MeasurableSet (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)) :=
    (patch_isOpen_annulus _ _ _).measurableSet.diff isClosed_closure.measurableSet
  refine integral_cutoff_datum_eq_zero (eBall_isOpen _ _)
    (χ := holeCutoff p H j) (L := 7 / j.rootRadius)
    (fun x y => abs_holeCutoff_sub_le hR x y) (div_nonneg (by norm_num) hR.le) hc hs
    (patch_current_test hd g hp hdata hsol) hAm
    (sdiff_subset.trans ((patch_clearA_sub_clearAplus g hj).trans
      ((patch_clearAplus_sub g hj).trans (patch_ball_sub_equation g)))) ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [patch_ae_classicalGradient_support g hj] with x hx hxA
  by_contra h
  exact hxA (hx h)

/-- **The data of the lifts** (Section 11): a function equal a.e. on `A_j ∖ K` to a
multiple `σ ∇ζ_j · Y`, `|σ| ≤ 1`, belongs to the domain of `L_{A_j}` and has norm at most
`(14 / R_j) ‖∇d_F‖_{L^{2d}(A_j ∖ K)}`. -/
theorem patch_lift_datum (hd : 3 ≤ d) (g : PatchGeometry p n H D)
    (hj : j ∈ insert D (patchNeighbors p H D))
    (hp : PatchHyp p C₀ n H tr D a ρ Dρ h Dh)
    (hU : ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩) ⊆
      ⋃ D' ∈ holes p H, D'.carrier)
    (hdata : PatchData D (gaugedCoeff a ρ h) F v Dv ξ)
    (hsol : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF)
    (hDdF : VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) DdF)
    {σ : ℝ} (hσ : |σ| ≤ 1) {f : Vec d → ℝ}
    (hf : f =ᵐ[volume.restrict (clearA j.rootCenter j.rootRadius \
        obstacleSet (holeBalls p H))]
      fun x => σ * vecDot (classicalGradient (holeCutoff p H j) x)
        (patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF x)) :
    ClearDomain (obstacleSet (holeBalls p H)) j.rootCenter j.rootRadius f ∧
      eLpNorm f (2 * d : ℕ) (volume.restrict (clearA j.rootCenter j.rootRadius \
          obstacleSet (holeBalls p H))) ≤
        ENNReal.ofReal (14 / j.rootRadius) *
          vecLpNorm (2 * d : ℕ) (clearA j.rootCenter j.rootRadius \
            obstacleSet (holeBalls p H)) DdF := by
  let E := clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)
  have hR := g.radius_pos j (g.hole j hj)
  have hEm : MeasurableSet E :=
    (patch_isOpen_annulus _ _ _).measurableSet.diff isClosed_closure.measurableSet
  have hE165 : E ⊆ eBall D.rootCenter (1.65 * D.rootRadius) :=
    sdiff_subset.trans ((patch_clearA_sub_clearAplus g hj).trans (patch_clearAplus_sub g hj))
  have hE18 := hE165.trans (patch_ball_sub_equation g)
  have hgrad : AEStronglyMeasurable DdF (volume.restrict E) :=
    (aemeasurable_pi_iff.mpr fun i =>
      ((hDdF i).mono_measure (Measure.restrict_mono_set _ hE165)).aestronglyMeasurable.aemeasurable
      ).aestronglyMeasurable
  have hn : AEStronglyMeasurable (fun x => vecEuclideanNorm (DdF x)) (volume.restrict E) :=
    (continuous_vecEuclideanNorm.measurable.comp_aemeasurable
      hgrad.aemeasurable).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume.restrict E,
      ‖f x‖ ≤ (14 / j.rootRadius) * vecEuclideanNorm (DdF x) := by
    have h1 := patch_ae_matTVec_le hp
    have h2 := patch_ae_current_off (DdF := DdF) g hdata
    filter_upwards [hf, ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_mem hEm]
      with x hx h1 h2 hxE
    have hxU : x ∉ ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩) := by
      intro h
      have := hU h
      rw [g.carrier_balls] at this
      exact hxE.2 (subset_closure this)
    rw [hx, h2 hxE.2, Real.norm_eq_abs, abs_mul]
    have hG := patch_norm_classicalGradient_le g hj x
    have hY := h1 (hE18 hxE) hxU (DdF x)
    have hdot := abs_vecDot_le_vecEuclideanNorm_mul
      (classicalGradient (holeCutoff p H j) x) (matTVec (gaugedCoeff a ρ h x) (DdF x))
    calc |σ| * |vecDot (classicalGradient (holeCutoff p H j) x)
            (matTVec (gaugedCoeff a ρ h x) (DdF x))|
        ≤ 1 * ((7 / j.rootRadius) * (2 * vecEuclideanNorm (DdF x))) := by
          refine mul_le_mul hσ (hdot.trans ?_) (abs_nonneg _) zero_le_one
          exact mul_le_mul hG hY (vecEuclideanNorm_nonneg _) (div_nonneg (by norm_num) hR.le)
      _ = _ := by ring
  have hfm : AEStronglyMeasurable f (volume.restrict E) := by
    refine AEStronglyMeasurable.congr ?_ hf.symm
    refine aestronglyMeasurable_const.mul ?_
    have hG : AEStronglyMeasurable (classicalGradient (holeCutoff p H j))
        (volume.restrict E) := by
      have h := (patch_cutoff_gradient g hj).2
      exact (aemeasurable_pi_iff.mpr fun i =>
        ((h i).mono_measure (Measure.restrict_mono_set _ (subset_univ E))
          ).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hc : AEStronglyMeasurable (gaugedCoeff a ρ h) (volume.restrict E) :=
      (aestronglyMeasurable_patch_coeff hp).mono_measure (Measure.restrict_mono_set _ hE18)
    have hY : ∀ i, AEMeasurable (fun x => matTVec (gaugedCoeff a ρ h x) (DdF x) i)
        (volume.restrict E) := fun i => by
      change AEMeasurable (fun x => ∑ k, gaugedCoeff a ρ h x k i * DdF x k) (volume.restrict E)
      exact Finset.aemeasurable_fun_sum _ fun k _ =>
        ((continuous_id.matrix_elem k i).comp_aestronglyMeasurable hc).aemeasurable.mul
          (aemeasurable_pi_iff.mp hgrad.aemeasurable k)
    have hdot : AEMeasurable (fun x => ∑ i, classicalGradient (holeCutoff p H j) x i *
        matTVec (gaugedCoeff a ρ h x) (DdF x) i) (volume.restrict E) :=
      Finset.aemeasurable_fun_sum _ fun i _ =>
        (aemeasurable_pi_iff.mp hG.aemeasurable i).mul (hY i)
    refine hdot.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae (patch_ae_current_off (DdF := DdF) g hdata),
      ae_restrict_mem hEm] with x hx hxE
    change vecDot (classicalGradient (holeCutoff p H j) x)
      (matTVec (gaugedCoeff a ρ h x) (DdF x)) = _
    rw [hx hxE.2]
  have hnorm : eLpNorm f (2 * d : ℕ) (volume.restrict E) ≤
      ENNReal.ofReal (14 / j.rootRadius) * vecLpNorm (2 * d : ℕ) E DdF :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfm (hbound.mono fun x hx => by
      rwa [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]) _
  have hfin : vecLpNorm (2 * d : ℕ) E DdF < ⊤ := by
    have hmem : MemLp (fun x => vecEuclideanNorm (DdF x)) (2 * d : ℕ) (volume.restrict E) := by
      have hs : MemLp (fun x => ∑ i, ‖DdF x i‖) (2 * d : ℕ) (volume.restrict E) :=
        memLp_finsetSum _ fun i _ =>
          ((hDdF i).mono_measure (Measure.restrict_mono_set _ hE165)).norm
      refine hs.mono' hn (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      simpa only [Real.norm_eq_abs] using vecEuclideanNorm_le_sum_abs (DdF x)
    exact hmem
  refine ⟨⟨hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin), ?_⟩, hnorm⟩
  change ∫ x in E, f x = 0
  rw [integral_congr_ae hf, integral_const_mul,
    patch_integral_cutoff_current hd g hj hp hdata hsol, mul_zero]

end IsotropicDrift.Foundations.PatchBounds
