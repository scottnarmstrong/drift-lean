/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.PatchCore.Restriction
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.UpdateTrialCap.Energy
import IsotropicDrift.Proofs.UpdateTrialCap.Norms
import PDEFoundation.Geometry.EuclideanBall.Topology
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# The gradient bound of the uncapped trials

Section 11: the energy bound `e.upd.trialenergy` and `t.gradient`(i) for an
admissible pair `(closure K^{(1.60)}, closure K^{(2.50)})` bound
`‖1_{ℝ^d ∖ K₂} q*‖_{L̲^{2d}(B_S(y))}`, `q* = f + a^{Z,t} ∇φ*`, by
`C ‖f‖_{L̲^{2d}(Ω)}`, for `B_{2S}(y) ⊆ Ω = B_{6S}(z)`.

The theorem `t.gradient`(i) (Section 8) is an explicit hypothesis here.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations RoughDrift

variable {d : ℕ}

private theorem trialCap_isOpen_eBall (z : Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- A matrix within `δ ≤ 1/2` of the identity is coercive with constant `1/2` and has
operator norm at most `2`. -/
theorem trialCap_near_identity {A : Mat d} {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (h : OpNormLe (A - 1) δ) :
    (∀ v : Vec d, 1 / 2 * vecNormSq v ≤ vecDot v (matVecMul A v)) ∧ OpNormLe A 2 := by
  have hsplit : ∀ v : Vec d, matVecMul A v = v + matVecMul (A - 1) v := by
    intro v
    change A.mulVec v = v + (A - 1).mulVec v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  have hsmall : ∀ v : Vec d, vecEuclideanNorm (matVecMul (A - 1) v) ≤
      1 / 2 * vecEuclideanNorm v := fun v =>
    (h v).trans (mul_le_mul_of_nonneg_right hδ (vecEuclideanNorm_nonneg v))
  constructor
  · intro v
    have hdot : vecDot v (matVecMul A v) =
        vecNormSq v + vecDot v (matVecMul (A - 1) v) := by
      rw [hsplit v]
      simp only [vecDot, vecNormSq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have h1 := (abs_vecDot_le_vecEuclideanNorm_mul v (matVecMul (A - 1) v)).trans
      (mul_le_mul_of_nonneg_left (hsmall v) (vecEuclideanNorm_nonneg v))
    have h2 : vecEuclideanNorm v * (1 / 2 * vecEuclideanNorm v) = 1 / 2 * vecNormSq v := by
      rw [← vecEuclideanNorm_sq]
      ring
    rw [h2] at h1
    have h3 := (abs_le.mp h1).1
    rw [hdot]
    linarith only [h3]
  · intro v
    rw [hsplit v]
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    have h0 := vecEuclideanNorm_nonneg v
    linarith only [hsmall v, h0]

/-- **The gradient bound on one ball of radius `S`** (Section 11). The constant
depends on `d` and the constant `κ` of `t.gradient`(i) only. -/
theorem trialCap_gradient_ball
    (hGradient :
    ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (y : PDE.Vec d) (R : ℝ),
      0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
        (u : PDE.H1Function (eBall y (2 * R))),
        (∀ ψ : PDE.H10Function (eBall y (2 * R)),
          ∫ x in eBall y (2 * R),
            PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x) = 0) →
        (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
          NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
          ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
            VecMemLp q (eBall y (2 * R)) F →
            VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
            vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
              ENNReal.ofReal κ.C *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                  avgLpNorm q (eBall y (2 * R)) (sourceSize a F)))) (hd : 0 < d) :
    ∃ (κ : KitConstants d) (C : ℝ), 0 < C ∧ ∀ p : ConstructionParams d, κ.Standing p →
      ∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
      ∀ U : Set (Vec d), U ⊆ obstacleSet Bs₁ → obstacleSet Bs₁ ⊆ obstacleSet Bs₂ →
      ∀ (z y : Vec d) (S : ℝ), 0 < S → eBall y (2 * S) ⊆ eBall z (6 * S) →
      ∀ (A : Vec d → Mat d) (μ M : ℝ), 0 < μ → IsBoundedCoercive A (eBall z (6 * S)) μ M →
      (∀ᵐ x ∂volume.restrict (eBall z (6 * S)), x ∉ U → OpNormLe (A x - 1) (2 * p.K.cEff)) →
      ∀ F : Vec d → Vec d, VecMemLp (2 * d : ℕ) (eBall z (6 * S)) F →
      (∀ᵐ x ∂volume.restrict (eBall z (6 * S)), x ∈ obstacleSet Bs₂ → F x = 0) →
      ∀ (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
        IsDirichletSolution (eBall z (6 * S)) A F (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
        AEStronglyMeasurable (fun x => vecEuclideanNorm
            (vecIndicator (obstacleSet Bs₂)ᶜ (fun x => F x + matVecMul (A x) (dφ x)) x))
          (volume.restrict (eBall y S)) ∧
        vecAvgLpNorm (2 * d : ℕ) (eBall y S)
            (vecIndicator (obstacleSet Bs₂)ᶜ (fun x => F x + matVecMul (A x) (dφ x))) ≤
          ENNReal.ofReal C * vecAvgLpNorm (2 * d : ℕ) (eBall z (6 * S)) F := by
  obtain ⟨κ, hG⟩ := hGradient
  have hκ : 0 < κ.C := zero_lt_one.trans_le κ.one_le_C
  let C : ℝ := (6 : ℝ) ^ d + 2 * (κ.C * (3 : ℝ) ^ d * (2 + Real.sqrt 2))
  have hC : 0 < C := by positivity
  refine ⟨κ, C, hC, ?_⟩
  intro p hp n Bs₁ Bs₂ hpair U hU1 h12 z y S hS h2Ω A μ M hμ hA hnear F hF hFz φ dφ hsol
  classical
  have hS2 : eBall y S ⊆ eBall y (2 * S) := fun x hx =>
    (show vecEuclideanNorm (x - y) < S from hx).trans (by linarith only [hS])
  set Ω := eBall z (6 * S) with hΩdef
  set W₂ := eBall y (2 * S) with hW₂def
  set W₁ := eBall y S with hW₁def
  let K₁ := obstacleSet Bs₁
  let K₂ := obstacleSet Bs₂
  have hK₁ : MeasurableSet K₁ := isClosed_closure.measurableSet
  have hK₂ : MeasurableSet K₂ := isClosed_closure.measurableSet
  have hΩ : IsOpen Ω := trialCap_isOpen_eBall _ _
  have hW₂ : IsOpen W₂ := trialCap_isOpen_eBall _ _
  have hΩt : volume Ω ≠ ∞ := volume_eBall_ne_top _ _
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩt
  have hM₂ : volume.restrict W₂ ≤ volume.restrict Ω := Measure.restrict_mono_set _ h2Ω
  have hM₁ : volume.restrict W₁ ≤ volume.restrict Ω :=
    Measure.restrict_mono_set _ (hS2.trans h2Ω)
  have hq1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hq2 : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hF2 : MemVectorL2On Ω F := fun i => (hF i).mono_exponent hq2
  have hc : 2 * p.K.cEff ≤ 1 / 2 := by linarith only [p.K.cEff_le]
  -- coercivity and the operator bound off `U`
  have hboth : ∀ᵐ x ∂volume.restrict Ω, x ∉ U →
      (∀ v : Vec d, 1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (A x) v)) ∧ OpNormLe (A x) 2 := by
    filter_upwards [hnear] with x hx hxU
    exact trialCap_near_identity hc (hx hxU)
  have hAe : AEMeasurable A (volume.restrict Ω) :=
    AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => (hA.meas i j).aemeasurable
  have hAm : AEStronglyMeasurable A (volume.restrict Ω) := by
    have h : AEStronglyMeasurable (fun x => (fun i j => A x i j : Fin d → Fin d → ℝ))
        (volume.restrict Ω) :=
      (AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j =>
        (hA.meas i j).aemeasurable).aestronglyMeasurable
    exact h
  obtain ⟨w, -, hwD, -⟩ := trialCap_h10_rep hΩ hsol
  let u := w.toH1Function.restrict hW₂ h2Ω
  have hwD₂ : u.grad =ᵐ[volume.restrict W₂] dφ := ae_mono hM₂ hwD
  have heq : ∀ ψ : H10Function W₂,
      ∫ x in W₂, vecDot (matVecMul (A x) (u.grad x) + F x) (ψ.grad x) = 0 := by
    intro ψ
    refine (integral_congr_ae ?_).trans
      (Foundations.PatchCore.patch_dirichlet_pairing_restrict hΩ hW₂ h2Ω hsol ψ)
    filter_upwards [hwD₂] with x hx
    rw [hx]
  have hNear : NearIdentityOff p W₂ K₁ A := by
    refine ⟨hAm.mono_measure hM₂, ⟨M, ae_mono hM₂ hA.bound⟩, ⟨μ, hμ, ?_⟩, ?_⟩
    · filter_upwards [ae_mono hM₂ hA.coercive] with x hx v
      rw [Truncation.vecDot_matVecMul_symmPart]
      exact hx v
    · have h := ae_restrict_of_ae_restrict_of_subset (show W₂ \ K₁ ⊆ Ω from
        sdiff_subset.trans h2Ω) hnear
      filter_upwards [h, ae_restrict_mem (hW₂.measurableSet.diff hK₁)] with x hx hxm
      exact hx fun hxU => hxm.2 (hU1 hxU)
  have hFW₂ : VecMemLp (2 * d : ℕ) W₂ F := fun i => (hF i).mono_measure hM₂
  obtain ⟨-, hbound⟩ := hG p hp y S hS A F u heq n Bs₁ Bs₂ hpair hNear _
    (mem_insert _ _) hFW₂
  -- the energy bound
  have henergy : vecLpNorm 2 Ω (vecIndicator K₁ᶜ dφ) ≤ 2 * vecLpNorm 2 Ω F := by
    refine trialCap_energy_bound hΩ hμ.le hA hF2 hsol hK₁.compl ?_ ?_
    · filter_upwards [hboth] with x hx hxK
      exact (hx fun hxU => hxK (hU1 hxU)).1
    · filter_upwards [hFz] with x hx hxK
      exact hx (h12 (not_not.mp hxK))
  have hconst : ∀ r : ℝ, 0 < r → eBall y r ⊆ Ω → r ≤ 6 * S → ∀ (q : ℝ≥0∞), 1 ≤ q →
      ∀ v : Vec d → ℝ, avgLpNorm q (eBall y r) v ≤
        ENNReal.ofReal ((6 * S / r) ^ d) * avgLpNorm q Ω v := fun r hr hsub hle q hq v =>
    trialCap_avgLpNorm_ball_le hr hle hsub hq v
  let N := vecAvgLpNorm (2 * d : ℕ) Ω F
  have h3 : (6 * S / (2 * S)) ^ d = (3 : ℝ) ^ d := by
    congr 1
    field_simp
    ring
  have h6 : (6 * S / S) ^ d = (6 : ℝ) ^ d := by
    rw [mul_div_cancel_right₀ _ hS.ne']
  -- the gradient term on the double ball
  have hterm1 : vecAvgLpNorm 2 W₂ (vecIndicator K₁ᶜ u.grad) ≤
      ENNReal.ofReal ((3 : ℝ) ^ d) * (2 * N) := by
    have hae : (fun x => vecEuclideanNorm (vecIndicator K₁ᶜ u.grad x))
        =ᵐ[volume.restrict W₂] fun x => vecEuclideanNorm (vecIndicator K₁ᶜ dφ x) := by
      filter_upwards [hwD₂] with x hx
      by_cases h : x ∈ K₁ᶜ
      · simp only [vecIndicator, ite_eq_left h, hx]
      · simp only [vecIndicator, ite_eq_right h]
    have hae' : (fun x => vecEuclideanNorm (vecIndicator K₁ᶜ u.grad x))
        =ᵐ[(volume W₂)⁻¹ • volume.restrict W₂]
          fun x => vecEuclideanNorm (vecIndicator K₁ᶜ dφ x) :=
      Measure.ae_smul_measure hae _
    have h0 : vecAvgLpNorm 2 W₂ (vecIndicator K₁ᶜ u.grad) =
        avgLpNorm 2 W₂ (fun x => vecEuclideanNorm (vecIndicator K₁ᶜ dφ x)) :=
      eLpNorm_congr_ae hae'
    rw [h0]
    refine (hconst (2 * S) (by positivity) h2Ω (by linarith only [hS]) 2 one_le_two _).trans ?_
    rw [h3]
    refine mul_le_mul_right ?_ _
    have hplain : avgLpNorm 2 Ω (fun x => vecEuclideanNorm (vecIndicator K₁ᶜ dφ x)) ≤
        2 * avgLpNorm 2 Ω (fun x => vecEuclideanNorm (F x)) := by
      rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hΩt,
        PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hΩt, mul_left_comm]
      exact mul_le_mul_right henergy _
    refine hplain.trans (mul_le_mul_right ?_ _)
    exact PoincareForms.avgLpNorm_mono_exponent hq2 (volume_eBall_pos z (by positivity)).bot_lt
      hΩt.lt_top _
  -- the source term on the double ball
  have hterm2 : avgLpNorm (2 * d : ℕ) W₂ (sourceSize A F) ≤
      ENNReal.ofReal ((3 : ℝ) ^ d) * (ENNReal.ofReal (Real.sqrt 2) * N) := by
    have hsize : ∀ᵐ x ∂volume.restrict W₂,
        sourceSize A F x ≤ Real.sqrt 2 * vecEuclideanNorm (F x) := by
      filter_upwards [ae_mono hM₂ hboth, ae_mono hM₂ hFz] with x hx hz
      by_cases hF0 : F x = 0
      · have h0 : sourceSize A F x = 0 := by
          unfold sourceSize
          rw [hF0]
          simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Real.sqrt_zero]
        rw [h0]
        exact mul_nonneg (Real.sqrt_nonneg _) (vecEuclideanNorm_nonneg _)
      · have hxU : x ∉ U := fun hxU => hF0 (hz (h12 (hU1 hxU)))
        have h := Truncation.fluxMagnitude_le (c := 1 / 2) (by norm_num) (a := A x)
          (fun v => by
            rw [Truncation.vecDot_matVecMul_symmPart]
            exact (hx hxU).1 v) (F x)
        have hs : (Real.sqrt (1 / 2))⁻¹ = Real.sqrt 2 := by
          rw [one_div, Real.sqrt_inv, inv_inv]
        rw [hs] at h
        exact h
    have hsize' : ∀ᵐ x ∂(volume W₂)⁻¹ • volume.restrict W₂,
        sourceSize A F x ≤ Real.sqrt 2 * vecEuclideanNorm (F x) :=
      Measure.ae_smul_measure hsize _
    have hsm : AEStronglyMeasurable (sourceSize A F)
        ((volume W₂)⁻¹ • volume.restrict W₂) := by
      have hFm : AEStronglyMeasurable F (volume.restrict W₂) :=
        (AEMeasurable.of_eval fun j => (hFW₂ j).aemeasurable).aestronglyMeasurable
      have hell : ∀ᵐ x ∂volume.restrict W₂, ∀ v : Vec d,
          μ * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v) := by
        filter_upwards [ae_mono hM₂ hA.coercive] with x hx v
        rw [Truncation.vecDot_matVecMul_symmPart]
        exact hx v
      have hFn : MemLp (fun x => vecEuclideanNorm (F x)) ((2 * d : ℕ) : ℝ≥0∞)
          (volume.restrict W₂) :=
        GradMemLpOn.memLp_vecEuclideanNorm
          (show GradMemLpOn W₂ ((2 * d : ℕ) : ℝ≥0∞) F from hFW₂)
      have h := Truncation.memLp_fluxMagnitude hμ (hAe.mono_measure hM₂) hFm hFn hell
      exact h.aestronglyMeasurable.smul_measure _
    have h1 : avgLpNorm (2 * d : ℕ) W₂ (sourceSize A F) ≤
        ENNReal.ofReal (Real.sqrt 2) *
          avgLpNorm (2 * d : ℕ) W₂ (fun x => vecEuclideanNorm (F x)) := by
      unfold avgLpNorm
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hsm (hsize'.mono fun x hx => ?_) _
      rw [Real.norm_of_nonneg (show 0 ≤ sourceSize A F x from Real.sqrt_nonneg _),
        Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact hx
    refine h1.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    have h2 := hconst (2 * S) (by positivity) h2Ω (by linarith only [hS]) _ hq1
      (fun x => vecEuclideanNorm (F x))
    rwa [h3] at h2
  have hgrad : vecAvgLpNorm (2 * d : ℕ) W₁ (vecIndicator K₂ᶜ u.grad) ≤
      ENNReal.ofReal (κ.C * (3 : ℝ) ^ d * (2 + Real.sqrt 2)) * N := by
    refine hbound.trans ((mul_le_mul_right (add_le_add hterm1 hterm2) _).trans_eq ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg hκ.le (by positivity)), ENNReal.ofReal_mul hκ.le,
      ENNReal.ofReal_add zero_le_two (Real.sqrt_nonneg _), ENNReal.ofReal_ofNat]
    ring
  -- assemble `q = F + A ∇φ` on `B_S(y)`
  let ν := (volume W₁)⁻¹ • volume.restrict W₁
  let f := fun x => vecEuclideanNorm (F x)
  let g := fun x => vecEuclideanNorm (vecIndicator K₂ᶜ u.grad x)
  let Q := fun x => vecEuclideanNorm
    (vecIndicator K₂ᶜ (fun x => F x + matVecMul (A x) (dφ x)) x)
  have hWW : W₁ ⊆ W₂ := hS2
  have hFW₁ : VecMemLp (2 * d : ℕ) W₁ F := fun i => (hF i).mono_measure hM₁
  have hfm : AEStronglyMeasurable f ν :=
    (GradMemLpOn.memLp_vecEuclideanNorm
      (show GradMemLpOn W₁ ((2 * d : ℕ) : ℝ≥0∞) F from hFW₁)).aestronglyMeasurable.smul_measure _
  have hdφm : AEStronglyMeasurable dφ (volume.restrict W₁) := by
    have h : AEStronglyMeasurable w.toH1Function.grad (volume.restrict Ω) :=
      (AEMeasurable.of_eval fun j =>
        (w.toH1Function.gradMemL2 j).aemeasurable).aestronglyMeasurable
    exact (h.congr hwD).mono_measure hM₁
  have hum : AEStronglyMeasurable u.grad (volume.restrict W₁) :=
    hdφm.congr (Filter.EventuallyEq.symm
      (show u.grad =ᵐ[volume.restrict W₁] dφ from
        ae_mono (Measure.restrict_mono_set _ hWW) hwD₂))
  have hgm : AEStronglyMeasurable g ν := by
    have he : vecIndicator K₂ᶜ u.grad = K₂ᶜ.indicator u.grad := by
      funext x
      by_cases hx : x ∈ K₂ᶜ
      · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
      · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx]
    have h : AEStronglyMeasurable (vecIndicator K₂ᶜ u.grad) (volume.restrict W₁) := by
      rw [he]
      exact hum.indicator hK₂.compl
    exact (continuous_vecEuclideanNorm.comp_aestronglyMeasurable h).smul_measure _
  have hQm0 : AEStronglyMeasurable Q (volume.restrict W₁) := by
    have hFm : AEStronglyMeasurable F (volume.restrict W₁) :=
      (AEMeasurable.of_eval fun j => (hFW₁ j).aemeasurable).aestronglyMeasurable
    have hprod : AEStronglyMeasurable (fun x => matVecMul (A x) (dφ x))
        (volume.restrict W₁) := by
      have hc : Continuous fun q : Mat d × Vec d => matVecMul q.1 q.2 :=
        continuous_fst.matrix_mulVec continuous_snd
      exact hc.comp_aestronglyMeasurable ((hAm.mono_measure hM₁).prodMk hdφm)
    have he : vecIndicator K₂ᶜ (fun x => F x + matVecMul (A x) (dφ x)) =
        K₂ᶜ.indicator (fun x => F x + matVecMul (A x) (dφ x)) := by
      funext x
      by_cases hx : x ∈ K₂ᶜ
      · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
      · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx]
    have h : AEStronglyMeasurable
        (vecIndicator K₂ᶜ (fun x => F x + matVecMul (A x) (dφ x))) (volume.restrict W₁) := by
      rw [he]
      exact (hFm.add hprod).indicator hK₂.compl
    exact continuous_vecEuclideanNorm.comp_aestronglyMeasurable h
  have hQm : AEStronglyMeasurable Q ν := hQm0.smul_measure _
  refine ⟨hQm0, ?_⟩
  have hpt : ∀ᵐ x ∂volume.restrict W₁, Q x ≤ f x + 2 * g x := by
    filter_upwards [ae_mono hM₁ hboth, ae_mono (Measure.restrict_mono_set _ hWW) hwD₂]
      with x hx hux
    have hf0 : 0 ≤ f x := vecEuclideanNorm_nonneg _
    have hg0 : 0 ≤ g x := vecEuclideanNorm_nonneg _
    by_cases hxK : x ∈ K₂ᶜ
    · have hxU : x ∉ U := fun hxU => hxK (h12 (hU1 hxU))
      have hQx : Q x = vecEuclideanNorm (F x + matVecMul (A x) (dφ x)) := by
        simp only [Q, vecIndicator, ite_eq_left hxK]
      have hgx : g x = vecEuclideanNorm (dφ x) := by
        simp only [g, vecIndicator, ite_eq_left hxK, hux]
      rw [hQx, hgx]
      exact (vecEuclideanNorm_add_le _ _).trans (add_le_add_right ((hx hxU).2 (dφ x)) _)
    · have hQx : Q x = 0 := by
        simp only [Q, vecIndicator, ite_eq_right hxK, vecEuclideanNorm_eq_zero_iff]
      rw [hQx]
      linarith only [hf0, hg0]
  have hQle : eLpNorm Q (2 * d : ℕ) ν ≤ eLpNorm (f + (2 : ℝ) • g) (2 * d : ℕ) ν := by
    refine eLpNorm_mono_ae_real hQm ?_
    refine (Measure.ae_smul_measure hpt _).mono fun x hx => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ Q x from vecEuclideanNorm_nonneg _)]
    exact hx
  have hsum := hQle.trans (eLpNorm_add_le (f := f) (g := (2 : ℝ) • g) (μ := ν) hq1)
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal zero_le_two, ENNReal.ofReal_ofNat] at hsum
  have hfN : eLpNorm f (2 * d : ℕ) ν ≤ ENNReal.ofReal ((6 : ℝ) ^ d) * N := by
    have h := hconst S hS (hS2.trans h2Ω) (by linarith only [hS]) _ hq1 f
    rwa [h6] at h
  change eLpNorm Q (2 * d : ℕ) ν ≤ ENNReal.ofReal C * N
  refine hsum.trans ((add_le_add hfN (mul_le_mul_right hgrad _)).trans_eq ?_)
  simp only [C]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat]
  ring

end IsotropicDrift.Construction

end
