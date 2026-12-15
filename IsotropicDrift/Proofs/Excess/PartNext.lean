/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Excess.StepNext
import IsotropicDrift.Proofs.Excess.Comparison
import IsotropicDrift.Proofs.Excess.StageResidual
import IsotropicDrift.Proofs.Excess.StageS2
import IsotropicDrift.Proofs.Excess.ResidualMeas
import IsotropicDrift.Proofs.Excess.CoefficientData
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Params.Exponents

/-! # Part (i) of Proposition `p.energy` (Section 12) -/

public section

open MeasureTheory Set PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {ω : Realization d} {n : ℕ}
  {z : Fin d → ℤ} {Cu CI A B CE CG : ℝ}

/-- The excess on a cube of side `r_{n+1}`, from the cited statements at this step and the
contraction estimate `p.contraction.step`(b) on the cube. -/
theorem StageData.excess_next (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth (2 * |CI|))
    (hC : CubeConstants p A Cu CI) (hV : VolumeConstants p A CE CG)
    (hF : FacesInstance CE CG p.S) (hM : MarkedInstance p.S) (hL : GaugeInstance p.E p.S)
    (y : Fin d → ℤ)
    (hQ : cube (latticePoint y) (p.S.r (n + 1)) ⊆
      cube (latticePoint z) (4 * p.S.r (n + 1)))
    (hcontr : ExcessAtMost (cube (latticePoint y) (p.S.r (n + 1)))
      (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
        (cube (latticePoint y) (p.S.r (n + 1))))
      (run.sigma (n + 1)) (p.S.eps (n + 1) / 8)) :
    ExcessAtMost (cube (latticePoint y) (p.S.r (n + 1)))
      (cubeCoeff p.K (holes p (run.state (n + 1) ω).labels) (run.state (n + 1) ω) ω
        (run.sigma (n + 1)) (cube (latticePoint y) (p.S.r (n + 1))))
      (run.sigma (n + 1)) (p.S.eps (n + 1)) := by
  set T := p.S.r (n + 1) with hT
  set r := p.S.r n with hr
  set τ := p.K.tau p.α with hτdef
  set Q := cube (latticePoint y) T with hQdef
  have hτ : 0 < τ := p.K.tau_pos p.S.one_lt_alpha
  have hr1 : 1 ≤ r := scale_one_le_r p.S n
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hT0 : 0 < T := scale_r_pos p.S _
  have hσ := D.sigma_next
  have hc := p.K.cEff_le
  obtain ⟨hσ1, hσ2⟩ := abs_le.mp hσ
  have hσlo : 1 / 2 ≤ run.sigma (n + 1) := by linarith only [hσ1, hc]
  have hσhi : run.sigma (n + 1) ≤ 2 := by linarith only [hσ2, hc]
  have hσ0 : 0 < run.sigma (n + 1) := lt_of_lt_of_le (by norm_num) hσlo
  obtain ⟨w, hw, _, _, hflat, hflatU, hflatm, hcomp⟩ := D.comparison hd hG hS hC hF hM hL
    (latticePoint y) hT0 le_rfl hQ hσlo hσhi
  have hCGp := D.isCGData hd hC.contrast.lam (Or.inr rfl) (latticePoint y) hT0 hσ0
  obtain ⟨Aplus, hAplus⟩ := exists_isCoarseGrainedMatrix_of_isCGData hCGp
  obtain ⟨Xv, hXv0, hXv, hvolF⟩ := D.volume_next hd hG hS hC hV (latticePoint y) hQ
  have hvolQ : volume Q = ENNReal.ofReal (T ^ d) := by
    rw [hQdef, DriftLimit.volume_cube, ENNReal.ofReal_pow hT0.le]
  have homega := volume_term_le (e := 1.44 * τ) (e' := 1.2 * τ) hd hT0 hvolQ hvolF hr1
    hXv0 hXv (by linarith only [hτ]) (by linarith only [hτ])
  have hvalue := D.value_next hd (latticePoint y) w hw hflat hflatU hflatm
  have heps : 0 ≤ p.S.eps n := div_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num)
  -- the stage-`n` residual
  have hres : eLpNorm ((Q \ stageF p run ω n Q).indicator fun x =>
        vecEuclideanNorm ((run.state n ω).residual ω (p.S.m n) x)) (d : ℕ)
        (volume.restrict Q) ≤
      ENNReal.ofReal (p.S.eps n * p.S.bigL n ^ (-(1 / 4 : ℝ))) := by
    have hQo : IsOpen Q := DriftLimit.isOpen_cube _ _
    have hseed : IsClosed (stageSeed p run ω n Q) := by
      have hQb : Bornology.IsBounded Q := by
        rw [hQdef, Foundations.PoincareForms.cube_eq_metric_ball _ hT0]
        exact Metric.isBounded_ball
      exact D.isClosed_stepSeed hd hG hS hC.seed hQb hQ (stripW p n)
    have hFc : IsClosed (stageF p run ω n Q) :=
      (hM (n + 1) _ D.admissible _ hseed).1.inter isClosed_closure
    have hDm : MeasurableSet (Q \ stageF p run ω n Q) := (hQo.sdiff hFc).measurableSet
    have h := stage_residual_next_side (D.ind n le_rfl) (by omega : 0 < d) D.realize y
      (D := Q \ stageF p run ω n Q) sdiff_subset
      (isOpen_pendingMaterial p _ _).measurableSet
      (Set.disjoint_left.mpr fun x hx => notMem_pendingMaterial hx (Or.inl rfl))
      (fun v hv => D.good_of_tile_meets hd hG hQ v hv)
      (aestronglyMeasurable_residual D.realize
        (D.isRun.state_representative n (Nat.le_succ n) ω) (p.S.m n))
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hDm, Measure.restrict_restrict hDm,
      inter_eq_left.mpr sdiff_subset]
    exact h
  have hLpos : 0 < p.S.bigL n := div_pos (scale_r_pos p.S _) hr0
  have hLlow : r ^ (τ / 2) ≤ p.S.bigL n := (le_div_iff₀ hr0).mpr (scale_T_bounds hS n).1
  have hL1 : 1 ≤ p.S.bigL n := (Real.one_le_rpow hr1 (by positivity)).trans hLlow
  set res := p.S.eps n * p.S.bigL n ^ (-(1 / 4 : ℝ)) with hresdef
  have hres0 : 0 ≤ res := mul_nonneg heps (Real.rpow_nonneg hLpos.le _)
  have hres5 : p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ)) ≤ res :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) heps
  have hresid : 80 * r ^ p.K.delta1 p.α *
      (res + p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ))) ≤
      r ^ (2 * p.K.delta1 p.α - τ / 8) * p.S.eps n := by
    have h160 : 160 ≤ r ^ p.K.delta1 p.α := by
      refine scale_const_le hS n hV.resid ?_
      rw [p.K.delta1_eq]
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      exact div_le_div_of_nonneg_left hτ.le (by positivity) (by linarith only [hd0])
    have hLq : p.S.bigL n ^ (-(1 / 4 : ℝ)) ≤ r ^ (-(τ / 8)) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 _) hLlow
        (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
      rw [← Real.rpow_mul hr0.le] at h
      refine h.trans_eq ?_
      congr 1
      ring
    have hδ0 := Real.rpow_nonneg hr0.le (p.K.delta1 p.α)
    have h1 : 80 * r ^ p.K.delta1 p.α * (res + p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ))) ≤
        r ^ p.K.delta1 p.α * (160 * res) := by
      have h := mul_le_mul_of_nonneg_left (add_le_add_right hres5 res)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 80) hδ0)
      linarith only [h]
    have h2 : 160 * res ≤ r ^ p.K.delta1 p.α * (p.S.eps n * r ^ (-(τ / 8))) :=
      mul_le_mul h160 (mul_le_mul_of_nonneg_left hLq heps) hres0 hδ0
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hδ0).trans_eq ?_)
    rw [show 2 * p.K.delta1 p.α - τ / 8 =
      p.K.delta1 p.α + p.K.delta1 p.α + -(τ / 8) by ring,
      Real.rpow_add hr0, Real.rpow_add hr0]
    ring
  -- assembly of the error
  set Bsum := r ^ (-(1.2 * τ)) + 2 * r ^ (-τ / 2) * p.S.eps n +
    2 * |CI| * r ^ (-(2.55 * τ)) + r ^ (2 * p.K.delta1 p.α - τ / 8) * p.S.eps n with hBsum
  have hB0 : 0 ≤ Bsum := by
    have h1 := Real.rpow_nonneg hr0.le (-(1.2 * τ))
    have h2 := Real.rpow_nonneg hr0.le (-τ / 2)
    have h3 := Real.rpow_nonneg hr0.le (-(2.55 * τ))
    have h4 := Real.rpow_nonneg hr0.le (2 * p.K.delta1 p.α - τ / 8)
    positivity
  set factor := p.E.cDepth ^ (n + 2) * faceM CE CG ^ 2 with hfactor
  have hf0 : 0 ≤ factor :=
    mul_nonneg (pow_nonneg (zero_le_one.trans p.E.one_le_cDepth) _) (sq_nonneg _)
  have hbudget : factor * Bsum ≤ p.S.eps (n + 1) / 2 := by
    have h := depth_faceM_le (CE := CE) (CG := CG) hd hS hV n
    refine (mul_le_mul_of_nonneg_right h hB0).trans ?_
    exact hS.payNext n
  refine next_side_excess_of_gauge_bound (K := p.K) (α := p.α) p.S n (y := latticePoint y)
    (R := T) hT0 hσ0 hCGp hAplus hcontr hf0 hB0 hbudget
    (cost := ENNReal.ofReal
        (((volume (stageF p run ω n Q)).toReal / (volume Q).toReal) ^
          (1 - 1 / (2 * (d : ℝ)))) +
      (ENNReal.ofReal (2 * (r ^ (-τ / 2) * p.S.eps n)) +
        2 * avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q
          ((stageFlat p run ω n Q).indicator fun x =>
            |(RepairCtx.ofRun p (good p kit run) run ω).gAll n w x - 1| +
              matOpNorm ((RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x))) +
      ENNReal.ofReal (80 * r ^ p.K.delta1 p.α) *
        (eLpNorm ((Q \ stageF p run ω n Q).indicator fun x =>
            vecEuclideanNorm ((run.state n ω).residual ω (p.S.m n) x)) (d : ℕ)
            (volume.restrict Q) +
          ENNReal.ofReal (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ))))) ?_
    (fun Aminus hAminus u v => ?_)
  swap
  · have h := hcomp Aplus Aminus hAplus hAminus u v
    refine h.trans_eq ?_
    rfl
  have h1 := Real.rpow_nonneg hr0.le (-(1.2 * τ))
  have h2 : 0 ≤ 2 * (r ^ (-τ / 2) * p.S.eps n) :=
    mul_nonneg two_pos.le (mul_nonneg (Real.rpow_nonneg hr0.le _) heps)
  have h3 : 0 ≤ |CI| * r ^ (-(2.55 * τ)) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hr0.le _)
  have h4 : 0 ≤ r ^ (2 * p.K.delta1 p.α - τ / 8) * p.S.eps n :=
    mul_nonneg (Real.rpow_nonneg hr0.le _) heps
  have hsplit : Bsum = r ^ (-(1.2 * τ)) +
      (2 * (r ^ (-τ / 2) * p.S.eps n) + 2 * (|CI| * r ^ (-(2.55 * τ)))) +
      r ^ (2 * p.K.delta1 p.α - τ / 8) * p.S.eps n := by
    rw [hBsum]
    ring
  rw [hsplit, ENNReal.ofReal_add (add_nonneg h1 (add_nonneg h2
    (mul_nonneg two_pos.le h3))) h4, ENNReal.ofReal_add h1
    (add_nonneg h2 (mul_nonneg two_pos.le h3)), ENNReal.ofReal_add h2
    (mul_nonneg two_pos.le h3)]
  refine add_le_add (add_le_add (ENNReal.ofReal_le_ofReal homega)
    (add_le_add le_rfl ?_)) ?_
  · rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hvalue _
  · refine (mul_le_mul_right (add_le_add hres le_rfl) _).trans ?_
    rw [← ENNReal.ofReal_add hres0
      (mul_nonneg heps (Real.rpow_nonneg hLpos.le _)),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg hr0.le _))]
    exact ENNReal.ofReal_le_ofReal hresid

end IsotropicDrift.Construction

end
