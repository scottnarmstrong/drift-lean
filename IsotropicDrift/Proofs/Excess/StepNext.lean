/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Excess.StageApplication
public import IsotropicDrift.Frozen.Defs.ExcessAtMost
import IsotropicDrift.Proofs.Excess.Comparison
import IsotropicDrift.Proofs.Excess.StageResidual
import IsotropicDrift.Proofs.Excess.StageS2
import IsotropicDrift.Proofs.Excess.ResidualMeas
import IsotropicDrift.Proofs.Excess.CoefficientData
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Proofs.ContractionStep.Stopping

/-! # Step 4: the excess on the cubes of side `r_{n+1}` (Section 12) -/

public section

open MeasureTheory Set PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {ω : Realization d} {n : ℕ}
  {z : Fin d → ℤ} {Cu CI A B cNext CE CG : ℝ}

/-- The constants of the volume counts of Steps 4 and 5, and of `Λ_{n+1} M²`. -/
structure VolumeConstants (p : ConstructionParams d) (A CE CG : ℝ) : Prop where
  strip : 45 * (d : ℝ) ≤ A
  owners : 27 * (4000 * Real.sqrt d + 4000) ^ d * capConst p ^ (d + 1) ≤ A
  labels : 945 * (3000 : ℝ) ^ d * capConst p ^ 1 ≤ A
  face : faceM CE CG ^ 2 ≤ A
  resid : 160 ≤ A

/-- `Λ_{n+1} M² ≤ r^{τ/100}` (Section 12). -/
theorem depth_faceM_le (hd : 3 ≤ d) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hV : VolumeConstants p A CE CG) (n : ℕ) :
    p.E.cDepth ^ (n + 2) * faceM CE CG ^ 2 ≤ p.S.r n ^ (p.K.tau p.α / 100) := by
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hr1 := scale_one_le_r p.S n
  have hr0 := scale_r_pos p.S n
  have hC := p.E.one_le_cDepth
  have h1 : p.E.cDepth ^ (n + 2) ≤
      p.S.r n ^ (p.K.tau p.α / 1000) * p.S.r n ^ (p.K.tau p.α / 1000) := by
    have h2 : p.E.cDepth ^ (n + 2) ≤ p.E.cDepth ^ (n + 1) * p.E.cDepth ^ (n + 1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hC (by omega)
    exact h2.trans (mul_le_mul (hS.depth n) (hS.depth n)
      (pow_nonneg (zero_le_one.trans hC) _) (Real.rpow_nonneg hr0.le _))
  have h2 : faceM CE CG ^ 2 ≤ p.S.r n ^ (p.K.tau p.α / 1000) :=
    scale_const_le hS n hV.face (tau_div_le hd hτ.le (by linarith only [hτ]))
  refine (mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hr0.le _)
    (Real.rpow_nonneg hr0.le _))).trans ?_
  rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
  exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])

/-- From a bound on the volume fraction of `F` to the volume term of `e.lemmaS`. -/
theorem volume_term_le {F Q : Set (Vec d)} {ℓ r X e e' : ℝ} (hd : 3 ≤ d) (hℓ : 0 < ℓ)
    (hQ : volume Q = ENNReal.ofReal (ℓ ^ d)) (hF : volume F ≤ ENNReal.ofReal (X * ℓ ^ d))
    (hr : 1 ≤ r) (hX0 : 0 ≤ X) (hX : X ≤ r ^ (-e)) (he : e' ≤ e * (5 / 6))
    (he0 : 0 ≤ e) :
    ((volume F).toReal / (volume Q).toReal) ^ (1 - 1 / (2 * (d : ℝ))) ≤ r ^ (-e') := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hℓd : 0 < ℓ ^ d := pow_pos hℓ d
  have hratio : (volume F).toReal / (volume Q).toReal ≤ X := by
    rw [hQ, ENNReal.toReal_ofReal hℓd.le]
    refine (div_le_iff₀ hℓd).mpr ?_
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hF
    rwa [ENNReal.toReal_ofReal (mul_nonneg hX0 hℓd.le)] at h
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp : (5 / 6 : ℝ) ≤ 1 - 1 / (2 * (d : ℝ)) := by
    have h : 1 / (2 * (d : ℝ)) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hd'])
    linarith only [h]
  have h0 : 0 ≤ (volume F).toReal / (volume Q).toReal :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine (Real.rpow_le_rpow h0 (hratio.trans hX) (le_trans (by norm_num) hexp)).trans ?_
  rw [← Real.rpow_mul hr0.le]
  refine Real.rpow_le_rpow_of_exponent_le hr ?_
  have h := mul_le_mul_of_nonneg_left hexp he0
  linarith only [h, he]

/-- Section 12: the volume fraction of `F` on a cube of side `T` is at most `r^{-1.44 τ}`. -/
theorem StageData.volume_next (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hC : CubeConstants p A Cu CI) (hV : VolumeConstants p A CE CG) (y : Vec d)
    (hQ : cube y (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1))) :
    ∃ Xv : ℝ, 0 ≤ Xv ∧ Xv ≤ p.S.r n ^ (-(1.44 * p.K.tau p.α)) ∧
      volume (stageF p run ω n (cube y (p.S.r (n + 1)))) ≤
        ENNReal.ofReal (Xv * p.S.r (n + 1) ^ d) := by
  set T := p.S.r (n + 1) with hT
  set r := p.S.r n with hr
  set τ := p.K.tau p.α with hτdef
  have hτ : 0 < τ := p.K.tau_pos p.S.one_lt_alpha
  have hτm : τ ≤ 1 / 128 := (p.K.tau_bounds (α := p.α)).1
  have hr1 : 1 ≤ r := scale_one_le_r p.S n
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hT0 : 0 < T := scale_r_pos p.S _
  have hTlow : r ^ (1 + τ / 2) ≤ T := by
    have h := (scale_T_bounds hS n).1
    rw [add_comm, Real.rpow_add hr0, Real.rpow_one]
    exact h
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdiv {a e : ℝ} (ha : 0 ≤ a) (h : a ≤ r ^ e) :
      a / T ≤ r ^ (e - (1 + τ / 2)) := by
    rw [Real.rpow_sub hr0]
    exact (div_le_div_of_nonneg_left ha (Real.rpow_pos_of_pos hr0 _) hTlow).trans
      (div_le_div_of_nonneg_right h (Real.rpow_nonneg hr0.le _))
  have hw0 : 0 < stripW p n := Real.rpow_pos_of_pos hr0 _
  have hb := rBar_pos p n
  have h5 : 5 * stripW p n ≤ T := by
    have h1 : 45 * (d : ℝ) ≤ r ^ (2.24 * τ) :=
      scale_const_le hS n hV.strip (tau_div_le hd hτ.le (by linarith only [hτ]))
    have h2 := mul_le_mul_of_nonneg_right h1 hw0.le
    unfold stripW at h2 ⊢
    rw [← hr, ← hτdef, ← Real.rpow_add hr0] at h2
    have h3 : r ^ (2.24 * τ + (1 - 1.74 * τ)) = r ^ (1 + τ / 2) := by
      congr 1
      ring
    rw [h3] at h2
    refine le_trans ?_ (h2.trans hTlow)
    exact mul_le_mul_of_nonneg_right (by linarith only [hd'])
      (Real.rpow_nonneg hr0.le _)
  obtain ⟨O, c, hOcard, hO⟩ := D.exists_owners hd hG hS hC.seed hQ
  set N := p.S.capN (n + 8) with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast capN_pos hd p.S (n + 8)
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    rw [one_pow]
    exact_mod_cast (show 1 ≤ d by omega)
  set R := 2.2 * (262 * Real.sqrt d * (N : ℝ) * r) + 40 * rBar p n with hR
  have haRad : ∀ h ≤ n, (RepairCtx.ofRun p (good p kit run) run ω).aRad h ≤
      262 * Real.sqrt d * (N : ℝ) * r := by
    intro h hh
    have h1 : p.S.capN (h + 8) ≤ N :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left
        (by exact_mod_cast excess_scale_m_mono p.S (show h + 8 + 1 ≤ n + 8 + 1 by omega))
        (cSharp_nonneg p))
    change 262 * Real.sqrt d * (p.S.capN (h + 8) : ℝ) * p.S.r h ≤ _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by positivity))
      (scale_r_mono p.S hh) (scale_r_pos p.S h).le (by positivity)
  have hR0 : 0 ≤ R := by
    rw [hR]
    have : 0 ≤ 262 * Real.sqrt d * (N : ℝ) * r := by positivity
    linarith only [this, hb]
  have h216 : (216 : ℝ) ≤ A := by
    have h5 : (216 : ℝ) ≤ 945 * 3000 ^ d * capConst p ^ 1 := by
      have h6 : (1 : ℝ) ≤ 3000 ^ d := one_le_pow₀ (by norm_num)
      have h7 := one_le_capConst p
      rw [pow_one]
      have h8 := mul_le_mul h6 h7 zero_le_one (zero_le_one.trans h6)
      linarith only [h8]
    exact h5.trans hV.labels
  have hvol := D.volume_marked_le (y := y) (ℓ := T) (R := R) hd hS h216
    (le_trans (by norm_num) hC.seed.twenty) hT0 le_rfl hR0 h5 O c (by
      intro s hs' e he hmeet u hu _
      obtain ⟨hown, hdate, _, hsub⟩ := hO s hs' e he hmeet
      refine Or.inr ⟨e.owner, hown, ?_⟩
      refine (hsub hu).trans ?_
      rw [hR]
      exact add_le_add (mul_le_mul_of_nonneg_left (haRad _ (by omega)) (by norm_num)) le_rfl)
  refine ⟨_, ?_, ?_, hvol⟩
  · have h1 : 0 ≤ 5 * (d : ℝ) * stripW p n / T :=
      div_nonneg (mul_nonneg (by positivity) hw0.le) hT0.le
    have h2 : 0 ≤ (R + 38 * rBar p n) := by linarith only [hR0, hb]
    positivity
  -- the three terms
  have hbT : rBar p n / T ≤ 3 * r ^ (-(2.25 * τ)) := by
    unfold rBar
    rw [← hr, ← hτdef, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (hdiv (Real.rpow_nonneg hr0.le _) le_rfl).trans_eq ?_
    congr 1
    ring
  have hstrip : 5 * (d : ℝ) * stripW p n / T ≤ r ^ (-(1.44 * τ)) / 3 := by
    have h1 : stripW p n / T ≤ r ^ (-(2.24 * τ)) := by
      unfold stripW
      rw [← hr, ← hτdef]
      refine (hdiv (Real.rpow_nonneg hr0.le _) le_rfl).trans_eq ?_
      congr 1
      ring
    have h2 : 15 * (d : ℝ) ≤ r ^ (0.8 * τ) :=
      scale_const_le hS n (le_trans (by linarith only [hd']) hV.strip)
        (tau_div_le hd hτ.le (by linarith only [hτ]))
    have h3 := mul_le_mul h2 h1 (div_nonneg hw0.le hT0.le) (Real.rpow_nonneg hr0.le _)
    rw [← Real.rpow_add hr0, show 0.8 * τ + -(2.24 * τ) = -(1.44 * τ) by ring] at h3
    rw [mul_div_assoc]
    linarith only [h3]
  have howners : (O.card : ℝ) * (2 * (R + 38 * rBar p n) / T) ^ d ≤
      r ^ (-(1.44 * τ)) / 3 := by
    set C := 4000 * Real.sqrt d + 4000 with hCdef
    have h1 : 2 * (R + 38 * rBar p n) / T ≤ C * N * r ^ (-(τ / 2)) := by
      have hb3 : rBar p n ≤ 3 * r := by
        unfold rBar
        rw [← hr, ← hτdef]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        conv_rhs => rw [← Real.rpow_one r]
        exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
      have h2 : 2 * (R + 38 * rBar p n) ≤ C * N * r := by
        have h3 : r ≤ (N : ℝ) * r := le_mul_of_one_le_left hr0.le hN1
        have h4 : 0 ≤ Real.sqrt d * ((N : ℝ) * r) := by positivity
        rw [hR, hCdef]
        linarith only [h3, h4, hb3, hr0]
      have h3 : r / T ≤ r ^ (-(τ / 2)) := by
        refine (hdiv hr0.le (Real.rpow_one r).symm.le).trans_eq ?_
        congr 1
        ring
      refine (div_le_div_of_nonneg_right h2 hT0.le).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h0 : 0 ≤ 2 * (R + 38 * rBar p n) / T :=
      div_nonneg (by linarith only [hR0, hb]) hT0.le
    have h2 : (2 * (R + 38 * rBar p n) / T) ^ d ≤
        C ^ d * (N : ℝ) ^ d * r ^ (-(1.5 * τ)) := by
      refine (pow_le_pow_left₀ h0 h1 d).trans ?_
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hr0.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
        (by positivity)
      have h := mul_le_mul_of_nonneg_left hd' (show 0 ≤ τ / 2 by linarith only [hτ])
      linarith only [h]
    have h3 : 27 * C ^ d * (N : ℝ) ^ (d + 1) ≤ r ^ (0.06 * τ) := by
      refine (scale_capN_pow_le hS n (k := d + 1) (by omega) (c := 27 * C ^ d)
        (by positivity) hV.owners).trans (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
      refine (tau_div_le hd hτ.le (s := 0.06 * τ) (by linarith only [hτ]))
    have hOc : (O.card : ℝ) ≤ 9 * N := by exact_mod_cast hOcard
    have h4 := mul_le_mul hOc h2 (pow_nonneg h0 d) (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr0.le (-(1.5 * τ)))
    rw [← Real.rpow_add hr0, show 0.06 * τ + -(1.5 * τ) = -(1.44 * τ) by ring] at h5
    have h6 : 9 * (N : ℝ) * (C ^ d * (N : ℝ) ^ d * r ^ (-(1.5 * τ))) =
        (27 * C ^ d * (N : ℝ) ^ (d + 1) * r ^ (-(1.5 * τ))) / 3 := by
      rw [pow_succ]
      ring
    rw [h6] at h4
    linarith only [h4, h5]
  have hlabels : ((3 ^ d * (105 * N) : ℕ) : ℝ) * (100 * rBar p n / T) ^ d ≤
      r ^ (-(1.44 * τ)) / 3 := by
    have h1 : 100 * rBar p n / T ≤ 1000 * r ^ (-(2.25 * τ)) := by
      rw [mul_div_assoc]
      have h := mul_le_mul_of_nonneg_left hbT (by norm_num : (0 : ℝ) ≤ 100)
      refine h.trans ?_
      have h0 := Real.rpow_nonneg hr0.le (-(2.25 * τ))
      linarith only [h0]
    have h0 : 0 ≤ 100 * rBar p n / T := div_nonneg (by linarith only [hb]) hT0.le
    have h2 : (100 * rBar p n / T) ^ d ≤ 1000 ^ d * r ^ (-(1.5 * τ)) := by
      refine (pow_le_pow_left₀ h0 h1 d).trans ?_
      rw [mul_pow, ← Real.rpow_mul_natCast hr0.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
        (by positivity)
      have h := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 2.25 * τ by linarith only [hτ])
      linarith only [h, hτ]
    have h3 : 945 * (3000 : ℝ) ^ d * (N : ℝ) ^ 1 ≤ r ^ (0.06 * τ) := by
      refine (scale_capN_pow_le hS n (k := 1) (by omega) (c := 945 * (3000 : ℝ) ^ d)
        (by positivity) hV.labels).trans (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
      exact tau_div_le hd hτ.le (s := 0.06 * τ) (by linarith only [hτ])
    rw [pow_one] at h3
    have h4 := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ ((3 ^ d * (105 * N) : ℕ) : ℝ) from Nat.cast_nonneg _)
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr0.le (-(1.5 * τ)))
    rw [← Real.rpow_add hr0, show 0.06 * τ + -(1.5 * τ) = -(1.44 * τ) by ring] at h5
    have h6 : ((3 ^ d * (105 * N) : ℕ) : ℝ) * (1000 ^ d * r ^ (-(1.5 * τ))) =
        (315 * (3000 : ℝ) ^ d * (N : ℝ) * r ^ (-(1.5 * τ))) / 3 := by
      push_cast
      rw [show (3000 : ℝ) ^ d = 3 ^ d * 1000 ^ d by
        rw [← mul_pow]; norm_num]
      ring
    rw [h6] at h4
    have h7 : 0 ≤ 945 * (3000 : ℝ) ^ d * (N : ℝ) * r ^ (-(1.5 * τ)) := by positivity
    linarith only [h4, h5, h7]
  linarith only [hstrip, howners, hlabels]

/-- Section 12: the value term on a cube of side `T`. -/
theorem StageData.value_next (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (y : Vec d) (w : GroupBall d → InstallWitness d)
    (hw : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
      (RepairCtx.ofRun p (good p kit run) run ω).IsWitness n γ (w γ))
    (hflat : stageFlat p run ω n (cube y (p.S.r (n + 1))) ⊆
      cube y (p.S.r (n + 1)) \ stageF p run ω n (cube y (p.S.r (n + 1))))
    (hU : Disjoint (stageFlat p run ω n (cube y (p.S.r (n + 1))))
      (removedSet p (n + 1) (run.state (n + 1) ω).labels))
    (hflatm : MeasurableSet (stageFlat p run ω n (cube y (p.S.r (n + 1))))) :
    avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) (cube y (p.S.r (n + 1)))
        ((stageFlat p run ω n (cube y (p.S.r (n + 1)))).indicator fun x =>
          |(RepairCtx.ofRun p (good p kit run) run ω).gAll n w x - 1| +
            matOpNorm ((RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x)) ≤
      ENNReal.ofReal (|CI| * p.S.r n ^ (-(2.55 * p.K.tau p.α))) := by
  set c := RepairCtx.ofRun p (good p kit run) run ω with hc
  set Q := cube y (p.S.r (n + 1)) with hQ
  set f : Vec d → ℝ := fun x => |c.gAll n w x - 1| + matOpNorm (c.hAddAll kit n w x) with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => add_nonneg (abs_nonneg _) (matOpNorm_nonneg' _)
  by_cases h8 : 8 ≤ n
  swap
  · have hz : (stageFlat p run ω n Q).indicator f = 0 := by
      funext x
      have hadm : ∀ γ ∈ c.admitted n, False := fun γ hγ => by
        have h9 : 9 ≤ n + 1 := hγ.1
        omega
      have hg : c.gAll n w x = 1 :=
        finprod_mem_eq_one_of_forall_eq_one fun γ hγ => (hadm γ hγ).elim
      have hh : c.hAddAll kit n w x = 0 :=
        finsum_mem_eq_zero_of_forall_eq_zero fun γ hγ => (hadm γ hγ).elim
      have h0 : f x = 0 := by
        have hn : matOpNorm (0 : Mat d) ≤ 0 :=
          matOpNorm_le_of_opNormLe le_rfl fun ξ => by
            change vecEuclideanNorm ((0 : Mat d) *ᵥ ξ) ≤ _
            rw [zero_mulVec, zero_mul, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        rw [hf]
        dsimp only
        rw [hg, hh, sub_self, abs_zero, zero_add]
        exact le_antisymm hn (matOpNorm_nonneg' _)
      by_cases hx : x ∈ stageFlat p run ω n Q
      · rw [indicator_of_mem hx, h0, Pi.zero_apply]
      · rw [indicator_of_notMem hx, Pi.zero_apply]
    rw [hz]
    unfold avgLpNorm
    rw [eLpNorm_zero]
    exact zero_le
  have h4 := (D.installed_all h8 w hw).2.2 y
  set Q0 := Q \ ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
    eBall β.center (4 * (cRad d * β.radius)) with hQ0
  have hsub : stageFlat p run ω n Q ⊆ Q0 := by
    intro x hx
    have hxD := hflat hx
    refine ⟨hxD.1, fun h => ?_⟩
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp h
    refine notMem_stageSeed hxD (Or.inr (mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ, ?_⟩⟩))
    change vecEuclideanNorm (x - β.center) ≤ 12 * (cRad d * β.radius)
    change vecEuclideanNorm (x - β.center) < 4 * (cRad d * β.radius) at hxβ
    have h0 := (vecEuclideanNorm_nonneg _).trans_lt hxβ
    linarith only [hxβ, h0]
  have hexp : ((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)) := by
    have h1 : (0 : ℝ) < 2 * d - 1 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [this]
    rw [ENNReal.ofReal_div_of_pos h1]
    congr 1
    · rw [show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring,
        ENNReal.ofReal_natCast]
    · rw [show (2 * (d : ℝ) - 1) = ((2 * d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring, ENNReal.ofReal_natCast]
  have hQtop : volume Q ≠ ∞ := by
    change volume (cube y (p.S.r (n + 1))) ≠ ∞
    rw [DriftLimit.volume_cube]
    exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  have hQ0Q : Q0 ⊆ Q := sdiff_subset
  have hQ0top : volume Q0 ≠ ∞ := ne_top_of_le_ne_top hQtop (measure_mono hQ0Q)
  set pp := ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)) with hpp
  set g := (removedSet p (n + 1) (run.state (n + 1) ω).labels)ᶜ.indicator f with hg
  have hmono : eLpNorm ((stageFlat p run ω n Q).indicator f) pp (volume.restrict Q) ≤
      eLpNorm g pp (volume.restrict Q0) := by
    have heq : (stageFlat p run ω n Q).indicator f =
        (stageFlat p run ω n Q).indicator g := by
      funext x
      by_cases hx : x ∈ stageFlat p run ω n Q
      · rw [indicator_of_mem hx, indicator_of_mem hx, hg,
          indicator_of_mem (Set.disjoint_left.mp hU hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hflatm, Measure.restrict_restrict hflatm]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume
      (inter_subset_left.trans hsub))
  have hscale : (volume Q)⁻¹ ^ (1 / pp).toReal ≤ (volume Q0)⁻¹ ^ (1 / pp).toReal :=
    ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (measure_mono hQ0Q)) ENNReal.toReal_nonneg
  rw [hexp]
  refine le_trans ?_ (h4.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self CI)
      (Real.rpow_nonneg (scale_r_pos p.S n).le _))))
  rw [Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hQtop,
    Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hQ0top]
  exact mul_le_mul' hscale hmono

end IsotropicDrift.Construction

end
