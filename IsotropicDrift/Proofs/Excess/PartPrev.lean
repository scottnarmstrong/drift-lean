/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Excess.StepPrevCover
public import IsotropicDrift.Proofs.Excess.StepPrevValue
import IsotropicDrift.Proofs.Excess.Comparison
import IsotropicDrift.Proofs.Excess.PreviousSide
import IsotropicDrift.Proofs.Excess.ScaleGeometry
import IsotropicDrift.Proofs.Excess.StageS2
import IsotropicDrift.Proofs.Excess.ResidualNorm
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Proofs.Excess.CoefficientData
import IsotropicDrift.Proofs.ContractionStep.Stopping
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Proofs.Hierarchy.Scales

/-! # Part (ii) of Proposition `p.energy` (Section 12) -/

public section

open MeasureTheory Set PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {ω : Realization d} {n : ℕ}
  {z : Fin d → ℤ} {Cu CI A CE CG Crad : ℝ}

/-- The profile of an admitted group is nonnegative. -/
theorem StageData.profile_nonneg (D : StageData p kit P X run ω n z Cu CI)
    {γ : GroupBall d} (hγ : γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n)
    (x : Vec d) : 0 ≤ (RepairCtx.ofRun p (good p kit run) run ω).profile n γ x := by
  have hcS : 0 ≤ 2 * p.K.cShell := by
    have := p.K.two_le_cShell
    linarith only [this]
  refine add_nonneg (mul_nonneg (pow_nonneg hcS _)
    (finsum_nonneg fun co => finsum_nonneg fun hco => pow_nonneg
      (div_nonneg ((D.groups γ hγ).2.1 co hco).1 (vecEuclideanNorm_nonneg _)) _))
    (mul_nonneg (Real.rpow_nonneg (scale_r_pos p.S n).le _)
      (finsum_nonneg fun α => finsum_nonneg fun hα => pow_nonneg
        (le_min zero_le_one (div_nonneg ?_ (vecEuclideanNorm_nonneg _))) _))
  have hβ : (⟨α.center, α.radius, n + 1⟩ : Label d) ∈ (run.state (n + 1) ω).labels := by
    rw [D.step_labels le_rfl]
    exact Or.inr ⟨γ, hγ, α, hα, rfl⟩
  have h0 : 0 < α.radius := (D.admissible.1.1 _ hβ).1
  have hcr : 0 ≤ cRad d := by unfold cRad; positivity
  exact mul_nonneg (by norm_num) (mul_nonneg hcr h0.le)

/-- The stage-`n` input of Step 5 (Section 12). -/
theorem StageData.excess_previous_input (D : StageData p kit P X run ω n z Cu CI)
    (hd : 3 ≤ d) (hG : GeometryFacts p.S) {B cNext : ℝ}
    (hS : StageScales p.S A B p.E.cDepth cNext) (hC : CubeConstants p A Cu CI)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) (y : Fin d → ℤ)
    (hQ : cube (latticePoint y) (p.rShifted (n + 3 - k)) ⊆
      cube (latticePoint z) (4 * p.S.r (n + 1)))
    (hdisj : Disjoint (cube (latticePoint y) (p.rShifted (n + 3 - k)))
      (continuingMaterial (holes p (run.state (n + 1) ω).labels) (run.state (n + 1) ω).pending
        (((n + 1 : ℕ) : ℤ) - k))) :
    ExcessAtMost (cube (latticePoint y) (p.rShifted (n + 3 - k)))
      (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
        (cube (latticePoint y) (p.rShifted (n + 3 - k))))
      (run.sigma n) (p.epsLadder n (k - 1)) := by
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hℓ0 : 0 < p.rShifted (n + 3 - k) := by
    unfold ConstructionParams.rShifted
    positivity
  have hadm := D.admissible_at (Nat.le_succ n)
  refine previous_side_excess_of_disjoint (by omega : 0 < d) D.isRun (D.ind n le_rfl) hk₁ hk₂
    D.realize (fun h hh => ?_) (fun S hS' hyS => ?_) ?_ hdisj
  · obtain ⟨⟨β, hβ, hc, _⟩, _⟩ := hG.roots n _ hadm h hh
    exact ⟨β, hβ, hc⟩
  · refine D.diam n le_rfl (by omega) S hS' ⟨latticePoint y, ?_, ?_⟩
    · refine mem_iUnion₂.mpr ⟨_, hyS, ?_⟩
      change vecEuclideanNorm (latticePoint y - latticePoint y) <
        (RepairCtx.ofRun p (good p kit run) run ω).bRad n
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact bRad_pos hd n
    · have hmem := hQ (Foundations.PoincareForms.center_mem_cube (latticePoint y) hℓ0)
      refine DriftLimit.cube_subset_cube _ ?_ hmem
      have hT := scale_r_pos p.S (n + 1)
      linarith only [hT]
  · cases n with
    | zero =>
      refine ⟨0, le_rfl, ?_, fun h hh => ?_⟩
      · rw [mul_zero]
        exact mul_nonneg (by norm_num) (bRad_pos hd _).le
      · obtain ⟨⟨β, hβ, _⟩, _⟩ := hG.roots 0 _ hadm h hh
        rw [D.isRun.state_zero ω] at hβ
        exact hβ.elim
    | succ m =>
      have hlarge : 40 ≤ p.S.r m ^ (1.75 * p.K.tau p.α) :=
        scale_const_le hS m (le_trans (by norm_num) hC.seed.twenty)
          (tau_div_le hd hτ.le (by linarith only [hτ]))
      obtain ⟨M, hM, hroom, hholes⟩ := previous_holes_have_room
        (RepairCtx.ofRun p (good p kit run) run ω) (by omega : 0 < d) hS.base m hlarge hadm
        (fun h hh => by
          obtain ⟨⟨β, hβ, _, hr⟩, hsub⟩ := hG.roots (m + 1) _ hadm h hh
          exact ⟨⟨β, hβ, hr⟩, hsub⟩)
      exact ⟨M, hM, hroom, hholes⟩

/-- Section 12: the value term on a cube of side `r_j`. -/
theorem StageData.value_prev (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    {cNext : ℝ} (hS : StageScales p.S A CI p.E.cDepth cNext) (hstrip : 45 * (d : ℝ) ≤ A)
    (hCrad : 0 ≤ Crad) (hradA : 840 * (capConst p * (3 * Crad + 1)) ≤ A)
    (hrad : ∀ (y x : Vec d) (R : ℝ), 0 < R →
      avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) (cube y R)
        (fun z => vecEuclideanNorm (z - x) ^ (2 - (d : ℝ))) ≤
        ENNReal.ofReal (Crad * R ^ (2 - (d : ℝ))))
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) (y : Vec d) (w : GroupBall d → InstallWitness d)
    (hρ : ∀ x, (run.state (n + 1) ω).fields.rho x =
      (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x * (run.upd n ω).rho x)
    (hh : ∀ᵐ x ∂volume, (run.state (n + 1) ω).fields.h x =
      (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x • (run.upd n ω).h x +
        (RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x)
    (hw : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
      (RepairCtx.ofRun p (good p kit run) run ω).IsWitness n γ (w γ))
    (hU : Disjoint (stageFlat p run ω n (cube y (p.rShifted (n + 3 - k))))
      (removedSet p (n + 1) (run.state (n + 1) ω).labels))
    (hflatm : MeasurableSet (stageFlat p run ω n (cube y (p.rShifted (n + 3 - k))))) :
    avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞))
        (cube y (p.rShifted (n + 3 - k)))
        ((stageFlat p run ω n (cube y (p.rShifted (n + 3 - k)))).indicator fun x =>
          |(RepairCtx.ofRun p (good p kit run) run ω).gAll n w x - 1| +
            matOpNorm ((RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x)) ≤
      ENNReal.ofReal (p.S.r n ^ (-(1.43 * p.K.tau p.α)) / 4) := by
  set c := RepairCtx.ofRun p (good p kit run) run ω with hc
  set ℓ := p.rShifted (n + 3 - k) with hℓ
  set Q := cube y ℓ with hQdef
  set f : Vec d → ℝ := fun x => |c.gAll n w x - 1| + matOpNorm (c.hAddAll kit n w x) with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => add_nonneg (abs_nonneg _) (matOpNorm_nonneg' _)
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    unfold ConstructionParams.rShifted
    positivity
  obtain ⟨hℓlow, hℓr⟩ := side_bounds p hS.base n hk₁ hk₂
  rw [← hℓ] at hℓlow hℓr
  have hzero : (∀ x ∈ Q, f x = 0) → avgLpNorm
      (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q
      ((stageFlat p run ω n Q).indicator f) ≤
        ENNReal.ofReal (p.S.r n ^ (-(1.43 * p.K.tau p.α)) / 4) := by
    intro h
    have hz : (stageFlat p run ω n Q).indicator f = 0 := by
      funext x
      by_cases hx : x ∈ stageFlat p run ω n Q
      · rw [indicator_of_mem hx, h x hx.1.1, Pi.zero_apply]
      · rw [indicator_of_notMem hx, Pi.zero_apply]
    rw [hz]
    unfold avgLpNorm
    rw [eLpNorm_zero]
    exact zero_le
  have hzn : matOpNorm (0 : Mat d) = 0 :=
    le_antisymm (matOpNorm_le_of_opNormLe le_rfl fun ξ => by
      change vecEuclideanNorm ((0 : Mat d) *ᵥ ξ) ≤ _
      rw [zero_mulVec, zero_mul, vecEuclideanNorm_eq_zero_iff.mpr rfl])
      (matOpNorm_nonneg' _)
  by_cases h8 : 8 ≤ n
  swap
  · refine hzero fun x _ => ?_
    have hadm : ∀ γ ∈ c.admitted n, False := fun γ hγ => by
      have h9 : 9 ≤ n + 1 := hγ.1
      omega
    have hg : c.gAll n w x = 1 :=
      finprod_mem_eq_one_of_forall_eq_one fun γ hγ => (hadm γ hγ).elim
    have hha : c.hAddAll kit n w x = 0 :=
      finsum_mem_eq_zero_of_forall_eq_zero fun γ hγ => (hadm γ hγ).elim
    rw [hf]
    dsimp only
    rw [hg, hha, sub_self, abs_zero, zero_add, hzn]
  rcases D.single_group hd hS hstrip y hℓr w with htriv | ⟨γ, hγ, hone⟩
  · refine hzero fun x hx => ?_
    obtain ⟨h1, h2⟩ := htriv x hx
    rw [hf]
    dsimp only
    rw [← hc] at h1 h2
    rw [h1, h2, sub_self, abs_zero, zero_add, hzn]
  set r := p.S.r n with hr
  set τ := p.K.tau p.α with hτdef
  have hτ : 0 < τ := p.K.tau_pos p.S.one_lt_alpha
  have hr1 : 1 ≤ r := scale_one_le_r p.S n
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
  set M := (2 : ℝ) ^ (CI * ((n : ℝ) + 10) ^ 2) * Real.log r with hM
  have hM0 : 0 ≤ M := mul_nonneg (Real.rpow_nonneg two_pos.le _) hlog
  -- measurability of the factors
  have hfm : AEStronglyMeasurable f volume := by
    have hn1 := D.isRun.state_representative (n + 1) le_rfl ω
    have hup := D.isRun.upd_representative n (Nat.lt_succ_self n) ω
    have hρ'pos : ∀ x, (run.upd n ω).rho x ≠ 0 := by
      intro x
      have h0 := ((D.ind n le_rfl).h3 ω D.realize).2.2.1 x
      have h := mul_pos (D.upd_pos x) h0
      rw [div_mul_cancel₀ _ h0.ne'] at h
      exact h.ne'
    set g : Vec d → ℝ := fun x => (run.state (n + 1) ω).fields.rho x / (run.upd n ω).rho x
      with hg
    have hgm : Measurable g := hn1.1.measurable.div hup.1.measurable
    have hge : ∀ x, c.gAll n w x = g x := by
      intro x
      rw [hg]
      dsimp only
      rw [hρ x, mul_div_cancel_right₀ _ (hρ'pos x)]
    set H : Vec d → Mat d := fun x => (run.state (n + 1) ω).fields.h x -
      g x • (run.upd n ω).h x with hHdef
    have toC : Continuous (fun A : Mat d => fun i j : Fin d => A i j) :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply j).comp (continuous_apply i)
    have ofC : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Mat d) :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply j).comp (continuous_apply i)
    have hHc : AEStronglyMeasurable (fun x => fun i j : Fin d => H x i j) volume :=
      (toC.comp hn1.2.1).aestronglyMeasurable.sub
        (hgm.aestronglyMeasurable.smul (toC.comp hup.2.1).aestronglyMeasurable)
    have heq : f =ᵐ[volume] fun x => |g x - 1| + matOpNorm (H x) := by
      filter_upwards [hh] with x hx
      have hHx : H x = c.hAddAll kit n w x := by
        rw [hHdef]
        dsimp only
        rw [hx, ← hge x, add_sub_cancel_left]
      rw [hf]
      dsimp only
      rw [hHx, hge x]
    refine AEStronglyMeasurable.congr ?_ heq.symm
    exact ((hgm.sub_const 1).norm.aestronglyMeasurable).add
      ((excess_continuous_matOpNorm.comp ofC).comp_aestronglyMeasurable hHc)
  have hinst := (D.installed_all h8 w hw).1 γ hγ
  have hle : ∀ᵐ x ∂volume.restrict Q, (stageFlat p run ω n Q).indicator f x ≤
      M * c.profile n γ x := by
    filter_upwards [ae_restrict_of_ae hinst,
      ae_restrict_mem (Foundations.PoincareForms.isOpen_cube y ℓ).measurableSet]
      with x hx hxQ
    by_cases hxf : x ∈ stageFlat p run ω n Q
    swap
    · rw [indicator_of_notMem hxf]
      exact mul_nonneg hM0 (D.profile_nonneg hγ x)
    rw [indicator_of_mem hxf]
    obtain ⟨h1, h2⟩ := hone x hxQ
    rw [← hc] at h1 h2
    rw [hf]
    dsimp only
    rw [h1, h2]
    exact hx (Set.disjoint_left.mp hU hxf)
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
  have havg := D.avg_profile_le hd hCrad hrad h8 hγ y hℓ0 hM0
    (f := (stageFlat p run ω n Q).indicator f) (hfm.restrict.indicator hflatm)
    (fun x => indicator_nonneg (fun x _ => hf0 x) x) hle
  rw [hexp]
  refine havg.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← hr, ← hτdef]
  -- the numerical bound
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set q := r ^ (1 - 1.97 * τ) / ℓ with hq
  have hq0 : 0 ≤ q := div_nonneg (Real.rpow_nonneg hr0.le _) hℓ0.le
  have hqb : q ≤ 3 * r ^ (-(1.47 * τ)) := by
    have h1 : q ≤ r ^ (1 - 1.97 * τ) / (r ^ (1 - τ / 2) / 3) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hr0.le _)
        (div_pos (Real.rpow_pos_of_pos hr0 _) (by norm_num)) hℓlow
    refine h1.trans_eq ?_
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.rpow_sub hr0]
    congr 2
    ring
  have h3 : 3 ≤ r ^ (1.47 * τ) := by
    have h45 : (3 : ℝ) ≤ A := le_trans (by linarith only [hd']) hstrip
    exact scale_const_le hS n h45 (tau_div_le hd hτ.le (by linarith only [hτ]))
  have hq1 : q ≤ 1 := by
    refine hqb.trans ?_
    have h := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr0.le (-(1.47 * τ)))
    rwa [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero] at h
  have hqpow : q ^ (d - 2) ≤ 3 * r ^ (-(1.47 * τ)) :=
    (pow_le_of_le_one hq0 hq1 (by omega)).trans hqb
  set N := p.S.capN (n + 8) with hN
  have hN1 : 1 ≤ N := capN_pos hd p.S (n + 8)
  have hW : (p.capW0 n : ℝ) ≤ 105 * (N : ℝ) := by
    have h1 : p.S.capN (n + 1 + 3) ≤ N :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left
        (by exact_mod_cast excess_scale_m_mono p.S (show n + 1 + 3 + 1 ≤ n + 8 + 1 by omega))
        (cSharp_nonneg p))
    have h2 : p.capW0 n ≤ 105 * N := by
      unfold ConstructionParams.capW0
      omega
    exact_mod_cast h2
  set m := (p.S.m n : ℝ) with hm
  have hm1 : 1 ≤ m := by
    have h0 : p.S.mBase ≤ p.S.m 0 := by
      simp only [ScaleParameters.m, mShifted_eq_exponent]
      exact (Nat.le_add_right _ _).trans
        (Scales.base_add_le_exponent (p.K.tau_pos p.S.one_lt_alpha) p.S.one_le_mBase 2)
    rw [hm]
    exact_mod_cast p.S.one_le_mBase.trans (h0.trans (excess_scale_m_mono p.S (Nat.zero_le n)))
  have hlogm : Real.log r ≤ 2 * m := by
    rw [hr]
    unfold ScaleParameters.r
    rw [Real.log_pow, ← hm, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hm1)
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith only [h]
  have hNm : (N : ℝ) ≤ capConst p * m := capN_le_capConst_mul p n
  have h2pow : (2 : ℝ) ^ (CI * ((n : ℝ) + 10) ^ 2) ≤ r ^ (τ / 10000) := hS.stage n
  have hMb : M ≤ r ^ (τ / 10000) * (2 * m) :=
    mul_le_mul h2pow hlogm hlog (Real.rpow_nonneg hr0.le _)
  have hcap0 : (0 : ℝ) ≤ p.capW0 n := Nat.cast_nonneg _
  have hinner : r ^ (0.0005 * τ) * (p.capW0 n : ℝ) * Crad * q ^ (d - 2) +
      r ^ (-(2.05 * τ)) * (p.capW0 n : ℝ) ≤
      (105 * (capConst p * m)) * (3 * Crad + 1) * r ^ (-(1.4695 * τ)) := by
    have h1 : r ^ (0.0005 * τ) * (p.capW0 n : ℝ) * Crad * q ^ (d - 2) ≤
        (p.capW0 n : ℝ) * (3 * Crad) * r ^ (-(1.4695 * τ)) := by
      have h := mul_le_mul_of_nonneg_left hqpow
        (show 0 ≤ r ^ (0.0005 * τ) * (p.capW0 n : ℝ) * Crad from
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) hcap0) hCrad)
      refine h.trans_eq ?_
      rw [show -(1.4695 * τ) = 0.0005 * τ + -(1.47 * τ) by ring, Real.rpow_add hr0]
      ring
    have h2 : r ^ (-(2.05 * τ)) * (p.capW0 n : ℝ) ≤
        (p.capW0 n : ℝ) * r ^ (-(1.4695 * τ)) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])) hcap0
    have h4 : (p.capW0 n : ℝ) ≤ 105 * (capConst p * m) :=
      hW.trans (mul_le_mul_of_nonneg_left hNm (by norm_num))
    have h5 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h4 (show 0 ≤ 3 * Crad + 1 by linarith only [hCrad]))
      (Real.rpow_nonneg hr0.le (-(1.4695 * τ)))
    refine (add_le_add h1 h2).trans (le_trans (le_of_eq ?_) h5)
    ring
  have hinner0 : 0 ≤ r ^ (0.0005 * τ) * (p.capW0 n : ℝ) * Crad * q ^ (d - 2) +
      r ^ (-(2.05 * τ)) * (p.capW0 n : ℝ) :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) hcap0) hCrad)
      (pow_nonneg hq0 _)) (mul_nonneg (Real.rpow_nonneg hr0.le _) hcap0)
  have htotal := mul_le_mul hMb hinner hinner0
    (mul_nonneg (Real.rpow_nonneg hr0.le _) (by linarith only [hm1]))
  have hpoly : 840 * (capConst p * (3 * Crad + 1)) * m ^ 2 ≤ r ^ (0.039 * τ) := by
    have h1 : m ^ 2 ≤ m ^ (10 * (d : ℝ) + 10) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast
      linarith only [this]
    have hA0 : 0 ≤ A := le_trans (by positivity) hstrip
    have h2 := mul_le_mul hradA h1 (sq_nonneg m) hA0
    refine h2.trans ((hS.poly n).trans (Real.rpow_le_rpow_of_exponent_le hr1 ?_))
    exact tau_div_le hd hτ.le (s := 0.039 * τ) (by linarith only [hτ])
  refine htotal.trans ?_
  have hfin : r ^ (0.039 * τ) * (r ^ (τ / 10000) * r ^ (-(1.4695 * τ))) ≤
      r ^ (-(1.43 * τ)) := by
    rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
  have h6 := mul_le_mul_of_nonneg_right hpoly
    (mul_nonneg (Real.rpow_nonneg hr0.le (τ / 10000))
      (Real.rpow_nonneg hr0.le (-(1.4695 * τ))))
  have h7 : r ^ (τ / 10000) * (2 * m) *
      (105 * (capConst p * m) * (3 * Crad + 1) * r ^ (-(1.4695 * τ))) =
      (840 * (capConst p * (3 * Crad + 1)) * m ^ 2 *
        (r ^ (τ / 10000) * r ^ (-(1.4695 * τ)))) / 4 := by
    ring
  rw [h7]
  linarith only [h6, hfin]

/-- The excess on a cube of side `r_j`, `j ∈ {n, n-1}`, off the continuing regions of date at
least `j`. -/
theorem StageData.excess_prev (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A CI p.E.cDepth (2 * |CI|))
    (hC : CubeConstants p A Cu CI) (hV : VolumeConstants p A CE CG) (hfar : 348 ≤ A)
    (hCrad : 0 ≤ Crad) (hradA : 840 * (capConst p * (3 * Crad + 1)) ≤ A)
    (hrad : ∀ (y x : Vec d) (R : ℝ), 0 < R →
      avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) (cube y R)
        (fun z => vecEuclideanNorm (z - x) ^ (2 - (d : ℝ))) ≤
        ENNReal.ofReal (Crad * R ^ (2 - (d : ℝ))))
    (hF : FacesInstance CE CG p.S) (hM : MarkedInstance p.S) (hL : GaugeInstance p.E p.S)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) (y : Fin d → ℤ)
    (hQ : cube (latticePoint y) (p.rShifted (n + 3 - k)) ⊆
      cube (latticePoint z) (4 * p.S.r (n + 1)))
    (hdisj : Disjoint (cube (latticePoint y) (p.rShifted (n + 3 - k)))
      (continuingMaterial (holes p (run.state (n + 1) ω).labels) (run.state (n + 1) ω).pending
        (((n + 1 : ℕ) : ℤ) - k))) :
    ExcessAtMost (cube (latticePoint y) (p.rShifted (n + 3 - k)))
      (cubeCoeff p.K (holes p (run.state (n + 1) ω).labels) (run.state (n + 1) ω) ω
        (run.sigma (n + 1)) (cube (latticePoint y) (p.rShifted (n + 3 - k))))
      (run.sigma (n + 1)) (p.epsLadder (n + 1) k) := by
  set ℓ := p.rShifted (n + 3 - k) with hℓ
  set r := p.S.r n with hr
  set τ := p.K.tau p.α with hτdef
  set Q := cube (latticePoint y) ℓ with hQdef
  have hτ : 0 < τ := p.K.tau_pos p.S.one_lt_alpha
  have hr1 : 1 ≤ r := scale_one_le_r p.S n
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    unfold ConstructionParams.rShifted
    positivity
  obtain ⟨_, hℓr⟩ := side_bounds p hS.base n hk₁ hk₂
  rw [← hℓ, ← hr] at hℓr
  have hℓT : ℓ ≤ p.S.r (n + 1) := hℓr.trans (scale_r_mono p.S (Nat.le_succ n))
  have hc := p.K.cEff_le
  have hσn := (D.ind n le_rfl).h3_sigma
  obtain ⟨hσ1, hσ2⟩ := abs_le.mp hσn
  have hσlo : 1 / 2 ≤ run.sigma n := by linarith only [hσ1, hc]
  have hσhi : run.sigma n ≤ 2 := by linarith only [hσ2, hc]
  have hσ0 : 0 < run.sigma n := lt_of_lt_of_le (by norm_num) hσlo
  have hσ'0 : 0 < run.sigma (n + 1) := by
    have h := (abs_le.mp D.sigma_next).1
    linarith only [h, hc]
  have hinput := D.excess_previous_input hd hG hS hC hk₁ hk₂ y hQ hdisj
  obtain ⟨w, hw, hρ, hh, hflat, hflatU, hflatm, hcomp⟩ := D.comparison hd hG hS hC hF hM hL
    (latticePoint y) hℓ0 hℓT hQ hσlo hσhi
  have hCGp := D.isCGData hd hC.contrast.lam (Or.inr rfl) (latticePoint y) hℓ0 hσ'0
  obtain ⟨Aplus, hAplus⟩ := exists_isCoarseGrainedMatrix_of_isCGData hCGp
  obtain ⟨Xv, hXv0, hXv, hvolF⟩ := D.volume_prev hd hG hS hC hV hfar hk₁ hk₂
    (latticePoint y) hQ hdisj
  have hvolQ : volume Q = ENNReal.ofReal (ℓ ^ d) := by
    rw [hQdef, DriftLimit.volume_cube, ENNReal.ofReal_pow hℓ0.le]
  have homega := volume_term_le (e := 1.23 * τ) (e' := 1.025 * τ) hd hℓ0 hvolQ hvolF hr1
    hXv0 hXv (by linarith only [hτ]) (by linarith only [hτ])
  have hvalue := D.value_prev hd hS hV.strip hCrad hradA hrad hk₁ hk₂ (latticePoint y) w
    hρ hh hw hflatU hflatm
  rw [← hℓ, ← hr, ← hτdef] at hvalue
  have heps : 0 ≤ p.S.eps n := div_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num)
  have hLpos : 0 < p.S.bigL n := div_pos (scale_r_pos p.S _) hr0
  have hLlow : r ^ (τ / 2) ≤ p.S.bigL n := (le_div_iff₀ hr0).mpr (scale_T_bounds hS n).1
  set res := p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ)) with hresdef
  have hres0 : 0 ≤ res := mul_nonneg heps (Real.rpow_nonneg hLpos.le _)
  -- the stage-`n` residual
  have hres : eLpNorm ((Q \ stageF p run ω n Q).indicator fun x =>
        vecEuclideanNorm ((run.state n ω).residual ω (p.S.m n) x)) (d : ℕ)
        (volume.restrict Q) ≤ ENNReal.ofReal res := by
    have hQo : IsOpen Q := DriftLimit.isOpen_cube _ _
    have hseed : IsClosed (stageSeed p run ω n Q) := by
      have hQb : Bornology.IsBounded Q := by
        rw [hQdef, Foundations.PoincareForms.cube_eq_metric_ball _ hℓ0]
        exact Metric.isBounded_ball
      exact D.isClosed_stepSeed hd hG hS hC.seed hQb hQ (stripW p n)
    have hFc : IsClosed (stageF p run ω n Q) :=
      (hM (n + 1) _ D.admissible _ hseed).1.inter isClosed_closure
    have hDm : MeasurableSet (Q \ stageF p run ω n Q) := (hQo.sdiff hFc).measurableSet
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hDm, Measure.restrict_restrict hDm,
      inter_eq_left.mpr sdiff_subset]
    rcases (Q \ stageF p run ω n Q).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
    · rw [hemp, Measure.restrict_empty, eLpNorm_measure_zero]
      exact zero_le
    have hsub : Q ⊆ cube (latticePoint y) r := DriftLimit.cube_subset_cube _ hℓr
    have hgood : good p kit run n y ω :=
      D.good_of_tile_meets hd hG hQ y ⟨u, hu, hsub hu.1⟩
    have h4 := ((D.ind n le_rfl).h4 ω D.realize y hgood).2.2 (latticePoint y)
      (DriftLimit.cube_subset_cube _ (by linarith only [hr0]))
    have h1 := residual_eLpNorm_le_of_avgLpNorm (by omega : 0 < d) hr0
      (D := Q \ stageF p run ω n Q) (isOpen_pendingMaterial p _ _).measurableSet
      (fun x hx => ⟨hsub hx.1, notMem_pendingMaterial hx (Or.inl rfl)⟩)
      (fun x => (run.state n ω).residual ω (p.S.m n) x)
    exact h1.trans h4
  have hresid : 80 * r ^ p.K.delta1 p.α * (res + res) ≤ r ^ (-τ / 2) * p.S.eps n := by
    have h160 : 160 ≤ r ^ (τ / 16) :=
      scale_const_le hS n hV.resid (tau_div_le hd hτ.le (by linarith only [hτ]))
    have hδ : r ^ p.K.delta1 p.α ≤ r ^ (τ / 16) := by
      refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
      rw [p.K.delta1_eq]
      have hd0 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      exact div_le_div_of_nonneg_left hτ.le (by norm_num) (by linarith only [hd0])
    have hLq : p.S.bigL n ^ (-(5 / 4 : ℝ)) ≤ r ^ (-(5 * τ / 8)) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 _) hLlow
        (show -(5 / 4 : ℝ) ≤ 0 by norm_num)
      rw [← Real.rpow_mul hr0.le] at h
      refine h.trans_eq ?_
      congr 1
      ring
    have h1 : 160 * r ^ p.K.delta1 p.α ≤ r ^ (τ / 16) * r ^ (τ / 16) :=
      mul_le_mul h160 hδ (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hr0.le _)
    have h2 : res ≤ p.S.eps n * r ^ (-(5 * τ / 8)) := mul_le_mul_of_nonneg_left hLq heps
    have h3 := mul_le_mul h1 h2 hres0 (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg hr0.le _))
    have h4 : r ^ (τ / 16) * r ^ (τ / 16) * r ^ (-(5 * τ / 8)) = r ^ (-τ / 2) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1
      ring
    rw [← h4]
    have h5 : 80 * r ^ p.K.delta1 p.α * (res + res) =
        160 * r ^ p.K.delta1 p.α * res := by ring
    rw [h5]
    refine h3.trans_eq ?_
    ring
  -- assembly of the error
  set Bsum := r ^ (-(1.025 * τ)) + r ^ (-τ / 2) * p.S.eps n + r ^ (-(1.43 * τ)) with hBsum
  have h1 := Real.rpow_nonneg hr0.le (-(1.025 * τ))
  have h2 : 0 ≤ r ^ (-τ / 2) * p.S.eps n := mul_nonneg (Real.rpow_nonneg hr0.le _) heps
  have h3 := Real.rpow_nonneg hr0.le (-(1.43 * τ))
  have hB0 : 0 ≤ Bsum := add_nonneg (add_nonneg h1 h2) h3
  set factor := p.E.cDepth ^ (n + 2) * faceM CE CG ^ 2 with hfactor
  have hf0 : 0 ≤ factor :=
    mul_nonneg (pow_nonneg (zero_le_one.trans p.E.one_le_cDepth) _) (sq_nonneg _)
  have hbudget : factor * Bsum ≤ p.S.eps n / 2 := by
    have h := depth_faceM_le (CE := CE) (CG := CG) hd hS hV n
    refine (mul_le_mul_of_nonneg_right h hB0).trans ?_
    exact hS.payPrev n
  have hval2 : 2 * (r ^ (-τ / 2) * p.S.eps n) ≤ r ^ (-(1.43 * τ)) / 2 := by
    have he : r ^ (-τ / 2) * p.S.eps n ≤ r ^ (-(1.43 * τ)) / 10 ^ 4 := by
      unfold ScaleParameters.eps
      rw [← hr, ← hτdef, mul_div_assoc', ← Real.rpow_add hr0]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])) (by norm_num)
    linarith only [he, h3]
  refine previous_side_excess_of_gauge_bound p n k hk₁ hk₂ (y := latticePoint y) (R := ℓ)
    hℓ0 hσ0 hσ'0 D.sigma_log hCGp hAplus hinput hf0 hB0 hbudget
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
            (volume.restrict Q) + ENNReal.ofReal res)) ?_
    (fun Aminus hAminus u v => hcomp Aplus Aminus hAplus hAminus u v)
  have hsplit : Bsum = r ^ (-(1.025 * τ)) +
      (r ^ (-(1.43 * τ)) / 2 + r ^ (-(1.43 * τ)) / 2) + r ^ (-τ / 2) * p.S.eps n := by
    rw [hBsum]
    ring
  have h4 : 0 ≤ r ^ (-(1.43 * τ)) / 2 := div_nonneg h3 (by norm_num)
  rw [hsplit, ENNReal.ofReal_add (add_nonneg h1 (add_nonneg h4 h4)) h2,
    ENNReal.ofReal_add h1 (add_nonneg h4 h4), ENNReal.ofReal_add h4 h4]
  refine add_le_add (add_le_add (ENNReal.ofReal_le_ofReal homega)
    (add_le_add (ENNReal.ofReal_le_ofReal hval2) ?_)) ?_
  · refine (mul_le_mul_right hvalue 2).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
      ← ENNReal.ofReal_mul two_pos.le]
    exact ENNReal.ofReal_le_ofReal (by linarith only [])
  · refine (mul_le_mul_right (add_le_add hres le_rfl) _).trans ?_
    rw [← ENNReal.ofReal_add hres0 hres0,
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg hr0.le _))]
    exact ENNReal.ofReal_le_ofReal hresid

end IsotropicDrift.Construction

end
