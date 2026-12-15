/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Excess.StepNext
public import IsotropicDrift.Proofs.Excess.RadialCube
import IsotropicDrift.Proofs.Excess.StepPrevCover
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Proofs.ContractionStep.Stopping
import IsotropicDrift.Proofs.Excess.StageGauge
import IsotropicDrift.Foundations.RunObligations.InstallFactors
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.Params.Exponents

/-! # Step 5: the value term on the smaller cubes (Section 12) -/

public section

open MeasureTheory Set PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {ω : Realization d} {n : ℕ}
  {z : Fin d → ℤ} {Cu CI A B cNext : ℝ}

/-- Section 12: at most one admitted group acts on a cube of side at most `r_n`. -/
theorem StageData.single_group (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hS : StageScales p.S A B p.E.cDepth cNext) (hstrip : 45 * (d : ℝ) ≤ A) (y : Vec d)
    {ℓ : ℝ} (hℓr : ℓ ≤ p.S.r n) (w : GroupBall d → InstallWitness d) :
    (∀ x ∈ cube y ℓ, (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x = 1 ∧
        (RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x = 0) ∨
      ∃ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n, ∀ x ∈ cube y ℓ,
        (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x =
            (RepairCtx.ofRun p (good p kit run) run ω).gGroup n γ (w γ) x ∧
          (RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x =
            (RepairCtx.ofRun p (good p kit run) run ω).haddGroup kit n γ (w γ) x := by
  set c := RepairCtx.ofRun p (good p kit run) run ω with hc
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hr1 := scale_one_le_r p.S n
  have hr0 := scale_r_pos p.S n
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hradius : ∀ γ ∈ c.admitted n,
      2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1) ≤ γ.radius :=
    fun γ hγ => (D.groups γ hγ).1
  have hbig : ∀ γ ∈ c.admitted n, Real.sqrt d * p.S.r n ≤ γ.radius ∧ 0 < γ.radius := by
    intro γ hγ
    have hL : 0 < p.S.bigL n := div_pos (scale_r_pos p.S _) hr0
    have hT : p.S.r (n + 1) = p.S.bigL n * p.S.r n := by
      unfold ScaleParameters.bigL
      rw [div_mul_cancel₀ _ hr0.ne']
    have heq : p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1) =
        p.S.bigL n ^ (3 / 4 : ℝ) * p.S.r n := by
      rw [hT, ← mul_assoc]
      congr 1
      conv_lhs => rhs; rw [← Real.rpow_one (p.S.bigL n)]
      rw [← Real.rpow_add hL]
      norm_num
    have hLlow : p.S.r n ^ (p.K.tau p.α / 2) ≤ p.S.bigL n :=
      (le_div_iff₀ hr0).mpr (scale_T_bounds hS n).1
    have hsq : (d : ℝ) ≤ p.S.r n ^ (p.K.tau p.α / 4) :=
      scale_const_le hS n (le_trans (by linarith only [hd']) hstrip)
        (tau_div_le hd hτ.le (by linarith only [hτ]))
    have h34 : Real.sqrt d ≤ p.S.bigL n ^ (3 / 4 : ℝ) := by
      have h1 : Real.sqrt d ≤ d := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [sq]
        exact le_mul_of_one_le_left (by positivity) (by linarith only [hd'])
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hr0.le _) hLlow
        (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      rw [← Real.rpow_mul hr0.le] at h2
      refine h1.trans (hsq.trans (le_trans ?_ h2))
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
    have h := hradius γ hγ
    rw [mul_assoc, heq] at h
    have h3 := mul_le_mul_of_nonneg_right h34 hr0.le
    have h4 : 0 ≤ p.S.bigL n ^ (3 / 4 : ℝ) * p.S.r n :=
      mul_nonneg (Real.rpow_nonneg hL.le _) hr0.le
    have h5 : 0 < p.S.bigL n ^ (3 / 4 : ℝ) * p.S.r n :=
      mul_pos (Real.rpow_pos_of_pos hL _) hr0
    exact ⟨by linarith only [h, h3, h4], by linarith only [h, h5]⟩
  have hdisj : (c.admitted n).PairwiseDisjoint repairBall := fun γ hγ γ' hγ' hne => by
    have h := (D.groups γ hγ).2.2.2.2 γ' hγ' hne
    apply Set.disjoint_left.mpr
    intro u hu hu'
    change vecEuclideanNorm (u - γ.center) < 2 * γ.radius at hu
    change vecEuclideanNorm (u - γ'.center) < 2 * γ'.radius at hu'
    have ht := vecEuclideanNorm_add_le (γ.center - u) (u - γ'.center)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm γ.center u] at ht
    have h1 := vecEuclideanNorm_nonneg (u - γ.center)
    have h2 := vecEuclideanNorm_nonneg (u - γ'.center)
    linarith only [h, ht, hu, hu', h1, h2]
  let Acts (γ : GroupBall d) : Prop :=
    ∃ x ∈ cube y ℓ, x ∈ closedEBall γ.center (1.49 * γ.radius)
  have hdiam : ∀ x ∈ cube y ℓ, ∀ x' ∈ cube y ℓ,
      vecEuclideanNorm (x - x') ≤ Real.sqrt d * p.S.r n := by
    intro x hx x' hx'
    refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    refine (pi_norm_le_iff_of_nonneg hr0.le).mpr fun i => ?_
    have h1 := mem_Ioo.mp (hx i (mem_univ i))
    have h2 := mem_Ioo.mp (hx' i (mem_univ i))
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hℓr]
  have huniq : ∀ γ ∈ c.admitted n, ∀ γ' ∈ c.admitted n, Acts γ → Acts γ' → γ = γ' := by
    rintro γ hγ γ' hγ' ⟨x, hx, hxγ⟩ ⟨x', hx', hxγ'⟩
    by_contra hne
    have h := (D.groups γ hγ).2.2.2.2 γ' hγ' hne
    have t1 := vecEuclideanNorm_add_le (γ.center - x) (x - γ'.center)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm γ.center x] at t1
    have t2 := vecEuclideanNorm_add_le (x - x') (x' - γ'.center)
    rw [sub_add_sub_cancel] at t2
    have h1 : vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius := hxγ
    have h2 : vecEuclideanNorm (x' - γ'.center) ≤ 1.49 * γ'.radius := hxγ'
    have h3 := hdiam x hx x' hx'
    have h4 := hbig γ hγ
    have h5 := hbig γ' hγ'
    linarith only [h, t1, t2, h1, h2, h3, h4.1, h4.2, h5.1, h5.2]
  have htriv : ∀ γ ∈ c.admitted n, ∀ x ∈ cube y ℓ, ¬ Acts γ →
      c.gGroup n γ (w γ) x = 1 ∧ c.haddGroup kit n γ (w γ) x = 0 :=
    fun γ hγ x hx hn => (D.cut γ hγ).2 (w γ) x (fun h => hn ⟨x, hx, h⟩)
  by_cases hex : ∃ γ ∈ c.admitted n, Acts γ
  swap
  · refine Or.inl fun x hx => ?_
    by_cases hin : ∃ γ ∈ c.admitted n, x ∈ repairBall γ
    · obtain ⟨γ, hγ, hxγ⟩ := hin
      obtain ⟨h1, h2⟩ := c.installFactors_on_repairBall kit n w hdisj hγ hxγ
      have h := htriv γ hγ x hx (fun h => hex ⟨γ, hγ, h⟩)
      exact ⟨h1.trans h.1, h2.trans h.2⟩
    · exact c.installFactors_off_repairBalls kit n w fun γ hγ h => hin ⟨γ, hγ, h⟩
  obtain ⟨γ, hγ, hact⟩ := hex
  refine Or.inr ⟨γ, hγ, fun x hx => ?_⟩
  by_cases hin : ∃ γ' ∈ c.admitted n, x ∈ repairBall γ'
  · obtain ⟨γ', hγ', hxγ'⟩ := hin
    obtain ⟨h1, h2⟩ := c.installFactors_on_repairBall kit n w hdisj hγ' hxγ'
    by_cases he : γ' = γ
    · exact he ▸ ⟨h1, h2⟩
    have h := htriv γ' hγ' x hx (fun h => he (huniq γ' hγ' γ hγ h hact))
    have hxγ : x ∉ repairBall γ := fun hx' =>
      Set.disjoint_left.mp (hdisj hγ' hγ he) hxγ' hx'
    have hg : c.gGroup n γ (w γ) x = 1 := by
      simp only [RepairCtx.gGroup, ite_eq_right hxγ]
    have hh : c.haddGroup kit n γ (w γ) x = 0 := by
      refine ((D.cut γ hγ).2 (w γ) x fun hx' => hxγ ?_).2
      change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
      have h' : vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius := hx'
      linarith only [h', (hbig γ hγ).2]
    exact ⟨(h1.trans h.1).trans hg.symm, (h2.trans h.2).trans hh.symm⟩
  · have hoff : ∀ γ' ∈ c.admitted n, x ∉ repairBall γ' := fun γ' hγ' h => hin ⟨γ', hγ', h⟩
    obtain ⟨h1, h2⟩ := c.installFactors_off_repairBalls kit n w hoff
    have hg : c.gGroup n γ (w γ) x = 1 := by
      simp only [RepairCtx.gGroup, ite_eq_right (hoff γ hγ)]
    have hh : c.haddGroup kit n γ (w γ) x = 0 := by
      refine ((D.cut γ hγ).2 (w γ) x fun hx' => hoff γ hγ ?_).2
      change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
      have h' : vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius := hx'
      linarith only [h', (hbig γ hγ).2]
    exact ⟨h1.trans hg.symm, h2.trans hh.symm⟩

private theorem radial_form {a x : ℝ} (hd : 3 ≤ d) (hx : 0 ≤ x) :
    (a / x) ^ (d - 2) = a ^ (d - 2) * x ^ (2 - (d : ℝ)) := by
  have he : (2 : ℝ) - d = -(((d - 2 : ℕ)) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [he, Real.rpow_neg hx, Real.rpow_natCast, div_pow, div_eq_mul_inv]

/-- Section 12: the factors of one admitted group on a cube of side `ℓ`, in `L̲^{p'}`, given the
pointwise bound by the profile. -/
theorem StageData.avg_profile_le (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    {Crad : ℝ} (hCrad : 0 ≤ Crad)
    (hrad : ∀ (y x : Vec d) (R : ℝ), 0 < R →
      avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) (cube y R)
        (fun z => vecEuclideanNorm (z - x) ^ (2 - (d : ℝ))) ≤
        ENNReal.ofReal (Crad * R ^ (2 - (d : ℝ))))
    (h8 : 8 ≤ n) {γ : GroupBall d}
    (hγ : γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n) (y : Vec d) {ℓ M : ℝ}
    (hℓ : 0 < ℓ) (hM : 0 ≤ M) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (cube y ℓ)))
    (hf0 : ∀ x, 0 ≤ f x)
    (hle : ∀ᵐ x ∂volume.restrict (cube y ℓ),
      f x ≤ M * (RepairCtx.ofRun p (good p kit run) run ω).profile n γ x) :
    avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) (cube y ℓ) f ≤
      ENNReal.ofReal (M * (p.S.r n ^ (0.0005 * p.K.tau p.α) * (p.capW0 n : ℝ) * Crad *
          (p.S.r n ^ (1 - 1.97 * p.K.tau p.α) / ℓ) ^ (d - 2) +
        p.S.r n ^ (-(2.05 * p.K.tau p.α)) * (p.capW0 n : ℝ))) := by
  classical
  set c := RepairCtx.ofRun p (good p kit run) run ω with hc
  set pp := ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)) with hpp
  set Q := cube y ℓ with hQ
  set μ : Measure (Vec d) := (volume Q)⁻¹ • volume.restrict Q with hμ
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpp1 : 1 ≤ pp := by
    rw [hpp, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (one_le_div (by linarith only [hd'])).mpr (by linarith only [hd'])
  have hpos : 0 < volume Q := by
    change 0 < volume (cube y ℓ)
    rw [DriftLimit.volume_cube]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hℓ) _
  have htop : volume Q < ∞ := by
    change volume (cube y ℓ) < ∞
    rw [DriftLimit.volume_cube]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hpos htop
  have hr0 := scale_r_pos p.S n
  obtain ⟨_, hcores, hcard, hcard', _⟩ := D.groups γ hγ
  have hCfin : (groupCores γ).Finite := finite_of_encard_le_coe hcard
  have hAfin : γ.ancestry.Finite := finite_of_encard_le_coe hcard'
  set Co := hCfin.toFinset with hCo
  set An := hAfin.toFinset with hAn
  have hCoc : Co.card ≤ p.capW0 n := by
    have h := hcard
    rw [hCfin.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  have hAnc : An.card ≤ p.capW0 n := by
    have h := hcard'
    rw [hAfin.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  have hK : 1 ≤ 2 * p.K.cShell := by
    have := p.K.two_le_cShell
    linarith only [this]
  set H := p.S.r n ^ (0.0005 * p.K.tau p.α) with hH
  have hH0 : 0 ≤ H := Real.rpow_nonneg hr0.le _
  have hHcap : (2 * p.K.cShell) ^ (groupCores γ).ncard ≤ H := by
    have h1 : (groupCores γ).ncard ≤ p.capW0 n := by
      rw [ncard_eq_toFinset_card _ hCfin]
      exact hCoc
    exact (pow_le_pow_right₀ hK h1).trans (D.caps h8)
  set δ := p.S.r n ^ (-(2.05 * p.K.tau p.α)) with hδ
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hr0.le _
  set h : CoreBall d → Vec d → ℝ := fun co x =>
    vecEuclideanNorm (x - co.center) ^ (2 - (d : ℝ)) with hhdef
  have hhm (co : CoreBall d) : AEStronglyMeasurable (h co) μ :=
    ((continuous_vecEuclideanNorm.comp (continuous_id.sub
      continuous_const)).measurable.pow_const _).aestronglyMeasurable
  have hprof : ∀ x, c.profile n γ x ≤
      H * ∑ co ∈ Co, co.radius ^ (d - 2) * h co x + δ * (p.capW0 n : ℝ) := by
    intro x
    unfold RepairCtx.profile
    rw [finsum_mem_eq_finite_toFinset_sum _ hCfin, finsum_mem_eq_finite_toFinset_sum _ hAfin,
      ← hCo, ← hAn]
    change (2 * p.K.cShell) ^ (groupCores γ).ncard *
        ∑ co ∈ Co, (co.radius / vecEuclideanNorm (x - co.center)) ^ (d - 2) +
      δ * ∑ α ∈ An, (min 1 (4 * (cRad d * α.radius) /
        vecEuclideanNorm (x - α.center))) ^ (d - 2) ≤ _
    have h1 : ∑ co ∈ Co, (co.radius / vecEuclideanNorm (x - co.center)) ^ (d - 2) =
        ∑ co ∈ Co, co.radius ^ (d - 2) * h co x :=
      Finset.sum_congr rfl fun co _ => radial_form hd (vecEuclideanNorm_nonneg _)
    have h2 : 0 ≤ ∑ co ∈ Co, co.radius ^ (d - 2) * h co x :=
      Finset.sum_nonneg fun co hco => mul_nonneg
        (pow_nonneg (hcores co (hCfin.mem_toFinset.mp hco)).1 _)
        (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)
    have h3 : ∑ α ∈ An, (min 1 (4 * (cRad d * α.radius) /
        vecEuclideanNorm (x - α.center))) ^ (d - 2) ≤ (p.capW0 n : ℝ) := by
      have h4 : ∀ α ∈ An, (min 1 (4 * (cRad d * α.radius) /
          vecEuclideanNorm (x - α.center))) ^ (d - 2) ≤ 1 := by
        intro α hα
        have hβ : (⟨α.center, α.radius, n + 1⟩ : Label d) ∈
            (run.state (n + 1) ω).labels := by
          rw [D.step_labels le_rfl]
          exact Or.inr ⟨γ, hγ, α, hAfin.mem_toFinset.mp hα, rfl⟩
        have h0 : 0 < α.radius := (D.admissible.1.1 _ hβ).1
        have hcr : 0 ≤ cRad d := by unfold cRad; positivity
        exact pow_le_one₀ (le_min zero_le_one (div_nonneg
          (mul_nonneg (by norm_num) (mul_nonneg hcr h0.le))
          (vecEuclideanNorm_nonneg _))) (min_le_left _ _)
      refine (Finset.sum_le_sum h4).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hAnc
    rw [h1]
    exact add_le_add (mul_le_mul_of_nonneg_right hHcap h2)
      (mul_le_mul_of_nonneg_left h3 hδ0)
  set G : Vec d → ℝ := M • ((H • ∑ co ∈ Co, (co.radius ^ (d - 2)) • h co) +
    fun _ => δ * (p.capW0 n : ℝ)) with hG
  have hfG : ∀ᵐ x ∂μ, ‖f x‖ ≤ G x := by
    have hac : μ ≪ volume.restrict Q := Measure.smul_absolutelyContinuous
    filter_upwards [hac.ae_le hle] with x hx
    rw [Real.norm_of_nonneg (hf0 x)]
    refine hx.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hprof x) hM
    simp only [hG, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
    exact h1
  set rm := p.S.r n ^ (1 - 1.97 * p.K.tau p.α) with hrm
  have hrm0 : 0 ≤ rm := Real.rpow_nonneg hr0.le _
  have hone : ∀ co ∈ Co, eLpNorm ((co.radius ^ (d - 2)) • h co) pp μ ≤
      ENNReal.ofReal (Crad * (rm / ℓ) ^ (d - 2)) := by
    intro co hco
    obtain ⟨h0, h1⟩ := hcores co (hCfin.mem_toFinset.mp hco)
    have h2 : eLpNorm (h co) pp μ ≤ ENNReal.ofReal (Crad * ℓ ^ (2 - (d : ℝ))) :=
      hrad y co.center ℓ hℓ
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (pow_nonneg h0 _)]
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg h0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (rm / ℓ) ^ (d - 2) = rm ^ (d - 2) * ℓ ^ (2 - (d : ℝ)) := radial_form hd hℓ.le
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 (d - 2))
      (mul_nonneg hCrad (Real.rpow_nonneg hℓ.le (2 - (d : ℝ))))
    refine h4.trans_eq ?_
    ring
  have hsum : eLpNorm (∑ co ∈ Co, (co.radius ^ (d - 2)) • h co) pp μ ≤
      ENNReal.ofReal ((p.capW0 n : ℝ) * (Crad * (rm / ℓ) ^ (d - 2))) := by
    refine (eLpNorm_sum_le hpp1).trans ?_
    refine (Finset.sum_le_sum hone).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hCoc) ?_)
    exact mul_nonneg hCrad (pow_nonneg (div_nonneg hrm0 hℓ.le) _)
  have hGnorm : eLpNorm G pp μ ≤ ENNReal.ofReal (M * (H * (p.capW0 n : ℝ) * Crad *
      (rm / ℓ) ^ (d - 2) + δ * (p.capW0 n : ℝ))) := by
    rw [hG, eLpNorm_const_smul, Real.enorm_of_nonneg hM, ENNReal.ofReal_mul hM]
    refine mul_le_mul_right ?_ _
    refine (eLpNorm_add_le hpp1).trans ?_
    have h1 : 0 ≤ H * (p.capW0 n : ℝ) * Crad * (rm / ℓ) ^ (d - 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hH0 (Nat.cast_nonneg _)) hCrad)
        (pow_nonneg (div_nonneg hrm0 hℓ.le) _)
    have h2 : 0 ≤ δ * (p.capW0 n : ℝ) := mul_nonneg hδ0 (Nat.cast_nonneg _)
    rw [ENNReal.ofReal_add h1 h2]
    refine add_le_add ?_ ?_
    · rw [eLpNorm_const_smul, Real.enorm_of_nonneg hH0]
      refine (mul_le_mul_right hsum _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hH0]
      congr 1
      ring
    · have hpp0 : pp ≠ 0 := (zero_lt_one.trans_le hpp1).ne'
      rw [eLpNorm_const _ hpp0 (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one,
        Real.enorm_of_nonneg h2]
  change eLpNorm f pp μ ≤ _
  have hfμ : AEStronglyMeasurable f μ := hf.smul_measure _
  exact (eLpNorm_mono_ae_real hfμ hfG).trans hGnorm

end IsotropicDrift.Construction

end
