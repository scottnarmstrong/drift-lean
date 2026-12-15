/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.StructureBounds
public import IsotropicDrift.Frozen.Defs.IsBigOGammaOne
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
import IsotropicDrift.Proofs.LocalFactor.Core
import IsotropicDrift.Proofs.LocalFactor.Stages
import IsotropicDrift.Proofs.LocalFactor.Boundary
import IsotropicDrift.Proofs.LocalFactor.Coefficient
import IsotropicDrift.Proofs.LocalFactor.DriftTail
import IsotropicDrift.Proofs.Cover.Instance
import IsotropicDrift.Proofs.Cover.Environment
import IsotropicDrift.Proofs.Density.CellMoments
import IsotropicDrift.Proofs.Density.ContactScale
import IsotropicDrift.Foundations.MainDeduction.Stage
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Proposition `p.factor` from `t.induction` and `p.cover`

The invariant density is the locally uniform limit of `ρ_n / ρ̄`. Its weak equation on `B_z`,
which is the only property used in the proof of `p.factor`, is the "Equation" step of the proof of
Theorem `t.structure`(iv) (Section 15): it uses the fields of stage `n` (regularity,
skewness and the moment bound (H6) of `t.induction`) and the residual bound of `p.cover`(ii) above
the minimal scale `X`. Both statements are hypotheses here, written out verbatim.
-/

public section

open PDE MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.LocalFactor

open Construction Foundations Foundations.RoughDrift

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A scale with the tail of `p.cover`(i) is finite almost surely. -/
private theorem ae_lt_top_of_tail (hd : 3 ≤ d) {X : Ω → ℝ≥0∞} {C : ℝ}
    (htail : ∀ R : ℝ, 1 ≤ R →
      P {ω | ENNReal.ofReal R < X ω} ≤ ENNReal.ofReal (C * R ^ (-((10 : ℝ) ^ 4 * d)))) :
    ∀ᵐ ω ∂P, X ω < ∞ := by
  have hexp : (0 : ℝ) < (10 : ℝ) ^ 4 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (C * R ^ (-((10 : ℝ) ^ 4 * d))))
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop hexp).const_mul C)
    rwa [mul_zero, ENNReal.ofReal_zero] at h
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  refine (measure_mono fun ω hω => ?_).trans (htail R hR)
  have h : X ω = ∞ := top_le_iff.mp (not_lt.mp hω)
  change ENNReal.ofReal R < X ω
  rw [h]
  exact ENNReal.ofReal_lt_top

/-- The limit `ρ̄` of the means does not vanish: otherwise `ρ_n → 0` on the unit cell, against
the negative moment of (H6). -/
private theorem rhobar_ne_zero (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d}
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} {run : Run d} (hα : 1 < p.α)
    (henv : IsRandomEnvironment a bs)
    (hreal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    (hrun : IsRun p kit P (realize a bs) run)
    (hind : ∀ n, InductionHypothesis p kit P (realize a bs) run n)
    {ρbar : ℝ} {ρ : Ω → Vec d → ℝ}
    (hρ : ∀ᵐ ω ∂P, TendstoLocallyUniformly
      (fun n => (run.state n (realize a bs ω)).fields.rho)
      (fun x => ρbar * ρ ω x) atTop) :
    ρbar ≠ 0 := by
  intro h0
  set Q := triadicCube d 0 with hQ
  set Υ := p.K.upsilon p.α with hΥ
  have hΥ1 : Υ ≠ 0 := by
    have := two_le_upsilon p.K hd hα
    omega
  have hQc : Q = cube (latticePoint (0 : Fin d → ℤ)) 1 := by
    have h : latticePoint (0 : Fin d → ℤ) = 0 := by
      funext i
      simp [latticePoint]
    rw [hQ, h, triadicCube, pow_zero]
  have hQball : Q = Metric.ball (0 : Vec d) (1 / 2) :=
    Foundations.PoincareForms.cube_eq_metric_ball 0 (by rw [pow_zero]; exact one_pos) |>.trans
      (by rw [pow_zero])
  have hQm : MeasurableSet Q := hQball ▸ measurableSet_ball
  have hQvol : volume.real Q = 1 := by
    rw [measureReal_def, hQball, Real.volume_pi_ball _ (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  let Y : ℕ → Ω → ℝ := fun n ω => ∫ x in Q, (run.state n (realize a bs ω)).fields.rho x
  let Z : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((Y n ω)⁻¹ ^ Υ)
  have hZm (n : ℕ) : AEMeasurable (Z n) P :=
    ((aemeasurable_cell_density henv hreal (hind n)).inv.pow_const Υ).ennreal_ofReal
  -- the moment bound
  have hZle (n : ℕ) : ∫⁻ ω, Z n ω ∂P ≤ ENNReal.ofReal (4 * 2 ^ Υ) := by
    refine le_trans (lintegral_mono_ae ?_) ((hind n).h6 0)
    filter_upwards [hreal] with ω hω
    refine le_trans ?_ le_add_self
    set f := (run.state n (realize a bs ω)).fields.rho with hf
    have hfc : Continuous f := (hrun.representative n (realize a bs ω)).1.1
    have hfpos : ∀ x, 0 < f x := ((hind n).h3 _ hω).2.2.1
    change ENNReal.ofReal ((∫ x in Q, f x)⁻¹ ^ Υ) ≤
      ⨆ x ∈ cube (latticePoint (0 : Fin d → ℤ)) 1, ENNReal.ofReal ((f x)⁻¹ ^ Υ)
    rw [← hQc]
    set s := ⨆ x ∈ Q, ENNReal.ofReal ((f x)⁻¹ ^ Υ) with hs
    by_cases htop : s = ∞
    · rw [htop]
      exact le_top
    have h0Q : (0 : Vec d) ∈ Q := by
      rw [hQball]
      exact Metric.mem_ball_self (by norm_num)
    have hle (x : Vec d) (hx : x ∈ Q) : (f x)⁻¹ ^ Υ ≤ s.toReal := by
      have h : ENNReal.ofReal ((f x)⁻¹ ^ Υ) ≤ s :=
        le_iSup₂ (f := fun x (_ : x ∈ Q) => ENNReal.ofReal ((f x)⁻¹ ^ Υ)) x hx
      have h' := ENNReal.toReal_mono htop h
      rwa [ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr (hfpos x).le) _)] at h'
    have hs0 : 0 < s.toReal :=
      (pow_pos (inv_pos.mpr (hfpos 0)) Υ).trans_le (hle 0 h0Q)
    set m := (s.toReal ^ ((Υ : ℝ)⁻¹))⁻¹ with hm
    have hm0 : 0 < m := inv_pos.mpr (Real.rpow_pos_of_pos hs0 _)
    have hmpow : m⁻¹ ^ Υ = s.toReal := by
      rw [hm, inv_inv, Real.rpow_inv_natCast_pow hs0.le hΥ1]
    have hmle (x : Vec d) (hx : x ∈ Q) : m ≤ f x := by
      have h : (f x)⁻¹ ≤ m⁻¹ :=
        (pow_le_pow_iff_left₀ (inv_nonneg.mpr (hfpos x).le) (inv_nonneg.mpr hm0.le)
          hΥ1).mp (hmpow ▸ hle x hx)
      exact (inv_le_inv₀ (hfpos x) hm0).mp h
    have hint : IntegrableOn f Q := by
      rw [hQball]
      exact (hfc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec d)
        (1 / 2))).mono_set Metric.ball_subset_closedBall
    have hfin : volume Q ≠ ∞ := by
      rw [hQball]
      exact measure_ball_lt_top.ne
    have hY : m ≤ ∫ x in Q, f x := by
      have h := setIntegral_ge_of_const_le_real hQm hfin hmle hint
      rwa [hQvol, mul_one] at h
    have h : (∫ x in Q, f x)⁻¹ ^ Υ ≤ s.toReal := by
      rw [← hmpow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hm0.le.trans hY))
        (inv_anti₀ hm0 hY) Υ
    exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_toReal_le
  -- the densities vanish on the cell
  have hZtop : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 ∞) := by
    filter_upwards [hρ, hreal] with ω hlim hω
    have huni : TendstoUniformlyOn (fun n => (run.state n (realize a bs ω)).fields.rho)
        (fun x => ρbar * ρ ω x) atTop (Metric.closedBall (0 : Vec d) (1 / 2)) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall _ _)).mp hlim.tendstoLocallyUniformlyOn
    have hYpos (n : ℕ) : 0 < Y n ω := by
      set f := (run.state n (realize a bs ω)).fields.rho with hf
      have hfc : Continuous f := (hrun.representative n (realize a bs ω)).1.1
      have hfpos : ∀ x, 0 < f x := ((hind n).h3 _ hω).2.2.1
      obtain ⟨x₀, -, hmin⟩ := (isCompact_closedBall (0 : Vec d) (1 / 2)).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hfc.continuousOn
      have hint : IntegrableOn f Q := by
        rw [hQball]
        exact (hfc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec d)
          (1 / 2))).mono_set Metric.ball_subset_closedBall
      have hfin : volume Q ≠ ∞ := by
        rw [hQball]
        exact measure_ball_lt_top.ne
      have h := setIntegral_ge_of_const_le_real hQm hfin (c := f x₀) (fun x hx =>
        isMinOn_iff.mp hmin x (Metric.ball_subset_closedBall (hQball ▸ hx))) hint
      rw [hQvol, mul_one] at h
      exact (hfpos x₀).trans_le h
    have hYlim : Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni (ε / 2) (half_pos hε)] with n hn
      have h : ‖Y n ω‖ ≤ ε / 2 * volume.real Q := by
        refine norm_setIntegral_le_of_norm_le_const (by
          rw [hQball]
          exact measure_ball_lt_top) fun x hx => ?_
        have h := hn x (Metric.ball_subset_closedBall (hQball ▸ hx))
        rw [h0, zero_mul, dist_zero_left] at h
        exact h.le
      rw [hQvol, mul_one] at h
      rw [dist_zero_right]
      exact lt_of_le_of_lt h (half_lt_self hε)
    have hinv : Tendsto (fun n => (Y n ω)⁻¹) atTop atTop :=
      (tendsto_nhdsWithin_iff.mpr ⟨hYlim, Eventually.of_forall hYpos⟩).inv_tendsto_nhdsGT_zero
    exact ENNReal.tendsto_ofReal_atTop.comp ((tendsto_pow_atTop hΥ1).comp hinv)
  -- Fatou
  have hF := lintegral_liminf_le' (μ := P) (u := atTop) hZm
  have hL : ∫⁻ ω, liminf (fun n => Z n ω) atTop ∂P = ∞ := by
    have h : (fun ω => liminf (fun n => Z n ω) atTop) =ᵐ[P] fun _ => ∞ :=
      hZtop.mono fun ω hω => hω.liminf_eq
    rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]
  have hR : liminf (fun n => ∫⁻ ω, Z n ω ∂P) atTop ≤ ENNReal.ofReal (4 * 2 ^ Υ) :=
    liminf_le_of_frequently_le' (Frequently.of_forall hZle)
  rw [hL] at hF
  exact ENNReal.ofReal_ne_top (top_le_iff.mp (hF.trans hR))

/-- **The weak equation of the invariant density** on `B_z` (Section 15), for one
construction, from the induction hypothesis at every stage and the bounds of `p.cover`(ii) above a
scale with the tail of `p.cover`(i). -/
private theorem ae_density_equation (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d}
    {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} {run : Run d} (hα : 1 < p.α)
    (hη : 0 < p.η) (hLam1 : 1 ≤ p.Lam) (hLam : p.Lam ≤ 1 + 1 / 64)
    (henv : IsRandomEnvironment a bs) (hell : Ellipticity P 1 p.Lam a)
    (hscale : ScaleDecomposition P 1 p.η p.α a bs)
    {b : Ω → Vec d → Vec d} (hb : IsDriftLimit P bs b)
    (hrun : IsRun p kit P (realize a bs) run)
    (hind : ∀ n, InductionHypothesis p kit P (realize a bs) run n)
    {X : Ω → ℝ≥0∞} {C CB : ℝ}
    (htail : ∀ R : ℝ, 1 ≤ R →
      P {ω | ENNReal.ofReal R < X ω} ≤ ENNReal.ofReal (C * R ^ (-((10 : ℝ) ^ 4 * d))))
    (hbounds : ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      let st := run.state (p.S.stage m) (realize a bs ω)
      X ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
        StructureBounds p.S CB (realize a bs ω).a (b ω) (p.S.stage m)
          (run.sigma (p.S.stage m)) st.fields.rho st.fields.drho st.fields.h st.fields.dh
          st.labels m ∅)
    {ρbar : ℝ} {ρ : Ω → Vec d → ℝ}
    (hρ : ∀ᵐ ω ∂P, Continuous (ρ ω) ∧ (∀ x, 0 < ρ ω x) ∧
      TendstoLocallyUniformly (fun n => (run.state n (realize a bs ω)).fields.rho)
        (fun x => ρbar * ρ ω x) atTop)
    (z : Vec d) :
    ∀ᵐ ω ∂P, ∃ ρH : H1Function (eBall z (Real.sqrt d)), ρH.toFun = ρ ω ∧
      IsWeakAdjointSol (a ω) (b ω) (eBall z (Real.sqrt d)) ρH := by
  have hreal := IsotropicDrift.Cover.ae_inRealizationSpace hd hα hη henv hell hscale
  have hρbar : ρbar ≠ 0 :=
    rhobar_ne_zero hd hα henv hreal hrun hind (hρ.mono fun _ h => h.2.2)
  have hr := localFactor_radius_pos hd
  have hr2 : (0 : ℝ) < 2 * Real.sqrt d := mul_pos two_pos hr
  have hUb : Bornology.IsBounded (eBall z (2 * Real.sqrt d)) :=
    localFactor_isBounded_eBall z hr2
  filter_upwards [hreal, ae_lt_top_of_tail hd htail, hbounds, hρ,
    localFactor_ae_memLp_drift hd hα hη henv hell hscale hb] with ω hω hXω hbω hρω hbLp
  obtain ⟨hρc, hρpos, hlim⟩ := hρω
  -- scales above the minimal scale
  obtain ⟨m₀, hm₀⟩ := ENNReal.exists_nat_gt hXω.ne
  let m : ℕ → ℕ := fun k => m₀ + k + 1
  let N : ℕ → ℕ := fun k => p.S.stage (m k)
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ m₀ + k + 1 by omega) tendsto_id
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    obtain ⟨R₀, hR₀⟩ := MainDeduction.stage_bounds p.S
    have hτ : p.K.tau p.α < 1 := p.K.tau_bounds.1.trans_lt (by norm_num)
    have hc : 0 < 1 - p.K.tau p.α / 4 := by linarith only [hτ]
    have h3 : Tendsto (fun k => (3 : ℝ) ^ (m k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).comp hm
    have hlin : Tendsto (fun k => (1 - p.K.tau p.α / 4) * (m k : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop hc
    filter_upwards [h3.eventually_ge_atTop R₀, hlin.eventually_ge_atTop (p.S.m j : ℝ)]
      with k hk hk'
    exact (hR₀ (m k) hk).2.1 j hk'
  have hX (k : ℕ) : X ω ≤ ENNReal.ofReal ((3 : ℝ) ^ (m k)) := by
    refine hm₀.le.trans ?_
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : m₀ ≤ 3 ^ (m k) :=
      (show m₀ ≤ m₀ + k + 1 by omega).trans (Nat.lt_pow_self (by norm_num)).le
    exact_mod_cast h1
  let st : ℕ → State d := fun k => run.state (N k) (realize a bs ω)
  have hrep (k : ℕ) := (hrun.representative (N k) (realize a bs ω)).1
  have h3 (k : ℕ) := (hind (N k)).h3 _ hω
  have hs (k : ℕ) : StructureBounds p.S CB (a ω) (b ω) (N k) (run.sigma (N k))
      (st k).fields.rho (st k).fields.drho (st k).fields.h (st k).fields.dh (st k).labels
      (m k) ∅ := hbω (m k) (show 1 ≤ m₀ + k + 1 by omega) (hX k)
  -- coefficient and drift near `B_z`
  have hLam' : p.Lam ≤ 1 + (1 / 2 : ℝ) ^ 2 / 16 := by
    refine hLam.trans_eq ?_
    norm_num
  have hn := localFactor_near_identity (ω := realize a bs ω) (c := 1 / 2) hω hLam1
    (by norm_num) (by norm_num) hLam'
  have hn' : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a ω x - 1) ξ) ≤ 1 / 2 * vecEuclideanNorm ξ := hn
  have hnear := ae_restrict_of_ae (s := eBall z (2 * Real.sqrt d)) hn'
  have ham : AEStronglyMeasurable (a ω) volume := hω.1
  have hbB := hbLp.2 _ hUb
  -- uniform convergence near `B_z`
  have huni : TendstoUniformlyOn (fun k => (st k).fields.rho) (fun x => ρbar * ρ ω x) atTop
      (eBall z (2 * Real.sqrt d)) := by
    have h : TendstoUniformlyOn (fun n => (run.state n (realize a bs ω)).fields.rho)
        (fun x => ρbar * ρ ω x) atTop (closure (eBall z (2 * Real.sqrt d))) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        hUb.isCompact_closure).mp hlim.tendstoLocallyUniformlyOn
    intro u hu
    exact hN.eventually ((h.mono subset_closure) u hu)
  have hρlim : Continuous (fun x => ρbar * ρ ω x) := continuous_const.mul hρc
  obtain ⟨R, hR⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hρlim.continuousOn
  have hbdd : ∀ᶠ k in atTop, ∀ x ∈ eBall z (2 * Real.sqrt d),
      0 < (st k).fields.rho x ∧ (st k).fields.rho x ≤ R + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni 1 one_pos] with k hk x hx
    refine ⟨(h3 k).2.2.1 x, ?_⟩
    have h1 := hk x hx
    rw [dist_comm, Real.dist_eq, abs_lt] at h1
    have h2 := (le_abs_self _).trans (hR x (subset_closure hx))
    linarith only [h1.2, h2]
  have hp : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hmeas (k : ℕ) : AEStronglyMeasurable (fun x => vecEuclideanNorm
      (gaugedDrift (a ω) (b ω) (st k).fields.rho (st k).fields.drho (st k).fields.dh x))
      (volume.restrict (eBall z (2 * Real.sqrt d))) := by
    have : IsFiniteMeasure (volumeOn (eBall z (2 * Real.sqrt d))) :=
      isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
    have hac := localFactor_isBoundedCoercive (le_refl (1 / 2 : ℝ)) ham.restrict hnear
    have hflux := memVectorL2On_matVecMul_transpose hac
      (G := (st k).fields.drho) fun i => (((hrep k).2.2.2.2 _ hUb).1 i).mono_exponent hp
    have hG : AEStronglyMeasurable
        (gaugedDrift (a ω) (b ω) (st k).fields.rho (st k).fields.drho (st k).fields.dh)
        (volume.restrict (eBall z (2 * Real.sqrt d))) := by
      refine (aemeasurable_pi_iff.mpr fun j => ?_).aestronglyMeasurable
      have h1 := (hflux j).aestronglyMeasurable.aemeasurable
      have h2 : AEMeasurable (fun x => (st k).fields.rho x * b ω x j)
          (volume.restrict (eBall z (2 * Real.sqrt d))) :=
        (hrep k).1.measurable.aemeasurable.mul (hbB j).aestronglyMeasurable.aemeasurable
      have h4 : AEMeasurable (fun x => ∑ i, (st k).fields.dh i j x i)
          (volume.restrict (eBall z (2 * Real.sqrt d))) :=
        Finset.aemeasurable_fun_sum _ fun i _ =>
          (((hrep k).2.2.2.2 _ hUb).2 i j i).aestronglyMeasurable.aemeasurable
      exact (h1.add h2).sub h4
    exact continuous_vecEuclideanNorm.comp_aestronglyMeasurable hG
  have herr := localFactor_residual_tendsto hd z p.S CB (le_refl (1 / 2 : ℝ)) hnear m N hm
    (fun k => run.sigma (N k)) (fun k => (st k).fields.rho) (fun k => (st k).fields.drho)
    (fun k => (st k).fields.h) (fun k => (st k).fields.dh) (fun k => (st k).labels) hs
    (fun k => (h3 k).2.2.2.1) (R + 1) hbdd hmeas
  obtain ⟨v, hv, hsol⟩ := localFactor_equation_of_stages hd z (le_refl (1 / 2 : ℝ))
    ham.restrict hnear hbB (fun k => (st k).fields.rho) (fun k => (st k).fields.drho)
    (fun k => (st k).fields.h) (fun k => (st k).fields.dh) (fun k => (hrep k).1)
    (fun k => (hrep k).2.2.1) (fun k => (hrep k).2.2.2.1) (fun k => (hrep k).2.2.2.2)
    (fun k => (h3 k).2.2.2.1) _ hρlim huni herr
  refine ⟨ρbar⁻¹ • v + (0 : ℝ) • v, ?_, localFactor_adjointSol_lincomb hsol hsol ρbar⁻¹ 0⟩
  funext x
  change ρbar⁻¹ * v x + 0 * v x = ρ ω x
  rw [show v x = ρbar * ρ ω x from congrFun hv x, zero_mul, add_zero,
    inv_mul_cancel_left₀ hρbar]

/-- **Proposition `p.factor`** (the statement `local_factor`, Section 15) from
Theorem `t.induction` (the statement `induction`) and Proposition `p.cover` (the statement
`minimal_scales`), with the exact conclusion of the statement. -/
theorem local_factor_of_inputs (hd : 3 ≤ d)
    -- `t.induction` (Section 3)
    (h_induction :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        IsRun p kit P X run →
        ∀ n, InductionHypothesis p kit P X run n)
    -- `p.cover` (Section 15)
    (h_minimal_scales :
      ForConstructionsScaleConstK (ℝ × (ℝ → ℝ × ℝ × ℝ))
        fun cst p kit _ _ P X =>
        ∀ b, IsDriftLimit P (fun m ω => (X ω).b m) b →
        ∀ run : Run d, IsRun p kit P X run →
        ∀ RD R₀ c C : ℝ, cst.2 RD = (R₀, c, C) →
        RD ≤ R₀ ∧ 1 ≤ R₀ ∧ 0 < c ∧
        ∃ Xbd Xs : _ → ℝ≥0∞, Measurable Xbd ∧ Measurable Xs ∧
          (∀ ω, ENNReal.ofReal R₀ ≤ Xbd ω ∧ Xbd ω ≤ Xs ω) ∧
          -- (i)
          (∀ R : ℝ, 1 ≤ R →
            P {ω | ENNReal.ofReal R < Xbd ω} ≤
                ENNReal.ofReal (C * Real.exp (-c * Real.log R ^ 2)) ∧
              P {ω | ENNReal.ofReal R < Xs ω} ≤
                ENNReal.ofReal (C * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
          -- (ii)
          ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
            let st := run.state (p.S.stage m) (X ω)
            (Xbd ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
              StructureBoundsAt p.S cst.1 (X ω).a (b ω) (run.sigma (p.S.stage m)) st.fields.rho
                st.fields.drho st.fields.h st.fields.dh st.labels m) ∧
            (Xs ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
              StructureBounds p.S cst.1 (X ω).a (b ω) (p.S.stage m) (run.sigma (p.S.stage m))
                st.fields.rho st.fields.drho st.fields.h st.fields.dh st.labels m ∅ ∧
              ∃ l : ℕ, (3 : ℝ) ^ l ≤ 2 * (3 : ℝ) ^ (p.K.tau p.α * m / 2) ∧ l ≤ m ∧
                ∀ z : Fin d → ℤ,
                  let Q := cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l)
                  Q ⊆ triadicCube d m →
                  |(⨍ x in Q, st.fields.rho x) - meanDensity P X run (p.S.stage m)| ≤
                      (3 : ℝ) ^ (-(p.K.tau p.α ^ 2 * m / 4)) ∧
                    (⨍ x in Q, st.fields.rho x ^ 2) ≤ 9)) :
    ForConstructionsKC fun C p kit _ _ P X =>
      ∀ b, IsDriftLimit P (fun m ω => (X ω).b m) b →
      ∀ run : Run d, IsRun p kit P X run →
      ∀ ρbar : ℝ, Tendsto (meanDensity P X run) atTop (𝓝 ρbar) →
      ∀ ρ : _ → PDE.Vec d → ℝ,
        (∀ᵐ ω ∂P, Continuous (ρ ω) ∧ (∀ x, 0 < ρ ω x) ∧
          TendstoLocallyUniformly (fun n => (run.state n (X ω)).fields.rho)
            (fun x => ρbar * ρ ω x) atTop) →
      ∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (Real.sqrt d)
        (∀ᵐ ω ∂P, UniquelySolvable (IsUnitAdjointSolution B (X ω).a (b ω))) ∧
        ∃ Hz : _ → PDE.Vec d → ℝ, (∀ x, Measurable fun ω => Hz ω x) ∧
          (∀ᵐ ω ∂P, ContinuousOn (Hz ω) B ∧ (∀ x ∈ B, 0 < Hz ω x) ∧
            ∀ u, IsUnitAdjointSolution B (X ω).a (b ω) u →
              u.toFun =ᵐ[volume.restrict B] Hz ω) ∧
          IsBigOGammaOne P (fun ω => ⨆ x ∈ B, ENNReal.ofReal |Real.log (Hz ω x)|)
            (C * p.η) ∧
          ∀ᵐ ω ∂P, ∀ x ∈ B,
            (∃ y, PDE.vecEuclideanNorm (y - latticePoint z) = Real.sqrt d ∧
                ρ ω y ≤ ρ ω x / Hz ω x) ∧
              ∃ y, PDE.vecEuclideanNorm (y - latticePoint z) = Real.sqrt d ∧
                ρ ω x / Hz ω x ≤ ρ ω y := by
  intro κ
  obtain ⟨C, hcore⟩ := local_factor_of_density_equation hd κ
  refine ⟨C, ?_⟩
  have hall := Cover.eventuallyDim_and (Cover.eventuallyDim_and hcore (h_induction κ))
    (h_minimal_scales κ)
  refine Cover.eventuallyDim_mono hall fun K E h α hα hαd => ?_
  obtain ⟨⟨e1, e2⟩, e3⟩ := h
  have e1 := e1 α hα hαd
  have e2 := e2 α hα hαd
  have e3 := e3 α hα hαd
  unfold EventuallyScales at e1 e2 ⊢
  unfold EventuallyScalesConst at e3
  filter_upwards [e1, e2, e3, eventually_ge_atTop 1] with m e1 e2 e3 hm
  let S₀ : ScaleParameters K α := ⟨hα, m, hm⟩
  obtain ⟨cst, e3⟩ := e3 S₀ rfl
  filter_upwards [e1, e2, e3, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64)]
    with η e1 e2 e3 hη
  intro S hS Lam h1 h2 Ω _ P _ a bs henv hstat hell hscale hsym kit hkit b hb run hrun ρbar _
    ρ hρ z
  have hS₀ : S = S₀ := by
    cases S
    subst hS
    rfl
  subst hS₀
  have hind := e2 S₀ rfl Lam h1 h2 Ω P a bs henv hstat hell hscale hsym kit hkit run hrun
  have hcover := e3 Lam h1 h2 Ω P a bs henv hstat hell hscale hsym kit hkit b hb run hrun
  have hmain := e1 S₀ rfl Lam h1 h2 Ω P a bs henv hstat hell hscale hsym kit hkit b hb ρ
    (hρ.mono fun _ h => ⟨h.1, h.2.1⟩) z
  refine hmain ?_
  obtain ⟨-, -, -, Xbd, Xs, -, -, -, htail, hbounds⟩ :=
    hcover 0 (cst.2 0).1 (cst.2 0).2.1 (cst.2 0).2.2 rfl
  exact ae_density_equation (p := ⟨K, E, α, S₀, η, Lam⟩) (kit := kit) hd hα hη.1 h1
    (h2.trans (add_le_add le_rfl hη.2)) henv hell hscale hb hrun hind
    (fun R hR => (htail R hR).2) (hbounds.mono fun ω h m hm hX => ((h m hm).2 hX).1) hρ
    (latticePoint z)

end IsotropicDrift.LocalFactor
