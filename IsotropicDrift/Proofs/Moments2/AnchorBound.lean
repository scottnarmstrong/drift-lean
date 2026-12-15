/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Frozen.Defs.BallUnion
import IsotropicDrift.Proofs.Moments2.Obstacle
import IsotropicDrift.Proofs.SweepInstall.Cutoff
import IsotropicDrift.Proofs.Merge.Repair
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-!
# The value of `f = log ρ_b` at the anchor and at the observation point
(Section 14)

* `(H3)` at `b - 1`, the closeness clause of `p.update`(a) at step `b - 1` and continuity give
  `|ρ'_b(x_A) - 1| ≤ c_eff` off `𝒦_{b-1}`.
* `g^{(b)}_all(x_A) = g_γ(x_A)`, and the bounds of `l.unit`(i) give `g_all(x_A)^{±1} ≤ H₀^N`,
  hence `|f(x_A)| ≤ log(2 H₀^N)`.
* The observation point `p_obs ∈ □̄_z` with `|f(p_obs)| = log M_b` exists.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- An a.e. bound of a continuous function on an open set holds everywhere on it. -/
theorem mom_le_of_ae_le {U : Set (Vec d)} (hU : IsOpen U) {g : Vec d → ℝ} (hg : Continuous g)
    {C : ℝ} (h : ∀ᵐ x ∂volume.restrict U, g x ≤ C) : ∀ x ∈ U, g x ≤ C := by
  intro x hx
  by_contra hlt
  have ho : IsOpen (U ∩ {y | C < g y}) := hU.inter (isOpen_lt continuous_const hg)
  have h0 : volume (U ∩ {y | C < g y}) = 0 := by
    rw [ae_restrict_iff' hU.measurableSet] at h
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp h)
    change ¬ (y ∈ U → g y ≤ C)
    exact fun hc => (not_le.mpr hy.2) (hc hy.1)
  exact (ho.measure_pos volume ⟨x, hx, not_le.mp hlt⟩).ne' h0

/-- **The updated density at the anchor** (Section 14). Let `x ∉ 𝒦(ℋ_n)`. From the
bound of (H3) at stage `n` and the closeness clause of `p.update`(a) at step `n`,
`|ρ'_{n+1}(x) - 1| ≤ c_eff`. The hypotheses `hK`, `hU`, `hW` are the inclusions of
`mom_obstacle_inclusions`. -/
theorem mom_updated_at_anchor (hd : 0 < d) {p : ConstructionParams d} {n : ℕ}
    (st : State d) (upd : FieldPair d)
    (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hK : ballUnion 2.5 st.labels ⊆ oldObstacle p st.labels)
    (hU : removedSet p n st.labels ⊆ ballUnion 1.51 st.labels)
    (hW : dilatedSet p n st.labels 4 ⊆ ballUnion 1.51 st.labels)
    (hρ' : Continuous upd.rho)
    (h3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ)
    (hupd : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ dilatedSet p n st.labels 4 →
      |upd.rho x - st.fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)))
    {x : Vec d} (hx : x ∉ oldObstacle p st.labels) :
    |upd.rho x - 1| ≤ p.K.cEff := by
  set Cl := ⋃ β ∈ st.labels, closedEBall β.center (2 * β.radius) with hCl
  have hclosed : IsClosed Cl :=
    mom_isClosed_closed_balls p.S.one_lt_alpha hH (by norm_num) Subset.rfl
  have hCK : Cl ⊆ oldObstacle p st.labels := by
    refine Subset.trans (fun y hy => ?_) hK
    obtain ⟨β, hβ, hy⟩ := mem_iUnion₂.mp hy
    have hr := (hH.1.1 β hβ).1
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    change vecEuclideanNorm (y - β.center) < 2.5 * β.radius
    change vecEuclideanNorm (y - β.center) ≤ 2 * β.radius at hy
    linarith only [hy, hr]
  have h151 : ballUnion 1.51 st.labels ⊆ Cl := by
    intro y hy
    obtain ⟨β, hβ, hy⟩ := mem_iUnion₂.mp hy
    have hr := (hH.1.1 β hβ).1
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    change vecEuclideanNorm (y - β.center) < 1.51 * β.radius at hy
    change vecEuclideanNorm (y - β.center) ≤ 2 * β.radius
    linarith only [hy, hr]
  refine mom_le_of_ae_le hclosed.isOpen_compl (g := fun y => |upd.rho y - 1|)
    ((hρ'.sub continuous_const).abs) ?_ x (fun h => hx (hCK h))
  rw [ae_restrict_iff' hclosed.isOpen_compl.measurableSet]
  filter_upwards [h3, hupd] with y h3y hy hyC
  have h1 := h3y (fun h => hyC (h151 (hU h))) (basisVec ⟨0, hd⟩)
  rw [vecEuclideanNorm_basisVec, mul_one] at h1
  have h1' := (vecEuclideanNorm_nonneg _).trans h1
  have h2 := hy (fun h => hyC (h151 (hW h)))
  have hc := p.K.cEff_pos
  have hpow1 : (0 : ℝ) < 2 ^ (-((n : ℝ) + 1)) := Real.rpow_pos_of_pos two_pos _
  have hpow4 : (2 : ℝ) ^ (-((n : ℝ) + 4)) ≤ 1 / 2 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h : (2 : ℝ) ^ (-((n : ℝ) + 4)) ≤ 2 ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hn])
    rwa [Real.rpow_neg_one, inv_eq_one_div] at h
  have htri := abs_sub_le (upd.rho y) (st.fields.rho y) 1
  have e1 := mul_le_mul_of_nonneg_left hpow4 hc.le
  have e2 := mul_nonneg hc.le hpow1.le
  linarith only [htri, h1', h2, e1, e2]

/-- **The anchor bound** (Section 14). For an installation `next` of step `n` and an
admitted group `γ` with `N` cores, at a point `x ∈ W_γ ∖ ⋃_i B̄_{3.5 r_i}(y_i)` with
`|ρ'(x) - 1| ≤ c_eff`: the installed density is `g ρ'` with `g = g^{(b)}_all(x)`,
`g^{±1} ≤ H₀^N`, and `|log ρ_b(x)| ≤ log (2 H₀^N)`. The hypothesis `hunit` is the clause (i) of
the statement `l.unit` for `γ`. -/
theorem mom_anchor_bound (c : RepairCtx d) (kit : Kit d) {n : ℕ} {next : FieldPair d}
    (hinst : c.InstallRel kit n next) (hupd : Continuous (c.upd n).rho)
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n)
    (hunit : ∀ (u : Vec d → ℝ) (du : Vec d → Vec d),
      c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
      ∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
        ((2 * c.p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
          u x ≤ (2 * c.p.K.cShell) ^ (groupCores γ).ncard)
    {x : Vec d} (hxγ : x ∈ repairBall γ)
    (hxco : ∀ co ∈ groupCores γ, x ∉ closedEBall co.center (3.5 * co.radius))
    (hx1 : |(c.upd n).rho x - 1| ≤ c.p.K.cEff) :
    ∃ w : GroupBall d → InstallWitness d, (∀ γ' ∈ c.admitted n, c.IsWitness n γ' (w γ')) ∧
      next.rho x = c.gAll n w x * (c.upd n).rho x ∧
      ((2 * c.p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ c.gAll n w x ∧
      c.gAll n w x ≤ (2 * c.p.K.cShell) ^ (groupCores γ).ncard ∧
      0 < next.rho x ∧
      |Real.log (next.rho x)| ≤
        Real.log (2 * (2 * c.p.K.cShell) ^ (groupCores γ).ncard) := by
  obtain ⟨hrep, w, hw, hρ, _⟩ := hinst
  set H := (2 * c.p.K.cShell) ^ (groupCores γ).ncard with hHdef
  have hH1 : 1 ≤ H := by
    refine one_le_pow₀ ?_
    have := c.p.K.two_le_cShell
    linarith only [this]
  have hH0 : 0 < H := lt_of_lt_of_le one_pos hH1
  have hrad : 0 < γ.radius := by
    have h : vecEuclideanNorm (x - γ.center) < 2 * γ.radius := hxγ
    linarith only [h, vecEuclideanNorm_nonneg (x - γ.center)]
  have hopen : IsOpen (repairBall γ) :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hone (y : Vec d) (hy : y ∈ repairBall γ) : c.gAll n w y = c.gGroup n γ (w γ) y := by
    unfold RepairCtx.gAll
    have h : c.admitted n ∩ Function.mulSupport (fun γ' => c.gGroup n γ' (w γ') y) =
        {γ} ∩ Function.mulSupport (fun γ' => c.gGroup n γ' (w γ') y) := by
      ext γ'
      constructor
      · rintro ⟨hγ', hs⟩
        refine ⟨?_, hs⟩
        by_contra hne
        refine hs ?_
        have hy' : y ∉ repairBall γ' := fun hy' =>
          disjoint_left.mp (c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n
            hγ'.2.1 hγ.2.1 hne) hy' hy
        exact ite_eq_right hy'
      · rintro ⟨rfl, hs⟩
        exact ⟨hγ, hs⟩
    rw [← finprod_mem_inter_mulSupport, h, finprod_mem_inter_mulSupport, finprod_mem_singleton]
  have hucont := (hw γ hγ).2.1
  set G : Vec d → ℝ := fun y => 1 + c.zeta n γ y * ((w γ).u y - 1) with hG
  have hzeta : Continuous (c.zeta n γ) := by
    unfold RepairCtx.zeta
    exact continuous_const.min
      (((continuous_const.sub (distN_continuous c n γ.center)).max continuous_const).div_const _)
  have hGc : ContinuousOn G (repairBall γ) :=
    continuousOn_const.add (hzeta.continuousOn.mul (hucont.sub continuousOn_const))
  have hgG (y : Vec d) (hy : y ∈ repairBall γ) : c.gAll n w y = G y := by
    rw [hone y hy]; exact ite_eq_left hy
  have heq : EqOn next.rho (fun y => G y * (c.upd n).rho y) (repairBall γ) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hopen hrep.1.continuousOn
      (hGc.mul hupd.continuousOn)
    filter_upwards [ae_restrict_of_ae hρ, ae_restrict_mem hopen.measurableSet] with y hy hym
    rw [hy, hgG y hym]
  have hval : next.rho x = c.gAll n w x * (c.upd n).rho x := by
    rw [hgG x hxγ]; exact heq hxγ
  have hu := hunit (w γ).u (w γ).du (hw γ hγ).1 hucont x
    ⟨hxγ, fun h => by
      obtain ⟨co, hco, h⟩ := mem_iUnion₂.mp h
      exact hxco co hco h⟩
  have hz0 : 0 ≤ c.zeta n γ x := by
    unfold RepairCtx.zeta
    exact le_min zero_le_one
      (div_nonneg (le_max_right _ _) (mul_nonneg (by norm_num) hrad.le))
  have hz1 : c.zeta n γ x ≤ 1 := min_le_left _ _
  have hHinv : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH1
  have hg : H⁻¹ ≤ c.gAll n w x ∧ c.gAll n w x ≤ H := by
    have hge : c.gAll n w x =
        (1 - c.zeta n γ x) * 1 + c.zeta n γ x * (w γ).u x := by
      rw [hgG x hxγ, hG]; ring
    have h1z : 0 ≤ 1 - c.zeta n γ x := sub_nonneg.mpr hz1
    constructor
    · have a := mul_le_mul_of_nonneg_left hHinv h1z
      have b := mul_le_mul_of_nonneg_left hu.1 hz0
      have e : (1 - c.zeta n γ x) * H⁻¹ + c.zeta n γ x * H⁻¹ = H⁻¹ := by ring
      rw [hge]; linarith only [a, b, e]
    · have a := mul_le_mul_of_nonneg_left hH1 h1z
      have b := mul_le_mul_of_nonneg_left hu.2 hz0
      have e : (1 - c.zeta n γ x) * H + c.zeta n γ x * H = H := by ring
      rw [hge]; linarith only [a, b, e]
  have hc := c.p.K.cEff_le
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx1
  have hρlo : 1 / 2 ≤ (c.upd n).rho x := by linarith only [hlo, hc]
  have hρhi : (c.upd n).rho x ≤ 2 := by linarith only [hhi, hc]
  have hg0 : 0 < c.gAll n w x := lt_of_lt_of_le (inv_pos.mpr hH0) hg.1
  have hρ0 : 0 < (c.upd n).rho x := lt_of_lt_of_le (by norm_num) hρlo
  have hpos : 0 < next.rho x := hval ▸ mul_pos hg0 hρ0
  refine ⟨w, hw, hval, hg.1, hg.2, hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h : (2 * H)⁻¹ ≤ next.rho x := by
      rw [hval, mul_inv, mul_comm 2⁻¹]
      exact mul_le_mul hg.1 (by linarith only [hρlo]) (by norm_num) hg0.le
    have hl := Real.log_le_log (inv_pos.mpr (mul_pos two_pos hH0)) h
    rwa [Real.log_inv] at hl
  · have h : next.rho x ≤ 2 * H := by
      rw [hval, mul_comm 2]
      exact mul_le_mul hg.2 hρhi hρ0.le hH0.le
    exact Real.log_le_log hpos h

/-- **The observation point** (Section 14): for a positive continuous `ρ` there is
`p_obs ∈ □̄_z` with `|log ρ(p_obs)| = log M`, `M = sup_{□̄_z} (ρ ∨ ρ⁻¹)`, and `|log ρ|` is
largest there. -/
theorem mom_observation_point {ρ : Vec d → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    (z : Fin d → ℤ) :
    ∃ pobs ∈ closure (cube (latticePoint z) 1),
      (∀ x ∈ closure (cube (latticePoint z) 1), |Real.log (ρ x)| ≤ |Real.log (ρ pobs)|) ∧
      IsGreatest ((fun x => max (ρ x) (ρ x)⁻¹) '' closure (cube (latticePoint z) 1))
        (max (ρ pobs) (ρ pobs)⁻¹) ∧
      |Real.log (ρ pobs)| = Real.log (max (ρ pobs) (ρ pobs)⁻¹) := by
  have hcompact : IsCompact (closure (cube (latticePoint z) 1)) := by
    rw [Foundations.ConstitutiveCore.closure_cube_eq_pi _ one_pos]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (closure (cube (latticePoint z) 1)).Nonempty := by
    refine ⟨latticePoint z, subset_closure fun i _ => ?_⟩
    exact ⟨by linarith only, by linarith only⟩
  have hlog : Continuous (fun x => |Real.log (ρ x)|) :=
    (hρ.log fun x => (hpos x).ne').abs
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn hne hlog.continuousOn
  have habs (x : Vec d) : |Real.log (ρ x)| = Real.log (max (ρ x) (ρ x)⁻¹) := by
    have hx := hpos x
    have hi : 0 < (ρ x)⁻¹ := inv_pos.mpr hx
    rcases le_total (ρ x)⁻¹ (ρ x) with h | h
    · have hl := Real.log_le_log hi h
      rw [Real.log_inv] at hl
      rw [max_eq_left h, abs_of_nonneg (by linarith only [hl])]
    · have hl := Real.log_le_log hx h
      rw [Real.log_inv] at hl
      rw [max_eq_right h, Real.log_inv, abs_of_nonpos (by linarith only [hl])]
  have hm (x : Vec d) : 0 < max (ρ x) (ρ x)⁻¹ := lt_max_of_lt_left (hpos x)
  refine ⟨q, hq, fun x hx => hmax hx, ⟨⟨q, hq, rfl⟩, ?_⟩, habs q⟩
  rintro _ ⟨x, hx, rfl⟩
  have h : Real.log (max (ρ x) (ρ x)⁻¹) ≤ Real.log (max (ρ q) (ρ q)⁻¹) := by
    rw [← habs, ← habs]; exact hmax hx
  exact (Real.log_le_log_iff (hm x) (hm q)).mp h

end IsotropicDrift.Construction

end
