/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Excess.StageChanged
public import IsotropicDrift.Proofs.Excess.StageFields
import IsotropicDrift.Proofs.Excess.GaugeData
import IsotropicDrift.Proofs.Excess.InstalledFacts
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.RunObligations.InstallFactors
import IsotropicDrift.Proofs.Enlargement.ScaleBounds

/-! # Hypothesis (S3) of the gauge sensitivity lemma on `D_0` (Section 12) -/

public section

open MeasureTheory Set PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {ω : Realization d} {n : ℕ}
  {z : Fin d → ℤ} {Cu CI A B cNext : ℝ}

/-- The scale conditions of (S3). -/
structure GaugeConstants (p : ConstructionParams d) (A Cu : ℝ) : Prop where
  twenty : 20 ≤ A
  unit : 2 * Cu ^ 2 ≤ A

/-- `Λ_n M_g ≤ r^{-τ/2} ε_n` (Section 12). -/
theorem StageScales.depth_Mg_le (hd : 3 ≤ d) (hS : StageScales p.S A B p.E.cDepth cNext)
    (n : ℕ) :
    p.E.cDepth ^ (n + 1) * Mg p n ≤ p.S.r n ^ (-p.K.tau p.α / 2) * p.S.eps n := by
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  set τ := p.K.tau p.α with hτdef
  set r := p.S.r n with hr
  have hr1 : 1 ≤ r := scale_one_le_r p.S n
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hL : r ^ (τ / 2) ≤ p.S.bigL n := by
    have h := (scale_T_bounds hS n).1
    exact (le_div_iff₀ hr0).mpr h
  have hL0 : 0 < p.S.bigL n := (Real.rpow_pos_of_pos hr0 _).trans_le hL
  have hL1 : 1 ≤ p.S.bigL n := (Real.one_le_rpow hr1 (by positivity)).trans hL
  have heps : 0 ≤ p.S.eps n := div_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num)
  have hn : (1 : ℝ) / ((nSub d : ℕ) : ℝ) ≤ 1 / 20 := by
    have h30 : (20 : ℝ) ≤ (nSub d : ℕ) := by
      have : 20 ≤ nSub d := by
        unfold nSub
        omega
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) h30
  have hLpow : p.S.bigL n ^ (1 / ((nSub d : ℕ) : ℝ)) * p.S.bigL n ^ (-(5 / 4 : ℝ)) ≤
      r ^ (-(0.6 * τ)) := by
    rw [← Real.rpow_add hL0]
    have h1 : p.S.bigL n ^ (1 / ((nSub d : ℕ) : ℝ) + -(5 / 4 : ℝ)) ≤
        p.S.bigL n ^ (-(1.2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by
        refine le_trans (add_le_add hn le_rfl) ?_
        norm_num)
    have h2 : p.S.bigL n ^ (-(1.2 : ℝ)) ≤ (r ^ (τ / 2)) ^ (-(1.2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 _) hL (by norm_num)
    refine h1.trans (h2.trans_eq ?_)
    rw [← Real.rpow_mul hr0.le]
    congr 1
    ring
  have hδ : p.K.delta1 p.α ≤ τ / 6000 := by
    rw [p.K.delta1_eq]
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_le_div_of_nonneg_left hτ.le (by norm_num) (by linarith only [hd'])
  have hdepth := hS.depth n
  rw [← hr, ← hτdef] at hdepth
  have hMg : Mg p n = r ^ p.K.delta1 p.α * p.S.eps n *
      (p.S.bigL n ^ (1 / ((nSub d : ℕ) : ℝ)) * p.S.bigL n ^ (-(5 / 4 : ℝ))) := by
    unfold Mg
    rw [← hr]
    ring
  rw [hMg]
  have hC : 0 ≤ p.E.cDepth ^ (n + 1) :=
    pow_nonneg (zero_le_one.trans p.E.one_le_cDepth) _
  have h1 : r ^ p.K.delta1 p.α * p.S.eps n *
      (p.S.bigL n ^ (1 / ((nSub d : ℕ) : ℝ)) * p.S.bigL n ^ (-(5 / 4 : ℝ))) ≤
      r ^ p.K.delta1 p.α * p.S.eps n * r ^ (-(0.6 * τ)) :=
    mul_le_mul_of_nonneg_left hLpow (mul_nonneg (Real.rpow_nonneg hr0.le _) heps)
  refine (mul_le_mul hdepth h1 (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) heps)
    (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _)))
    (Real.rpow_nonneg hr0.le _)).trans ?_
  have h2 : r ^ (τ / 1000) * (r ^ p.K.delta1 p.α * r ^ (-(0.6 * τ))) ≤ r ^ (-τ / 2) := by
    rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδ, hτ])
  have h3 := mul_le_mul_of_nonneg_right h2 heps
  refine le_trans (le_of_eq ?_) h3
  ring

/-- Section 12. The updated ratio `χ' = ρ'/ρ_n` and the field `𝕛' = h' - χ' h_n`:
`|χ' - 1| + |𝕛'| ≤ r^{-τ/2} ε_n`, the second bound a.e. on `V_ext`. -/
theorem StageData.update_small (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext) :
    (∀ x, |(run.upd n ω).rho x / (run.state n ω).fields.rho x - 1| ≤
        p.S.r n ^ (-p.K.tau p.α / 2) * p.S.eps n) ∧
      ∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels →
        |(run.upd n ω).rho x / (run.state n ω).fields.rho x - 1| +
            matOpNorm ((run.upd n ω).h x -
              ((run.upd n ω).rho x / (run.state n ω).fields.rho x) •
                (run.state n ω).fields.h x) ≤
          p.S.r n ^ (-p.K.tau p.α / 2) * p.S.eps n := by
  obtain ⟨A', B', hA', hB', hsum⟩ := D.upd_near
  have htot := hsum.trans (StageScales.depth_Mg_le hd hS n)
  -- `V_ext` has positive measure, so `B' ≥ 0`
  have hB0 : 0 ≤ B' := by
    have hadm := D.admissible_at (Nat.le_succ n)
    set H := (run.state n ω).labels with hH
    have hrb := rBar_pos p n
    have hc : (1 : ℝ) ≤ cRad d := by
      unfold cRad
      have : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
      linarith only [this]
    have hca : 1 ≤ cAttach d := by
      have h2 : (1 : ℝ) ≤ cAttach d := enlargement_cAttach_one_le d
      exact h2
    have hhalf := hG.half n H hadm 0 (11 * rBar p n) (by linarith only [hrb]) 2.7
      (by norm_num) (by
        have h1 := mul_le_mul_of_nonneg_left hca (show 0 ≤ 6 * cRad d by linarith only [hc])
        linarith only [h1, hc]) (fun β hβ _ => by
        have hr := D.radius_le hS (D.labels_mono (Nat.le_succ n) hβ)
        have h1 : β.radius ≤ rBar p n :=
          (le_mul_of_one_le_left hr.1.le hc).trans hr.2
        linarith only [h1, hr.1])
    have hsub : eBall (0 : Vec d) (11 * rBar p n) \ ballUnion 2.7 H ⊆ Vext p H := by
      intro x hx hcl
      apply hx.2
      have hfin : ∀ U : Set (Vec d), Bornology.IsBounded U → {β ∈ H | β.center ∈ U}.Finite :=
        hadm.1.2
      have hclosed : IsClosed (⋃ β ∈ H, closedEBall β.center (2.6 * β.radius)) := by
        rw [biUnion_eq_iUnion]
        refine LocallyFinite.isClosed_iUnion (fun y => ?_) fun β =>
          isClosed_Iic.preimage (continuous_vecEuclideanNorm.comp
            (continuous_id.sub continuous_const))
        refine ⟨Metric.ball y 1, Metric.ball_mem_nhds y one_pos, ?_⟩
        have hbd := hfin (Metric.closedBall y (1 + 2.6 * rBar p n))
          Metric.isBounded_closedBall
        refine Finite.of_finite_image (f := Subtype.val) (hbd.subset ?_)
          Subtype.val_injective.injOn
        rintro _ ⟨β, ⟨u, hu, huy⟩, rfl⟩
        refine ⟨β.2, ?_⟩
        have hr := D.radius_le hS (D.labels_mono (Nat.le_succ n) β.2)
        have h1 : β.1.radius ≤ rBar p n :=
          (le_mul_of_one_le_left hr.1.le hc).trans hr.2
        have h2 : dist u β.1.center ≤ 2.6 * rBar p n := by
          rw [dist_eq_norm]
          refine (norm_le_vecEuclideanNorm _).trans (le_trans hu ?_)
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
        have h3 := dist_triangle β.1.center u y
        rw [dist_comm β.1.center u] at h3
        have h4 := Metric.mem_ball.mp huy
        exact Metric.mem_closedBall.mpr (by linarith only [h2, h3, h4])
      have hsubcl : closure (oldObstacle p H) ⊆
          ⋃ β ∈ H, closedEBall β.center (2.6 * β.radius) := by
        refine closure_minimal ((hG.nesting n H hadm).trans ?_) hclosed
        refine iUnion₂_subset fun β hβ y hy => mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
        exact le_of_lt (show vecEuclideanNorm (y - β.center) < 2.6 * β.radius from hy)
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp (hsubcl hcl)
      have hr := (hadm.1.1 β hβ).1
      refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
      change vecEuclideanNorm (x - β.center) < 2.7 * β.radius
      exact lt_of_le_of_lt hxβ (mul_lt_mul_of_pos_right (by norm_num) hr)
    have hball : 0 < volume (eBall (0 : Vec d) (11 * rBar p n)) := by
      have ho : IsOpen (eBall (0 : Vec d) (11 * rBar p n)) :=
        (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).isOpen_preimage
          _ isOpen_Iio
      refine ho.measure_pos volume ⟨0, ?_⟩
      change vecEuclideanNorm ((0 : Vec d) - 0) < 11 * rBar p n
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      linarith only [hrb]
    have hpos : 0 < volume (Vext p H) :=
      ((ENNReal.half_pos hball.ne').trans_le hhalf).trans_le (measure_mono hsub)
    have hfreq : ∃ᵐ x ∂volume, x ∈ Vext p H :=
      frequently_ae_mem_iff.mpr hpos.ne'
    obtain ⟨x, hxV, hxB⟩ := (hfreq.and_eventually hB').exists
    have h := hxB hxV
    let ξ : Vec d := Pi.single ⟨0, by omega⟩ 1
    have hξ : 0 < vecEuclideanNorm ξ := by
      refine (vecEuclideanNorm_nonneg ξ).lt_of_ne' fun h0 => ?_
      have h1 := congrFun (vecEuclideanNorm_eq_zero_iff.mp h0) ⟨0, by omega⟩
      simp [ξ] at h1
    exact nonneg_of_mul_nonneg_left ((vecEuclideanNorm_nonneg _).trans (h ξ)) hξ
  refine ⟨fun x => (hA' x).trans (le_trans (by linarith only [hB0]) htot), ?_⟩
  filter_upwards [hB'] with x hx hV
  have h1 := hA' x
  have h2 := matOpNorm_le_of_opNormLe hB0 (hx hV)
  linarith only [h1, h2, htot]

/-- `r^{-τ/2} ε_n ≤ 1/2`. -/
theorem scale_update_le_half (p : ConstructionParams d) (n : ℕ) :
    p.S.r n ^ (-p.K.tau p.α / 2) * p.S.eps n ≤ 1 / 2 := by
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hr1 := scale_one_le_r p.S n
  have hr0 := scale_r_pos p.S n
  have h1 : p.S.r n ^ (-p.K.tau p.α / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [hτ])
  have h2 : p.S.eps n ≤ 1 / 2 := by
    unfold ScaleParameters.eps
    have h := Real.rpow_le_one_of_one_le_of_nonpos hr1
      (show -p.K.tau p.α ≤ 0 by linarith only [hτ])
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans (by norm_num)
  have h0 : 0 ≤ p.S.eps n := div_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num)
  exact (mul_le_mul h1 h2 h0 zero_le_one).trans_eq (one_mul _)

/-- Section 12: `|g_all - 1| ≤ 1/2` on `D_0`. -/
theorem StageData.gAll_near_one (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hS : StageScales p.S A B p.E.cDepth cNext) (hA : GaugeConstants p A Cu)
    (w : GroupBall d → InstallWitness d)
    (hw : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
      (RepairCtx.ofRun p (good p kit run) run ω).IsWitness n γ (w γ))
    {Q : Set (Vec d)} {x : Vec d} (hx : x ∈ Q \ stageF p run ω n Q) :
    |(RepairCtx.ofRun p (good p kit run) run ω).gAll n w x - 1| ≤ 1 / 2 := by
  set c := RepairCtx.ofRun p (good p kit run) run ω with hc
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
  by_cases hex : ∃ γ ∈ c.admitted n, x ∈ repairBall γ
  swap
  · have hoff : ∀ γ ∈ c.admitted n, x ∉ repairBall γ := fun γ hγ h => hex ⟨γ, hγ, h⟩
    rw [(c.installFactors_off_repairBalls kit n w hoff).1, sub_self, abs_zero]
    norm_num
  obtain ⟨γ, hγ, hxγ⟩ := hex
  rw [(c.installFactors_on_repairBall kit n w hdisj hγ hxγ).1]
  have hr : 0 < γ.radius := by
    have h := (D.groups γ hγ).1
    have h0 : 0 < 2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1) := by
      have hL : 0 < p.S.bigL n := div_pos (scale_r_pos p.S _) (scale_r_pos p.S _)
      exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hL _)) (scale_r_pos p.S _)
    exact h0.trans_le h
  have hnew : x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius) := by
    refine ⟨hxγ, fun h => ?_⟩
    obtain ⟨α, hα, h⟩ := mem_iUnion₂.mp h
    exact notMem_new_ball D hx hγ hα h
  obtain ⟨hu1, hu2⟩ := (D.unit γ hγ (w γ) (hw γ hγ)).2 x hnew
  refine (abs_gGroup_sub_one_le c n hr (w γ) hxγ).trans ?_
  have hprof : 0 ≤ c.profile n γ x := by
    have hcS : 0 ≤ 2 * c.p.K.cShell := by
      have := c.p.K.two_le_cShell
      linarith only [this]
    refine add_nonneg (mul_nonneg (pow_nonneg hcS _)
      (finsum_nonneg fun co => finsum_nonneg fun hco => pow_nonneg
        (div_nonneg ((D.groups γ hγ).2.1 co hco).1 (vecEuclideanNorm_nonneg _)) _))
      (mul_nonneg (Real.rpow_nonneg (scale_r_pos c.p.S n).le _)
        (finsum_nonneg fun α => finsum_nonneg fun hα => pow_nonneg
          (le_min zero_le_one (div_nonneg ?_ (vecEuclideanNorm_nonneg _))) _))
    have hβ : (⟨α.center, α.radius, n + 1⟩ : Label d) ∈ (run.state (n + 1) ω).labels := by
      rw [D.step_labels le_rfl]
      exact Or.inr ⟨γ, hγ, α, hα, rfl⟩
    have h0 : 0 < α.radius := (D.admissible.1.1 _ hβ).1
    have hcr : 0 ≤ cRad d := by unfold cRad; positivity
    exact mul_nonneg (by norm_num) (mul_nonneg hcr h0.le)
  set R := p.S.r n ^ (-(0.19 * p.K.tau p.α)) with hR
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hr0 := scale_r_pos p.S n
  have hR0 : 0 ≤ R := Real.rpow_nonneg hr0.le _
  have h1 : |(w γ).u x - 1| ≤ Cu ^ 2 * R := by
    rcases le_or_gt 0 Cu with hC | hC
    · refine hu1.trans ((mul_le_mul_of_nonneg_left hu2 hC).trans_eq ?_)
      ring
    · have h2 := mul_nonpos_of_nonpos_of_nonneg hC.le hprof
      exact (hu1.trans h2).trans (mul_nonneg (sq_nonneg _) hR0)
  refine h1.trans ?_
  have h2 : 2 * Cu ^ 2 ≤ p.S.r n ^ (0.19 * p.K.tau p.α) :=
    scale_const_le hS n hA.unit (tau_div_le hd hτ.le (by linarith only [hτ]))
  have h3 := mul_le_mul_of_nonneg_right h2 hR0
  rw [hR, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero] at h3
  rw [hR]
  linarith only [h3]

/-- Section 12: the density of stage `n` on `D_0`. -/
theorem StageData.rho_bounds (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hC : ContrastConstants p A CI) (hA20 : 20 ≤ A)
    {Q : Set (Vec d)} (hQ : Q ⊆ cube (latticePoint z) (4 * p.S.r (n + 1))) :
    ∀ᵐ x ∂volume, x ∈ Q \ stageF p run ω n Q →
      p.S.r n ^ (-p.K.delta1 p.α) ≤ (run.state n ω).fields.rho x ∧
        (run.state n ω).fields.rho x ≤ p.S.r n ^ p.K.delta1 p.α := by
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hr0 := scale_r_pos p.S n
  have h2 : 2 ≤ p.S.r n ^ p.K.delta1 p.α := by
    refine scale_const_le hS n (le_trans (by norm_num) hA20) ?_
    rw [p.K.delta1_eq]
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    exact div_le_div_of_nonneg_left hτ.le (by positivity) (by linarith only [hd'])
  filter_upwards [D.off_removed hd hC] with x hx hxD
  have hpos := ((D.ind n le_rfl).h3 ω D.realize).2.2.1 x
  rw [Real.rpow_neg hr0.le]
  by_cases hhole : x ∈ ⋃ h ∈ holes p (run.state n ω).labels, h.carrier
  · obtain ⟨h, hh, hxh⟩ := mem_iUnion₂.mp hhole
    have hmax := D.hole_density_bound hd hG hS hA20 hQ hh hxh hxD
    refine ⟨?_, (le_max_left _ _).trans hmax⟩
    exact inv_le_of_inv_le₀ hpos ((le_max_right _ _).trans hmax)
  · have hout : x ∉ removedSet p n (run.state n ω).labels := by
      intro h
      have hadm := D.admissible_at (Nat.le_succ n)
      have h' := (hG.removed n _ hadm).1 h
      exact hhole ((hG.removed n _ hadm).2 h')
    have hρ := (hx hout).1
    have hc := p.K.cEff_le
    obtain ⟨k1, k2⟩ := abs_le.mp hρ
    refine ⟨?_, by linarith only [k2, hc, h2]⟩
    have h3 : (p.S.r n ^ p.K.delta1 p.α)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos h2
    refine h3.trans ?_
    norm_num
    linarith only [k1, hc]

end IsotropicDrift.Construction

end
