/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchBounds.Terms
import IsotropicDrift.Foundations.PatchBounds.DbarBound
import IsotropicDrift.Foundations.PatchBounds.DisjointSum
import IsotropicDrift.Foundations.PatchCore.Transfer
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The estimate of the compact error

The bound of Section 11 for `𝓔F`, before the estimates of `d_F`: the term `d_F cᵗ∇χ`
costs `R^{-1/2} ‖d_F‖_∞`, and the terms of the annuli cost `‖1_{V_ext} ∇d_F‖`, at most `n`
times by disjointness within each generation.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)} {D : Hole d}

/-- The volume factor of the first term of `𝓔F`: `|A|^{1/2d} ≤ 2 R^{1/2}`. -/
private theorem patch_volume_clearA_rpow_le (hd : 3 ≤ d) (x : Vec d) {R : ℝ} (hR : 0 < R)
    (E : Set (Vec d)) (hE : E ⊆ clearA x R) :
    (volume.restrict E) univ ^ (1 / ((2 * d : ℕ) : ℝ≥0∞).toReal) ≤
      ENNReal.ofReal (2 * R ^ (1 / 2 : ℝ)) := by
  have hsub : E ⊆ Metric.closedBall x (1.6 * R) := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans
      ((hE hy).2.le.trans (le_of_eq (by norm_num)))
  have hvol : volume (Metric.closedBall x (1.6 * R)) = ENNReal.ofReal ((3.2 * R) ^ d) := by
    rw [Real.volume_pi_closedBall x (by positivity), Fintype.card_fin]
    congr 2
    ring
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : (1 / ((2 * d : ℕ) : ℝ≥0∞).toReal) = ((2 * d : ℕ) : ℝ)⁻¹ := by
    rw [ENNReal.toReal_natCast, one_div]
  rw [Measure.restrict_apply_univ, he]
  refine (ENNReal.rpow_le_rpow ((measure_mono hsub).trans_eq hvol)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : ((3.2 * R) ^ d) ^ (((2 * d : ℕ) : ℝ)⁻¹) = (3.2 * R) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (3.2 * R) d, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [h, Real.mul_rpow (by norm_num) hR.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR.le _)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
  norm_num

/-- **The estimate of `𝓔F`** (Section 11), in terms of `R^{-1/2} ‖d_F‖_∞` and
`‖1_{V_ext} ∇d_F‖_{L^{2d}(B_{1.65})}`. -/
theorem patch_error_core (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ConstructionParams d) (kit : Kit d), KitSpec κ p kit →
      κ.Standing p →
      ∀ (n : ℕ) (H : Set (Label d)) (D : Hole d), PatchGeometry p n H D →
      ∀ (C₀ : ℝ) (tr : ℕ) (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C₀ n H tr D a ρ Dρ h Dh →
        ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩) ⊆
          (⋃ D' ∈ holes p H, D'.carrier) →
      ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d) (out : PatchOut d),
        IsPatchOut p kit n H tr D (gaugedCoeff a ρ h) F v Dv ξ out →
      ∀ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF →
        IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) dF DdF →
        vecLpNorm (2 * d : ℕ) univ out.E ≤
          ENNReal.ofReal 28 * (ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) *
              eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)))) +
            ENNReal.ofReal (C * n) *
              vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
                (vecIndicator (Vext p H) DdF) := by
  obtain ⟨CL, hCL, hlift⟩ := patch_lift_terms hd κ
  obtain ⟨CO, hCO, hosc⟩ := patch_dbar_core hd κ
  refine ⟨CL + 14 * CO, by positivity, ?_⟩
  intro p kit hKit hκ n H D g C₀ tr a ρ Dρ h Dh hp hU F v Dv ξ out hout dF DdF hsol hreg
  obtain ⟨hdata, dF', DdF', Dχ, Dω, hsol', hχm, hχw, hω, _, hE⟩ := patch_out_unpack hout
  let c := gaugedCoeff a ρ h
  let R := D.rootRadius
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  let W := eBall D.rootCenter (1.65 * D.rootRadius)
  let q : ℝ≥0∞ := (2 * d : ℕ)
  have hq : 1 ≤ q := by
    dsimp only [q]; exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hqt : q ≠ ⊤ := ENNReal.natCast_ne_top _
  have hR : 0 < D.rootRadius := g.radius_pos D (g.hole D (mem_insert D _))
  have hWB : W ⊆ B := patch_ball_sub_equation g
  -- the solution inside `IsPatchOut` is the given one
  obtain ⟨hdeq, hgeq⟩ := patch_dF_unique hd g hp hdata.1 hsol hsol'
  have hreg' := isW1pLocOnWithGrad_congr_ae hreg hdeq hgeq
  have hDdF' := patch_grad_memLp g hreg'
  have hdFm : AEStronglyMeasurable dF' (volume.restrict B) :=
    hsol'.2.2.2.1.aestronglyMeasurable
  let Y := patchCurrent c D F Dv ξ DdF'
  let I := patchNeighbors p H D
  let aj := patchLift p kit H D Dχ Dω Y
  let m : Hole d → ℝ := fun i =>
    ⨍ z in clearA i.rootCenter i.rootRadius \ obstacleSet (holeBalls p H), dF' z
  classical
  let kk : Hole d → Vec d → Vec d := fun j x =>
    if j ∈ I then (holeCutoff p H D j.rootCenter * (dF' x - m j)) • matTVec (c x) (Dω j x)
    else 0
  let T : Vec d → Vec d := fun x => dF' x • matTVec (c x) (Dχ x)
  have hfin : (insert D I).Finite := g.finite.insert D
  let s := hfin.toFinset
  have hsmem : ∀ j, j ∈ s → j ∈ insert D I := fun j hj => hfin.mem_toFinset.mp hj
  -- the decomposition of `𝓔F`
  have hsum : out.E =ᵐ[volume] fun x => T x + ∑ j ∈ s, (aj j x - kk j x) := by
    refine hE.trans (ae_of_all _ fun x => ?_)
    have h1 : (∑ᶠ i ∈ I, (holeCutoff p H D i.rootCenter * (dF' x - m i)) •
        matTVec (c x) (Dω i x)) = ∑ j ∈ s, kk j x := by
      rw [finsum_mem_eq_finite_toFinset_sum _ g.finite]
      have hsub : g.finite.toFinset ⊆ s := fun j hj =>
        hfin.mem_toFinset.mpr (mem_insert_of_mem _ (g.finite.mem_toFinset.mp hj))
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        exact (ite_eq_left (g.finite.mem_toFinset.mp hj)).symm
      · intro j _ hj
        exact ite_eq_right fun h => hj (g.finite.mem_toFinset.mpr h)
    have h2 : (∑ᶠ j ∈ insert D I, aj j x) = ∑ j ∈ s, aj j x :=
      finsum_mem_eq_finite_toFinset_sum _ hfin
    change T x - (∑ᶠ i ∈ I, (holeCutoff p H D i.rootCenter * (dF' x - m i)) •
        matTVec (c x) (Dω i x)) + (∑ᶠ j ∈ insert D I, aj j x) = _
    rw [h1, h2]
    beta_reduce
    rw [Finset.sum_sub_distrib]
    abel
  -- the first term
  have hEsub : ∀ j ∈ insert D I,
      clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H) ⊆ B := fun j hj =>
    sdiff_subset.trans ((patch_clearA_sub_clearAplus g hj).trans
      ((patch_clearAplus_sub g hj).trans hWB))
  have hDmem : D ∈ insert D I := mem_insert D _
  have hχae : Dχ =ᵐ[volume] fun x => (1 : ℝ) • classicalGradient (holeCutoff p H D) x := by
    simpa only [one_smul] using patch_chi_gradient_ae g hχm hχw
  obtain ⟨hTm, _, hTn⟩ := patch_masked_term g hDmem hp hU
    (hdFm.mono_measure (Measure.restrict_mono_set _ (hEsub D hDmem)))
    (σ := 1) (by rw [abs_one]) hχae q
  have hT : vecLpNorm q univ T ≤
      ENNReal.ofReal 28 * (ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) *
        eLpNorm dF ⊤ (volume.restrict B)) := by
    refine hTn.trans ?_
    let E := clearA D.rootCenter D.rootRadius \ obstacleSet (holeBalls p H)
    have hm : AEStronglyMeasurable dF' (volume.restrict E) :=
      hdFm.mono_measure (Measure.restrict_mono_set _ (hEsub D hDmem))
    have h1 : eLpNorm dF' q (volume.restrict E) ≤
        eLpNorm dF ⊤ (volume.restrict B) * ENNReal.ofReal (2 * R ^ (1 / 2 : ℝ)) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict E) (p := q)
        (q := ⊤) le_top hm
      rw [ENNReal.toReal_top, div_zero, sub_zero] at h
      refine h.trans (mul_le_mul' ?_
        (patch_volume_clearA_rpow_le hd D.rootCenter hR E sdiff_subset))
      rw [eLpNorm_congr_ae hdeq]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (hEsub D hDmem))
    refine (mul_le_mul_right h1 _).trans_eq ?_
    have hpow : R ^ (1 / 2 : ℝ) = R * R ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' (show (0 : ℝ) ≤ R from hR.le) (by norm_num)]
      norm_num
    have hr : ENNReal.ofReal (14 / R) * ENNReal.ofReal (2 * R ^ (1 / 2 : ℝ)) =
        ENNReal.ofReal 28 * ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) := by
      rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) hR.le),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      rw [hpow]
      field_simp
      ring
    change ENNReal.ofReal (14 / R) * (_ * ENNReal.ofReal (2 * R ^ (1 / 2 : ℝ))) = _
    rw [mul_left_comm, hr, mul_comm, mul_assoc]
  -- the terms of the annuli
  let G : Vec d → ℝ := fun x => vecEuclideanNorm (vecIndicator (Vext p H) DdF' x)
  have hVm : MeasurableSet (Vext p H) := isClosed_closure.isOpen_compl.measurableSet
  have hgradW : AEStronglyMeasurable DdF' (volume.restrict W) :=
    (aemeasurable_pi_iff.mpr fun i =>
      (hDdF' i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hGm : AEStronglyMeasurable G (volume.restrict W) := by
    have he : G = (Vext p H).indicator (fun x => vecEuclideanNorm (DdF' x)) := by
      funext x
      by_cases hx : x ∈ Vext p H
      · simp only [G, vecIndicator, ite_eq_left hx, indicator_of_mem hx]
      · simp only [G, vecIndicator, ite_eq_right hx, indicator_of_notMem hx,
          vecEuclideanNorm_eq_zero_iff.mpr rfl]
    rw [he]
    exact (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hgradW).indicator hVm
  have hterm : ∀ j ∈ s, AEStronglyMeasurable (fun x => aj j x - kk j x) volume ∧
      (∀ᵐ x ∂volume, x ∉ clearAplus j.rootCenter j.rootRadius → aj j x - kk j x = 0) ∧
      vecLpNorm q univ (fun x => aj j x - kk j x) ≤
        ENNReal.ofReal (CL + 14 * CO) *
          eLpNorm G q (volume.restrict (clearAplus j.rootCenter j.rootRadius)) := by
    intro j hjs
    have hj := hsmem j hjs
    have hRj := g.radius_pos j (g.hole j hj)
    have hAm : MeasurableSet (clearA j.rootCenter j.rootRadius) :=
      (patch_isOpen_annulus _ _ _).measurableSet
    have hgradA : AEStronglyMeasurable DdF'
        (volume.restrict (clearAplus j.rootCenter j.rootRadius)) :=
      hgradW.mono_measure (Measure.restrict_mono_set _ (patch_clearAplus_sub g hj))
    obtain ⟨han, has, ha4, _⟩ := hlift p kit.lift hKit.1 hκ n H D g C₀ tr a ρ Dρ h Dh hp hU F v
      Dv ξ hdata dF' DdF' hsol' hDdF' Dχ Dω hχm hχw hω j hj
    have ham : AEStronglyMeasurable (aj j) volume := by
      refine (aemeasurable_pi_iff.mpr fun i => ?_).aestronglyMeasurable
      have h := (ha4 i).aestronglyMeasurable.aemeasurable
      rwa [Measure.restrict_univ] at h
    have haG : vecLpNorm q univ (aj j) ≤ ENNReal.ofReal CL *
        eLpNorm G q (volume.restrict (clearAplus j.rootCenter j.rootRadius)) := by
      refine han.trans (mul_le_mul_right ?_ _)
      refine (patch_norm_off_obstacle_le g hAm (hgradA.mono_measure
        (Measure.restrict_mono_set _ (patch_clearA_sub_clearAplus g hj))) q).trans ?_
      exact eLpNorm_mono_measure _
        (Measure.restrict_mono_set _ (patch_clearA_sub_clearAplus g hj))
    have hk : AEStronglyMeasurable (kk j) volume ∧
        (∀ᵐ x ∂volume, x ∉ clearAplus j.rootCenter j.rootRadius → kk j x = 0) ∧
        vecLpNorm q univ (kk j) ≤ ENNReal.ofReal (14 * CO) *
          eLpNorm G q (volume.restrict (clearAplus j.rootCenter j.rootRadius)) := by
      by_cases hjI : j ∈ I
      · have hke : kk j = fun x => (holeCutoff p H D j.rootCenter * (dF' x - m j)) •
            matTVec (c x) (Dω j x) := funext fun x => ite_eq_left hjI
        let E := clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)
        have hsm : AEStronglyMeasurable
            (fun x => holeCutoff p H D j.rootCenter * (dF' x - m j)) (volume.restrict E) :=
          aestronglyMeasurable_const.mul ((hdFm.mono_measure
            (Measure.restrict_mono_set _ (hEsub j hj))).sub aestronglyMeasurable_const)
        have hb := patchFactor_nonneg_le_one g j
        obtain ⟨h1, h2, h3⟩ := patch_masked_term g hj hp hU hsm
          (σ := patchFactor p H D j) (by rw [abs_of_nonneg hb.1]; exact hb.2)
          (patch_omega_gradient_ae g hjI (hω j hjI).1 (hω j hjI).2) q
        rw [hke]
        refine ⟨h1, ?_, h3.trans ?_⟩
        · filter_upwards [h2] with x hx hxA
          exact hx fun h => hxA (patch_clearA_sub_clearAplus g hj h)
        have hχ := holeCutoff_nonneg_le_one (p := p) (H := H) (D := D) j.rootCenter
        have hs : eLpNorm (fun x => holeCutoff p H D j.rootCenter * (dF' x - m j)) q
              (volume.restrict E) ≤
            eLpNorm (fun x => dF' x - m j) q (volume.restrict E) := by
          refine eLpNorm_mono_ae hsm (ae_of_all _ fun x => ?_)
          rw [norm_mul, Real.norm_of_nonneg hχ.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hχ.2
        have ho := hosc p kit.ext hKit.2.1 hκ n H D g dF' DdF' hreg' j hj
        refine (mul_le_mul_right (hs.trans ho) _).trans_eq ?_
        change ENNReal.ofReal (14 / j.rootRadius) * (ENNReal.ofReal (CO * j.rootRadius) *
          eLpNorm G q (volume.restrict (clearAplus j.rootCenter j.rootRadius))) = _
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (by norm_num) hRj.le)]
        congr 2
        field_simp
      · have hke : kk j = fun _ => 0 := funext fun x => ite_eq_right hjI
        rw [hke]
        refine ⟨aestronglyMeasurable_const, ae_of_all _ fun _ _ => rfl, ?_⟩
        have h0 : vecLpNorm q univ (fun _ : Vec d => (0 : Vec d)) = 0 := by
          unfold vecLpNorm
          have : (fun _ : Vec d => vecEuclideanNorm (0 : Vec d)) = 0 := by
            funext _
            exact vecEuclideanNorm_eq_zero_iff.mpr rfl
          rw [this, eLpNorm_zero]
        rw [h0]
        exact bot_le
    refine ⟨ham.sub hk.1, ?_, ?_⟩
    · filter_upwards [has, hk.2.1] with x h1 h2 hx
      rw [show aj j x = 0 from h1 hx, h2 hx, sub_zero]
    · have hneg : AEStronglyMeasurable (fun x => -kk j x) (volume.restrict univ) := by
        rw [Measure.restrict_univ]
        exact hk.1.neg
      have ham' : AEStronglyMeasurable (aj j) (volume.restrict univ) := by
        rwa [Measure.restrict_univ]
      have h := patch_vecLpNorm_add_le hq ham' hneg
      have hn : vecLpNorm q univ (fun x => -kk j x) = vecLpNorm q univ (kk j) := by
        unfold vecLpNorm
        simp only [vecEuclideanNorm_neg]
      rw [hn] at h
      simp only [← sub_eq_add_neg] at h
      refine h.trans ((add_le_add haG hk.2.2).trans_eq ?_)
      rw [← add_mul, ← ENNReal.ofReal_add hCL.le (by positivity)]
  have hS : vecLpNorm q univ (fun x => ∑ j ∈ s, (aj j x - kk j x)) ≤
      ((Finset.Icc 9 (n + 1)).card : ℝ≥0∞) *
        (ENNReal.ofReal (CL + 14 * CO) * eLpNorm G q (volume.restrict W)) :=
    patch_sum_generations_le hq hqt s (holeGen p H) (Finset.Icc 9 (n + 1))
      (fun j hj => g.gen j (hsmem j hj)) (fun j => clearAplus j.rootCenter j.rootRadius)
      (fun j _ => (patch_isOpen_annulus _ _ _).measurableSet)
      (fun i hi j hj hne heq => g.separated i (hsmem i hi) j (hsmem j hj) hne heq)
      (fun j x => aj j x - kk j x) (fun j hj => (hterm j hj).1)
      (fun j hj => (hterm j hj).2.1) W (fun j hj => patch_clearAplus_sub g (hsmem j hj))
      G hGm _ (fun j hj => (hterm j hj).2.2)
  have hcard : (Finset.Icc 9 (n + 1)).card ≤ n := by
    rw [Nat.card_Icc]
    have := g.stage
    omega
  -- conclusion
  have hGeq : eLpNorm G q (volume.restrict W) =
      vecLpNorm q W (vecIndicator (Vext p H) DdF) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWB hgeq] with x hx
    by_cases h : x ∈ Vext p H
    · simp only [G, vecIndicator, ite_eq_left h, hx]
    · simp only [G, vecIndicator, ite_eq_right h]
  have hSm : AEStronglyMeasurable (fun x => ∑ j ∈ s, (aj j x - kk j x)) volume :=
    Finset.aestronglyMeasurable_fun_sum s fun j hj => (hterm j hj).1
  have hnorm : vecLpNorm q univ out.E =
      vecLpNorm q univ (fun x => T x + ∑ j ∈ s, (aj j x - kk j x)) := by
    unfold vecLpNorm
    rw [Measure.restrict_univ]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hsum] with x hx
    rw [hx]
  rw [hnorm]
  refine (patch_vecLpNorm_add_le hq (by rw [Measure.restrict_univ]; exact hTm)
    (by rw [Measure.restrict_univ]; exact hSm)).trans (add_le_add hT (hS.trans ?_))
  rw [hGeq, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [mul_comm (CL + 14 * CO), ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast]
  exact mul_le_mul_left (by exact_mod_cast hcard) _

end IsotropicDrift.Foundations.PatchBounds
