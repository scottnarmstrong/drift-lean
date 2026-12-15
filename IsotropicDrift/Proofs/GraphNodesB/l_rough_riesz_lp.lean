/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GraphNodesB.l_rough_riesz
import IsotropicDrift.Foundations.CZ.BallInterior
import PDEFoundation.Geometry.ConvexDomain
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.Inequalities.ConvexPoincareL2

/-!
# `L^p` bounds for the Riesz operator, `p ≥ 2`

Support for the proof step `l.rough#perturb` (Section 6): the operator `ℛ` has a finite
norm on `L^p(ℝ^d)` for every `p ≥ 2`.  The paper cites Stein.  Here the bound follows from the
interior Calderón–Zygmund estimate on balls `B_R` by letting `R → ∞`: the term carrying the
`L²` norm of the gradient has the factor `|B_R|^{1/p - 1/2} → 0`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Foundations.CZ

variable {d : ℕ}

/-- A global field which is an `L²` limit of gradients of test functions is, on every ball, the
gradient of an `H¹` function. -/
theorem graphNodeB_ball_potential {v : Vec d → Vec d}
    (hv : ∀ i, MemLp (fun x => v x i) 2 (volume : Measure (Vec d)))
    (φ : ℕ → WeakTestFunction (univ : Set (Vec d)))
    (hφ : ∀ i, Tendsto (fun n => eLpNorm (fun x => (φ n).grad x i - v x i) 2
      (volume : Measure (Vec d))) atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) :
    ∃ u : H1Function (euclideanBall (0 : Vec d) R), u.grad = v := by
  set B := euclideanBall (0 : Vec d) R with hB
  have hBconv : IsOpenBoundedConvexDomain B := isOpenBoundedConvexDomain_euclideanBall 0 hR
  have : IsFiniteMeasure (volumeOn B) := hBconv.isFiniteMeasure_volumeOn
  have : IsFiniteMeasure (volume.restrict B) := this
  have hne : B.Nonempty := ⟨0, by
    rw [hB, mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_self,
      vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hR⟩
  have hBo : IsOpen B := isOpen_euclideanBall _ _
  have hw (n : ℕ) : ∃ w : H1Function B, w.toFun = (φ n).toFun ∧
      w.grad = fun x i => (φ n).grad x i :=
    ⟨(W1pFunction.ofContDiff hBo ((φ n).contDiff.of_le (by simp)) (φ n).hasCompactSupport
      (2 : ℝ≥0∞)).toH1Function, rfl, rfl⟩
  choose w hwf hwg using hw
  let z (n : ℕ) : H1Function B := (w n).subAverage
  have hzLp (n : ℕ) : MemLp (z n).toFun 2 (volume.restrict B) := (z n).memL2
  let Z (n : ℕ) : Lp ℝ 2 (volume.restrict B) := (hzLp n).toLp _
  have hGmem (n : ℕ) (i : Fin d) : MemLp (fun x => (φ n).grad x i) 2 (volume.restrict B) := by
    have h := (w n).gradMemL2 i
    rwa [hwg n] at h
  let G (n : ℕ) (i : Fin d) : Lp ℝ 2 (volume.restrict B) := (hGmem n i).toLp _
  let V (i : Fin d) : Lp ℝ 2 (volume.restrict B) := ((hv i).restrict B).toLp _
  have hGV (i : Fin d) : Tendsto (fun n => G n i) atTop (𝓝 (V i)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hφ i)
      (fun _ => zero_le) fun n => ?_
    refine (le_of_eq (eLpNorm_congr_ae ?_)).trans (eLpNorm_restrict_le _ _ _ _)
    filter_upwards [(hGmem n i).coeFn_toLp, ((hv i).restrict B).coeFn_toLp] with x h1 h2
    change G n i x - V i x = (φ n).grad x i - v x i
    rw [h1, h2]
  have hsq (f : Lp ℝ 2 (volume.restrict B)) : ‖f‖ ^ 2 = ∫ x in B, f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  set C : ℝ := ((2 : ℝ) ^ d * (2 * R)) ^ 2 with hC
  have hdiam : HasEuclideanDiameterLE B (2 * R) := by
    intro x hx y hy
    have h1 := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
    have h2 := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
    rw [sub_zero] at h1 h2
    have h3 := vecEuclideanNorm_add_le x (-y)
    rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at h3
    linarith only [h1, h2, h3]
  have hP (n m : ℕ) : ‖Z n - Z m‖ ^ 2 ≤ C * ∑ i, ‖G n i - G m i‖ ^ 2 := by
    have h := centeredPoincare_sq_on_boundedConvexDomain hBconv hdiam
      (by positivity) hne (w n - w m)
    have hint (k : ℕ) : Integrable (w k).toFun (volume.restrict B) :=
      (w k).memL2.integrable one_le_two
    have havg : integralAverage B (w n - w m) =
        integralAverage B (w n) - integralAverage B (w m) := by
      unfold integralAverage
      simp only [Pi.sub_apply]
      rw [integral_sub (hint n) (hint m), mul_sub]
    have hl : ‖Z n - Z m‖ ^ 2 =
        ∫ x in B, ((w n - w m) x - integralAverage B (w n - w m)) ^ 2 := by
      rw [hsq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Z n) (Z m), (hzLp n).coeFn_toLp, (hzLp m).coeFn_toLp]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, havg,
        show (w n - w m) x = (w n) x - (w m) x from
          congrFun (H1Function.sub_toFun (w n) (w m)) x]
      change ((w n).subAverage x - (w m).subAverage x) ^ 2 = _
      rw [H1Function.subAverage_apply, H1Function.subAverage_apply]
      ring
    have hr : ∫ x in B, vecNormSq ((w n - w m).grad x) = ∑ i, ‖G n i - G m i‖ ^ 2 := by
      have hcomp : ∀ i, ‖G n i - G m i‖ ^ 2 =
          ∫ x in B, ((φ n).grad x i - (φ m).grad x i) ^ 2 := by
        intro i
        rw [hsq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (G n i) (G m i), (hGmem n i).coeFn_toLp,
          (hGmem m i).coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      simp only [hcomp]
      rw [← integral_finsetSum]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [vecNormSq_eq_sum_sq, H1Function.sub_grad, hwg n, hwg m]
        rfl
      · exact fun i _ => ((hGmem n i).sub (hGmem m i)).integrable_sq
    rw [hl, ← hr]
    exact h
  have hcauchy : CauchySeq Z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hC0 : 0 ≤ C := sq_nonneg _
    have hlim : Tendsto (fun n => ∑ i, ‖G n i - V i‖) atTop (𝓝 0) := by
      have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
        ((hGV i).sub_const (V i)).norm
      simpa using h
    set δ : ℝ := ε / (2 * (Real.sqrt (C * d) + 1)) with hδ
    have hden : 0 < 2 * (Real.sqrt (C * d) + 1) := by positivity
    have hδ0 : 0 < δ := div_pos hε hden
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ0))
    refine ⟨N, fun n hn m hm => ?_⟩
    have hone : ∀ i, ‖G n i - G m i‖ ≤ 2 * δ := fun i => by
      have h1 : ‖G n i - V i‖ ≤ δ :=
        (Finset.single_le_sum (f := fun i => ‖G n i - V i‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)).trans (hN n hn).le
      have h2 : ‖G m i - V i‖ ≤ δ :=
        (Finset.single_le_sum (f := fun i => ‖G m i - V i‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)).trans (hN m hm).le
      have h3 := norm_sub_le_norm_sub_add_norm_sub (G n i) (V i) (G m i)
      rw [norm_sub_rev (V i)] at h3
      linarith only [h1, h2, h3]
    have hsum : ∑ i, ‖G n i - G m i‖ ^ 2 ≤ d * (2 * δ) ^ 2 := by
      refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        pow_le_pow_left₀ (norm_nonneg _) (hone i) 2).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hbound : ‖Z n - Z m‖ ^ 2 ≤ (Real.sqrt (C * d) * (2 * δ)) ^ 2 := by
      refine (hP n m).trans ((mul_le_mul_of_nonneg_left hsum hC0).trans_eq ?_)
      rw [mul_pow (Real.sqrt (C * d)), Real.sq_sqrt (mul_nonneg hC0 (Nat.cast_nonneg _))]
      ring
    have hroot : ‖Z n - Z m‖ ≤ Real.sqrt (C * d) * (2 * δ) :=
      (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (by positivity))).mp hbound
    rw [dist_eq_norm]
    refine hroot.trans_lt ?_
    have hεeq : (Real.sqrt (C * d) + 1) * (2 * δ) = ε := by
      rw [hδ]
      field_simp
    calc Real.sqrt (C * d) * (2 * δ) < (Real.sqrt (C * d) + 1) * (2 * δ) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε := hεeq
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨{ toFun := U
            grad := v
            memL2 := Lp.memLp U
            gradMemL2 := fun i => (hv i).restrict B
            hasWeakGradient := fun i χ hχ hχc hχB => ?_ }, rfl⟩
  let χT : WeakTestFunction B := ⟨χ, hχ, hχc, hχB⟩
  have hDχ : MemLp (fun x => χT.partialDeriv i x) 2 (volume.restrict B) :=
    χT.memLp_partialDeriv i 2
  have hχmem : MemLp χ 2 (volume.restrict B) := χT.memLp_toFun 2
  have hinner (f : Lp ℝ 2 (volume.restrict B)) {g : Vec d → ℝ}
      (hg : MemLp g 2 (volume.restrict B)) :
      ∫ x in B, f x * g x = inner ℝ f (hg.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have heq (n : ℕ) : inner ℝ (Z n) (hDχ.toLp _) = -inner ℝ (G n i) (hχmem.toLp _) := by
    rw [← hinner (Z n) hDχ, ← hinner (G n i) hχmem]
    have h := (z n).hasWeakGradient i χ hχ hχc hχB
    have e1 : ∫ x in B, Z n x * χT.partialDeriv i x =
        ∫ x in B, (z n).toFun x * fderiv ℝ χ x (basisVec i) := by
      refine integral_congr_ae ?_
      filter_upwards [(hzLp n).coeFn_toLp] with x hx
      rw [hx]
      rfl
    have e2 : ∫ x in B, G n i x * χ x = ∫ x in B, (z n).grad x i * χ x := by
      refine integral_congr_ae ?_
      filter_upwards [(hGmem n i).coeFn_toLp] with x hx
      rw [hx, show (z n).grad = (w n).grad from funext ((w n).grad_subAverage), hwg n]
    rw [e1, e2]
    exact h
  have hl : Tendsto (fun n => inner ℝ (Z n) (hDχ.toLp _)) atTop
      (𝓝 (inner ℝ U (hDχ.toLp _))) :=
    hU.inner tendsto_const_nhds
  have hr : Tendsto (fun n => -inner ℝ (G n i) (hχmem.toLp _)) atTop
      (𝓝 (-inner ℝ (V i) (hχmem.toLp _))) :=
    ((hGV i).inner tendsto_const_nhds).neg
  have hlim := tendsto_nhds_unique hl (by simpa only [heq] using hr)
  have e1 : ∫ x in B, U x * fderiv ℝ χ x (basisVec i) = inner ℝ U (hDχ.toLp _) :=
    hinner U hDχ
  have e2 : ∫ x in B, v x i * χ x = inner ℝ (V i) (hχmem.toLp _) := by
    rw [← hinner (V i) hχmem]
    refine integral_congr_ae ?_
    filter_upwards [((hv i).restrict B).coeFn_toLp] with x hx
    rw [hx]
  rw [e1, e2, hlim]

private theorem graphNodeB_fieldMeanNorm_eq {U : Set (Vec d)} {p : ℝ}
    (hp : 0 < p) (hU : volume U < ⊤) (F : Vec d → Vec d) :
    Foundations.CZ.fieldMeanNorm U p F = (volume U).toReal ^ (-(1 / p)) *
      (eLpNorm (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal p) (volumeOn U)).toReal := by
  change (eLpMeanNormOn U (ENNReal.ofReal p) (fun x => vecEuclideanNorm (F x))).toReal = _
  rw [eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hU, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hp.le, Real.inv_rpow ENNReal.toReal_nonneg,
    Real.rpow_neg ENNReal.toReal_nonneg]
  rfl

/-- An `L^p` norm over the whole space is at most `C` if it is at most `C` on every ball
`B_{n+1}`. -/
private theorem graphNodeB_eLpNorm_le_of_balls {f : Vec d → ℝ} (hf : Measurable f)
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (h : ∀ n : ℕ, eLpNorm f (ENNReal.ofReal p)
      (volume.restrict (euclideanBall (0 : Vec d) (n + 1))) ≤ C) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ C := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hrepr (μ : Measure (Vec d)) : eLpNorm f (ENNReal.ofReal p) μ =
      (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  let B (n : ℕ) : Set (Vec d) := euclideanBall 0 (n + 1)
  let g (n : ℕ) : Vec d → ℝ≥0∞ := (B n).indicator fun x => ‖f x‖ₑ ^ p
  have hmono : Monotone g := by
    intro m n hmn x
    refine indicator_le_indicator_of_subset (fun y hy => ?_) (fun _ => zero_le) x
    have h1 := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hy
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr (h1.trans_le ?_)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith only [this]
  have hsup (x : Vec d) : ⨆ n, g n x = ‖f x‖ₑ ^ p := by
    refine le_antisymm (iSup_le fun n => indicator_le_self _ _ x) ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (vecEuclideanNorm x)
    have hx : x ∈ B n := by
      refine (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr ?_
      rw [sub_zero]
      exact hn.trans (lt_add_one _)
    refine le_iSup_of_le n ?_
    change _ ≤ (B n).indicator (fun x => ‖f x‖ₑ ^ p) x
    rw [indicator_of_mem hx]
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ p ≤ C ^ p := by
    have h1 : ∫⁻ x, ‖f x‖ₑ ^ p = ⨆ n, ∫⁻ x, g n x := by
      rw [← lintegral_iSup (fun n => (hf.enorm.pow_const p).indicator
        (measurableSet_euclideanBall _ _)) hmono]
      exact lintegral_congr fun x => (hsup x).symm
    rw [h1]
    refine iSup_le fun n => ?_
    rw [lintegral_indicator (measurableSet_euclideanBall _ _)]
    have h2 := h n
    rw [hrepr, one_div] at h2
    exact (ENNReal.rpow_inv_le_iff hp).mp h2
  rw [hrepr, one_div]
  exact (ENNReal.rpow_inv_le_iff hp).mpr hlint

/-- **The real `L^p` gradient estimate on `ℝ^d`**, `p > 2`: a gradient field `v ∈ L²` with
`∫ v·∇φ = -∫ h·∇φ` satisfies `‖v‖_p ≤ C p ‖h‖_p`, `C = C(d)`. -/
theorem graphNodeB_whole_space_gradient_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p : ℝ}, 2 < p → ∀ {v h : Vec d → Vec d},
      Measurable v → (∀ i, MemLp (fun x => v x i) 2 (volume : Measure (Vec d))) →
      (∀ i, MemLp (fun x => h x i) 2 (volume : Measure (Vec d))) →
      MemLp (fun x => vecEuclideanNorm (h x)) (ENNReal.ofReal p) (volume : Measure (Vec d)) →
      ∀ φ : ℕ → WeakTestFunction (univ : Set (Vec d)),
        (∀ i, Tendsto (fun n => eLpNorm (fun x => (φ n).grad x i - v x i) 2
          (volume : Measure (Vec d))) atTop (𝓝 0)) →
        (∀ χ : WeakTestFunction (univ : Set (Vec d)),
          ∫ x, vecDot (v x) (χ.grad x) = -∫ x, vecDot (h x) (χ.grad x)) →
        eLpNorm (fun x => vecEuclideanNorm (v x)) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * p) *
            eLpNorm (fun x => vecEuclideanNorm (h x)) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := Foundations.CZ.exists_ball_interior_gradient_bound d hd
  refine ⟨C, hC, fun {p} hp {v h} hvm hv hh hhp φ hφ heq => ?_⟩
  have hp0 : 0 < p := by linarith only [hp]
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set H := eLpNorm (fun x => vecEuclideanNorm (h x)) (ENNReal.ofReal p) volume with hH
  have hHt : H ≠ ⊤ := hhp.eLpNorm_ne_top
  have hgm : Measurable fun x => vecEuclideanNorm (v x) := measurable_vecEuclideanNorm.comp hvm
  refine graphNodeB_eLpNorm_le_of_balls hgm hp0 fun n => ?_
  set ρ : ℝ := (n : ℝ) + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  set E : ℝ := Real.sqrt (∫ x, vecNormSq (v x)) with hE
  have hvsq : Integrable (fun x => vecNormSq (v x)) volume := by
    simp only [vecNormSq_eq_sum_sq]
    exact integrable_finsetSum _ fun i _ => (hv i).integrable_sq
  let m := fun R : ℝ => (volume (euclideanBall (0 : Vec d) R)).toReal
  have hmlim : Tendsto m atTop atTop := by
    refine (((tendsto_pow_atTop (Nat.ne_of_gt hd)).const_mul_atTop
      (volume_euclideanBall_toReal_pos (0 : Vec d) one_pos))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    change _ = (volume (euclideanBall (0 : Vec d) R)).toReal
    rw [volume_euclideanBall_toReal_eq_unit_mul_of_pos (0 : Vec d) hR, mul_comm]
  have hlim : Tendsto (fun R : ℝ => C * (m R ^ (1 / p - 1 / 2) * E + p * H.toReal)) atTop
      (𝓝 (C * p * H.toReal)) := by
    have hneg : 1 / 2 - 1 / p > 0 := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hp)
    have hdec := (tendsto_rpow_neg_atTop hneg).comp hmlim
    have ht := (hdec.mul_const E).add_const (p * H.toReal)
    simpa only [Function.comp_def, neg_sub, zero_mul, zero_add, mul_assoc] using ht.const_mul C
  have hfin : eLpNorm (fun x => vecEuclideanNorm (v x)) (ENNReal.ofReal p)
      (volume.restrict (euclideanBall (0 : Vec d) ρ)) ≠ ⊤ ∧
      (eLpNorm (fun x => vecEuclideanNorm (v x)) (ENNReal.ofReal p)
        (volume.restrict (euclideanBall (0 : Vec d) ρ))).toReal ≤ C * p * H.toReal := by
    have hev : ∀ᶠ R : ℝ in atTop,
        eLpNorm (fun x => vecEuclideanNorm (v x)) (ENNReal.ofReal p)
          (volume.restrict (euclideanBall (0 : Vec d) ρ)) ≠ ⊤ ∧
        (eLpNorm (fun x => vecEuclideanNorm (v x)) (ENNReal.ofReal p)
          (volume.restrict (euclideanBall (0 : Vec d) ρ))).toReal ≤
          C * (m R ^ (1 / p - 1 / 2) * E + p * H.toReal) := by
      filter_upwards [eventually_ge_atTop (2 * ρ)] with R hR2
      have hR : 0 < R := lt_of_lt_of_le (by positivity) hR2
      have hhalf : 0 < R / 2 := by positivity
      set B := euclideanBall (0 : Vec d) R with hB
      set W := euclideanBall (0 : Vec d) (R / 2) with hW
      have hsub : W ⊆ B := euclideanBall_mono hhalf.le (by linarith only [hR])
      have hρW : euclideanBall (0 : Vec d) ρ ⊆ W :=
        euclideanBall_mono hρ0.le (by linarith only [hR2])
      obtain ⟨u, hu⟩ := graphNodeB_ball_potential hv φ hφ hR
      have hsol : IsWeakDivergenceFormSolutionOn (fun _ => (1 : Mat d)) B u 0 h := by
        intro χ
        have hdata : DivergenceFormL2DataOn (fun _ => (1 : Mat d)) B u 0 h := by
          refine ⟨?_, ?_, fun i => (hh i).restrict B⟩
          · intro i
            have e : (fun x => matVecMul (1 : Mat d) (u.grad x) i) = fun x => v x i := by
              funext x
              rw [hu]
              exact congrFun (Matrix.one_mulVec (v x)) i
            change MemLp (fun x => matVecMul (1 : Mat d) (u.grad x) i) 2 (volume.restrict B)
            rw [e]
            exact (hv i).restrict B
          · exact MemLp.zero
        refine ⟨hdata.testable χ, ?_⟩
        let χU : WeakTestFunction (univ : Set (Vec d)) :=
          ⟨χ.toFun, χ.contDiff, χ.hasCompactSupport, subset_univ _⟩
        have hzero : ∀ x ∉ B, ∀ F : Vec d, vecDot F (χU.grad x) = 0 := by
          intro x hx F
          refine Finset.sum_eq_zero fun i _ => ?_
          have h0 : χU.grad x i = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ χ.toFun y (basisVec i))
              fun h => hx (χ.tsupport_subset (tsupport_fderiv_apply_subset ℝ (basisVec i) h))
          rw [h0, mul_zero]
        have h1 : ∫ x in B, vecDot (v x) (χU.grad x) = ∫ x, vecDot (v x) (χU.grad x) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzero x hx _
        have h2 : ∫ x in B, vecDot (h x) (χU.grad x) = ∫ x, vecDot (h x) (χU.grad x) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzero x hx _
        have h3 : ∫ x in B, vecDot (matVecMul (1 : Mat d) (u.grad x)) (χ.grad x) =
            ∫ x in B, vecDot (v x) (χU.grad x) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [hu, show matVecMul (1 : Mat d) (v x) = v x from Matrix.one_mulVec (v x)]
          rfl
        have h4 : ∫ x in B, vecDot (h x) (χ.grad x) = ∫ x in B, vecDot (h x) (χU.grad x) := rfl
        rw [h3, h4, h1, h2, heq χU]
        simp
      have hpdef : IsMatrixPerturbationLE (1 / (C * p)) (1 : Mat d) 1 := by
        intro ξ
        rw [sub_self, show matVecMul (0 : Mat d) ξ = 0 from Matrix.zero_mulVec ξ,
          vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg hC0 hp0.le))
          (vecEuclideanNorm_nonneg _)
      obtain ⟨-, hmem, hest⟩ := hb hp.le hR 0 (fun _ => (1 : Mat d))
        (fun _ _ => aemeasurable_const) (Eventually.of_forall fun _ => hpdef)
        u h (fun i => ((hh i).restrict B).aestronglyMeasurable) (hhp.restrict B) hsol
      rw [hu] at hmem hest
      rw [graphNodeB_fieldMeanNorm_eq hp0 (volume_euclideanBall_ne_top 0 hhalf.le).lt_top,
        graphNodeB_fieldMeanNorm_eq hp0 (volume_euclideanBall_ne_top 0 hR.le).lt_top] at hest
      have hmρ : eLpNorm (fun x => vecEuclideanNorm (v x)) (ENNReal.ofReal p)
          (volume.restrict (euclideanBall (0 : Vec d) ρ)) ≤
          eLpNorm (fun x => vecEuclideanNorm (v x)) (ENNReal.ofReal p) (volumeOn W) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hρW le_rfl)
      refine ⟨ne_top_of_le_ne_top hmem.eLpNorm_ne_top hmρ,
        (ENNReal.toReal_mono hmem.eLpNorm_ne_top hmρ).trans ?_⟩
      have havg : Real.sqrt (integralAverage B (fun x => vecNormSq (v x))) ≤
          m R ^ (-(1 / 2 : ℝ)) * E := by
        have hm0 : 0 ≤ m R := ENNReal.toReal_nonneg
        have hI : ∫ x in B, vecNormSq (v x) ≤ ∫ x, vecNormSq (v x) :=
          setIntegral_le_integral hvsq (Eventually.of_forall fun x => vecNormSq_nonneg _)
        change Real.sqrt ((m R)⁻¹ * ∫ x in B, vecNormSq (v x)) ≤ _
        rw [Real.sqrt_mul (inv_nonneg.mpr hm0), Real.rpow_neg hm0, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_inv]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hI) (Real.sqrt_nonneg _)
      have hm : 0 < m R := volume_euclideanBall_toReal_pos _ hR
      have hmhalf : 0 < m (R / 2) := volume_euclideanBall_toReal_pos _ hhalf
      have hmle : m (R / 2) ≤ m R :=
        ENNReal.toReal_mono (volume_euclideanBall_ne_top _ hR.le) (measure_mono hsub)
      have hfac := Real.rpow_le_rpow_of_nonpos hmhalf hmle
        (neg_nonpos.mpr (by positivity : 0 ≤ 1 / p))
      set N := (eLpNorm (fun x => vecEuclideanNorm (v x)) (ENNReal.ofReal p)
        (volumeOn W)).toReal with hN
      have hfrest : (eLpNorm (fun x => vecEuclideanNorm (h x)) (ENNReal.ofReal p)
          (volumeOn B)).toReal ≤ H.toReal :=
        ENNReal.toReal_mono hHt (eLpNorm_mono_measure _ Measure.restrict_le_self)
      have h₁ : m R ^ (-(1 / p)) * N ≤
          C * (m R ^ (-(1 / 2 : ℝ)) * E + p * (m R ^ (-(1 / p)) * H.toReal)) :=
        (mul_le_mul_of_nonneg_right hfac ENNReal.toReal_nonneg).trans
          (hest.trans (mul_le_mul_of_nonneg_left
            (add_le_add havg (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hfrest (Real.rpow_nonneg hm.le _)) hp0.le)) hC0))
      refine le_of_mul_le_mul_left (h₁.trans_eq ?_) (Real.rpow_pos_of_pos hm (-(1 / p)))
      have he : m R ^ (-(1 / p)) * m R ^ (1 / p - 1 / 2) = m R ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hm]
        congr 1
        ring
      rw [← he]
      ring
    obtain ⟨R, hR⟩ := hev.exists
    refine ⟨hR.1, ge_of_tendsto hlim (hev.mono fun _ h => h.2)⟩
  calc eLpNorm (fun x => vecEuclideanNorm (v x)) (ENNReal.ofReal p)
        (volume.restrict (euclideanBall (0 : Vec d) ρ))
      = ENNReal.ofReal (eLpNorm (fun x => vecEuclideanNorm (v x)) (ENNReal.ofReal p)
          (volume.restrict (euclideanBall (0 : Vec d) ρ))).toReal :=
        (ENNReal.ofReal_toReal hfin.1).symm
    _ ≤ ENNReal.ofReal (C * p * H.toReal) := ENNReal.ofReal_le_ofReal hfin.2
    _ = ENNReal.ofReal (C * p) * H := by
        rw [ENNReal.ofReal_mul (mul_nonneg hC0 hp0.le), ENNReal.ofReal_toReal hHt]

/-- A gradient field is, in real and imaginary parts, an `L²` limit of test gradients. -/
theorem graphNodeB_gradSpace_seq {V : GraphNodeBL2 d} (hV : V ∈ graphNodeBGradSpace d) :
    (∃ φ : ℕ → WeakTestFunction (univ : Set (Vec d)), ∀ i,
      Tendsto (fun n => eLpNorm (fun x => (φ n).grad x i - (V x i).re) 2
        (volume : Measure (Vec d))) atTop (𝓝 0)) ∧
      ∃ ψ : ℕ → WeakTestFunction (univ : Set (Vec d)), ∀ i,
        Tendsto (fun n => eLpNorm (fun x => (ψ n).grad x i - (V x i).im) 2
          (volume : Measure (Vec d))) atTop (𝓝 0) := by
  obtain ⟨S, hS, hlim⟩ := mem_closure_iff_seq_limit.mp
    (show V ∈ closure (Submodule.span ℂ {V : GraphNodeBL2 d |
      ∃ φ : WeakTestFunction (univ : Set (Vec d)),
        V =ᵐ[volume] graphNodeBField φ.grad 0} : Set (GraphNodeBL2 d)) from hV)
  choose φ ψ h using fun n => graphNodeB_span_testGrad (hS n)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim
  have hmeasV (i : Fin d) : AEStronglyMeasurable (fun x => V x i) volume :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) i).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable V)
  have hcomp (n : ℕ) (i : Fin d) :
      ∀ᵐ x ∂(volume : Measure (Vec d)),
        ‖(φ n).grad x i - (V x i).re‖ ≤ ‖(⇑(S n) - ⇑V) x‖ ∧
          ‖(ψ n).grad x i - (V x i).im‖ ≤ ‖(⇑(S n) - ⇑V) x‖ := by
    filter_upwards [h n] with x hx
    have hle := PiLp.norm_apply_le ((⇑(S n) - ⇑V) x) i
    have e : (⇑(S n) - ⇑V) x i =
        (((φ n).grad x i : ℂ) + Complex.I * ((ψ n).grad x i : ℂ)) - V x i := by
      rw [Pi.sub_apply, PiLp.sub_apply, hx, graphNodeBField_apply]
    rw [e] at hle
    have hre := (Complex.abs_re_le_norm _).trans hle
    have him := (Complex.abs_im_le_norm _).trans hle
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
      add_zero] at hre
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] at him
    exact ⟨hre, him⟩
  have hcont (χ : WeakTestFunction (univ : Set (Vec d))) (i : Fin d) :
      Continuous fun x => χ.grad x i :=
    (χ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨⟨φ, fun i => ?_⟩, ⟨ψ, fun i => ?_⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => eLpNorm_mono_ae ?_ ((hcomp n i).mono fun _ h => h.1)
    exact (hcont (φ n) i).aestronglyMeasurable.sub
      (Complex.continuous_re.comp_aestronglyMeasurable (hmeasV i))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => eLpNorm_mono_ae ?_ ((hcomp n i).mono fun _ h => h.2)
    exact (hcont (ψ n) i).aestronglyMeasurable.sub
      (Complex.continuous_im.comp_aestronglyMeasurable (hmeasV i))

end IsotropicDrift.GraphNodesB

end
