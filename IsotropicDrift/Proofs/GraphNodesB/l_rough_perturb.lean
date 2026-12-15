/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GraphNodesB.l_rough_thorin
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
import IsotropicDrift.Proofs.GraphNodesB.l_rough_interpolate
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import PDEFoundation.Geometry.EuclideanBall.Topology
import PDEFoundation.Sobolev.Ch4.Compact
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Graph node `l.rough#perturb`

Section 6: for `H ∈ L²(ℝ^d; ℝ^d)` let `ℛH = ∇ξ`, where `∇ξ ∈ L²` and `-Δξ = ∇·H`.  The
operator `ℛ` has norm `1` on `L²` and a finite norm `A_p(d)` on `L^p`, `1 < p < ∞`, and
`A_p ≤ max {1, A_{2d}}` for `2 ≤ p ≤ 2d` by Riesz–Thorin.  Fix
`c₂ = min {1/2, (2 A_{2d})⁻¹}`.  If `|m| ≤ c₂`, `G ∈ L² ∩ L^p` with `p ∈ [2, 2d]`, and
`w ∈ H¹(ℝ^d)` (compactly supported, as `w = ψu`) solves `-Δw = ∇·(m∇w + G)`, then
`∇w = ℛ(m∇w + G)` and `∇w ∈ L^p`.

`ℛ` is `graphNodeBRiesz d` (on complex fields; real fields are `graphNodeBField H 0`), `A_p` is
`graphNodeBRieszNorm d p` and `c₂` is `graphNodeBRoughConstant d`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology InnerProductSpace

namespace IsotropicDrift.GraphNodesB

variable {d : ℕ}

/-- The constant `c₂(d) = min {1/2, (2 A_{2d}(d))⁻¹}` of `l.rough`(ii). -/
@[expose] noncomputable def graphNodeBRoughConstant (d : ℕ) : ℝ :=
  min (1 / 2) ((2 * graphNodeBRieszNorm d (2 * d))⁻¹)

/-- `ℛ` has a finite norm `A_p` on `L^p`, `1 < p < ∞`: `A_p` itself bounds `ℛ`. -/
theorem graphNodeB_riesz_finite (hd : 0 < d) {p : ℝ} (hp : 1 < p) :
    graphNodeBRieszNorm d p ∈ graphNodeBRieszBounds d p := by
  refine graphNodeB_rieszNorm_mem ?_
  rcases le_or_gt 2 p with h | h
  · exact graphNodeB_rieszBounds_nonempty hd h
  · exact ⟨_, graphNodeB_rieszBounds_dual hd hp h⟩

/-- `A_p ≤ max {1, A_q}` for `2 ≤ p ≤ q` (Riesz–Thorin). -/
theorem graphNodeB_rieszNorm_le (hd : 0 < d) {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    graphNodeBRieszNorm d p ≤ max 1 (graphNodeBRieszNorm d q) :=
  csInf_le (graphNodeB_rieszBounds_bddBelow d p)
    (graphNodeB_rieszBounds_interpolate hd hp hpq)

/-- `A_q ≥ 1` for `q > 1`, since `ℛ(∇φ) = -∇φ`. -/
theorem graphNodeB_one_le_rieszNorm (hd : 0 < d) {q : ℝ} (hq : 1 < q) :
    1 ≤ graphNodeBRieszNorm d q := by
  have h2 : graphNodeBRieszNorm d 2 = 1 := graphNodeB_rieszNorm_two hd
  have hA := graphNodeB_riesz_finite (d := d) hd hq
  -- a test gradient with nonzero norm
  obtain ⟨φ, hφ⟩ : ∃ φ : WeakTestFunction (univ : Set (Vec d)), graphNodeBTestGrad φ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : (0 : ℝ) ∈ graphNodeBRieszBounds d 2 := by
      refine ⟨le_rfl, fun G _ => ?_⟩
      have hG : graphNodeBGradSpace d = ⊥ := by
        refine le_antisymm ?_ bot_le
        refine Submodule.topologicalClosure_minimal _ ?_ isClosed_singleton
        rw [Submodule.span_le]
        rintro V ⟨φ, hV⟩
        have e : V = graphNodeBTestGrad φ :=
          Lp.ext (hV.trans (graphNodeBTestGrad_coeFn φ).symm)
        rw [SetLike.mem_coe, Submodule.mem_bot, e, h φ]
      have hR : graphNodeBRiesz d G = 0 := by
        have := graphNodeB_riesz_mem G
        rwa [hG, Submodule.mem_bot] at this
      rw [hR, eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
      exact zero_le
    have := csInf_le (graphNodeB_rieszBounds_bddBelow d 2) h0
    change graphNodeBRieszNorm d 2 ≤ 0 at this
    rw [h2] at this
    exact absurd this (not_le.mpr one_pos)
  have hmem : MemLp (graphNodeBTestGrad φ) (ENNReal.ofReal q) volume := by
    have hcont : Continuous (graphNodeBField φ.grad 0) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      have h : Continuous fun x => φ.grad x i :=
        (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      refine (Complex.continuous_ofReal.comp h).add ?_
      simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero]
      exact continuous_const
    have hs : HasCompactSupport (graphNodeBField φ.grad (0 : Vec d → Vec d)) := by
      refine HasCompactSupport.intro φ.hasCompactSupport fun x hx => ?_
      ext i
      have h : φ.partialDeriv i x = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ.toFun y (basisVec i))
          fun h => hx (tsupport_fderiv_apply_subset ℝ (basisVec i) h)
      simp [graphNodeBField_apply, WeakTestFunction.grad, h]
    exact (hcont.memLp_of_hasCompactSupport hs).ae_eq (graphNodeBTestGrad_coeFn φ).symm
  have h := hA.2 (graphNodeBTestGrad φ) hmem
  rw [graphNodeB_riesz_of_testGrad, eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg] at h
  have h0 : eLpNorm (graphNodeBTestGrad φ) (ENNReal.ofReal q) volume ≠ 0 := by
    intro h0
    refine hφ ((Lp.eq_zero_iff_ae_eq_zero).mpr ((eLpNorm_eq_zero_iff ?_).mp h0))
    exact (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)).ne'
  have h2' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem.eLpNorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.1] at h2'
  exact le_of_mul_le_mul_right (by rwa [one_mul])
    (ENNReal.toReal_pos h0 hmem.eLpNorm_ne_top)

/-- `0 < c₂ ≤ 1/2`. -/
theorem graphNodeB_roughConstant_pos (hd : 3 ≤ d) :
    0 < graphNodeBRoughConstant d ∧ graphNodeBRoughConstant d ≤ 1 / 2 := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hA := graphNodeB_one_le_rieszNorm (d := d) (q := 2 * d) (by omega)
    (by linarith only [h3])
  exact ⟨lt_min (by norm_num) (inv_pos.mpr (by linarith only [hA])), min_le_left _ _⟩

/-- A real matrix field applied to a complex field. -/
@[expose] noncomputable def graphNodeBMulField (m : Vec d → Mat d)
    (V : Vec d → GraphNodeBCVec d) (x : Vec d) : GraphNodeBCVec d :=
  WithLp.toLp 2 fun i => ∑ j, (m x i j : ℂ) * V x j

private theorem graphNodeB_norm_mulField_le {m : Vec d → Mat d} {c : ℝ} (hc : 0 ≤ c)
    {x : Vec d} (hm : ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (m x) ξ) ≤ c * vecEuclideanNorm ξ)
    (V : Vec d → GraphNodeBCVec d) : ‖graphNodeBMulField m V x‖ ≤ c * ‖V x‖ := by
  let a : Vec d := fun i => (V x i).re
  let b : Vec d := fun i => (V x i).im
  have hsq (w : GraphNodeBCVec d) : ‖w‖ ^ 2 =
      vecEuclideanNorm (fun i => (w i).re) ^ 2 + vecEuclideanNorm (fun i => (w i).im) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, vecEuclideanNorm_sq, vecEuclideanNorm_sq, vecNormSq_eq_sum_sq,
      vecNormSq_eq_sum_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : (fun i => (graphNodeBMulField m V x i).re) = matVecMul (m x) a := by
    funext i
    change (∑ j, (m x i j : ℂ) * V x j).re = ∑ j, m x i j * a j
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.re_ofReal_mul]
  have him : (fun i => (graphNodeBMulField m V x i).im) = matVecMul (m x) b := by
    funext i
    change (∑ j, (m x i j : ℂ) * V x j).im = ∑ j, m x i j * b j
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.im_ofReal_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow, hsq, hsq (V x), hre, him]
  have h1 := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hm a) 2
  have h2 := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hm b) 2
  rw [mul_pow] at h1 h2
  change vecEuclideanNorm (matVecMul (m x) a) ^ 2 + vecEuclideanNorm (matVecMul (m x) b) ^ 2 ≤
    c ^ 2 * (vecEuclideanNorm a ^ 2 + vecEuclideanNorm b ^ 2)
  rw [mul_add]
  exact add_le_add h1 h2

private theorem graphNodeB_aestronglyMeasurable_mulField {m : Vec d → Mat d}
    (hm : ∀ i j, AEStronglyMeasurable (fun x => m x i j) volume)
    {V : Vec d → GraphNodeBCVec d} (hV : AEStronglyMeasurable V volume) :
    AEStronglyMeasurable (graphNodeBMulField m V) volume := by
  have h : AEStronglyMeasurable (fun x => fun i => ∑ j, (m x i j : ℂ) * V x j)
      (volume : Measure (Vec d)) := by
    refine (aemeasurable_pi_iff.mpr fun i => ?_).aestronglyMeasurable
    refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_).aemeasurable
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable (hm i j)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) j).comp_aestronglyMeasurable hV)
  exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable h

private theorem graphNodeB_eLpNorm_mulField_le {m : Vec d → Mat d} {c : ℝ} (hc : 0 ≤ c)
    (hmm : ∀ i j, AEStronglyMeasurable (fun x => m x i j) volume)
    (hm : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (m x) ξ) ≤ c * vecEuclideanNorm ξ)
    {V : Vec d → GraphNodeBCVec d} (hV : AEStronglyMeasurable V volume) (p : ℝ≥0∞) :
    eLpNorm (graphNodeBMulField m V) p volume ≤ ENNReal.ofReal c * eLpNorm V p volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (graphNodeB_aestronglyMeasurable_mulField hmm hV)
    (hm.mono fun _ hx => graphNodeB_norm_mulField_le hc hx V) p

/-- **The perturbation step** (Section 6): for `|m| ≤ c₂`, a gradient `X` with
`X = ℛ(m X + G)` and `G ∈ L² ∩ L^p`, `p ∈ [2, 2d]`, lies in `L^p`: the Neumann series for
`(I - ℛm)⁻¹ ℛ G` converges in `L²` and is bounded in `L^p`. -/
theorem graphNodeB_neumann (hd : 3 ≤ d) {p : ℝ} (hp : 2 ≤ p) (hpd : p ≤ 2 * d)
    {m : Vec d → Mat d} (hmm : ∀ i j, AEStronglyMeasurable (fun x => m x i j) volume)
    (hm : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (m x) ξ) ≤
        graphNodeBRoughConstant d * vecEuclideanNorm ξ)
    {G X H : GraphNodeBL2 d} (hG : MemLp G (ENNReal.ofReal p) volume)
    (hH : H =ᵐ[volume] fun x => graphNodeBMulField m X x + G x)
    (hX : X = graphNodeBRiesz d H) :
    MemLp X (ENNReal.ofReal p) volume := by
  have hd0 : 0 < d := by omega
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set c := graphNodeBRoughConstant d with hc
  obtain ⟨hc0, hc2⟩ := graphNodeB_roughConstant_pos hd
  have hp1 : 1 < p := by linarith only [hp]
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  set A := graphNodeBRieszNorm d p with hAdef
  have hA := graphNodeB_riesz_finite (d := d) hd0 hp1
  have hAc : A * c ≤ 1 / 2 := by
    set B := graphNodeBRieszNorm d (2 * d) with hB
    have hB1 : 1 ≤ B := graphNodeB_one_le_rieszNorm hd0 (by linarith only [h3])
    have hAB : A ≤ B := by
      have h := graphNodeB_rieszNorm_le hd0 hp hpd
      rwa [max_eq_right hB1] at h
    have hcB : c ≤ (2 * B)⁻¹ := min_le_right _ _
    have h2B : (0 : ℝ) < 2 * B := by linarith only [hB1]
    calc A * c ≤ B * (2 * B)⁻¹ :=
          mul_le_mul hAB hcB hc0.le (zero_le_one.trans hB1)
      _ = 1 / 2 := by
          have : B ≠ 0 := (lt_of_lt_of_le one_pos hB1).ne'
          field_simp
  have hmul (V : GraphNodeBL2 d) : MemLp (graphNodeBMulField m V) 2 volume :=
    (graphNodeB_eLpNorm_mulField_le hc0.le hmm hm (Lp.aestronglyMeasurable V) 2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp V).eLpNorm_lt_top)
  let M (V : GraphNodeBL2 d) : GraphNodeBL2 d := (hmul V).toLp _
  let step (V : GraphNodeBL2 d) : GraphNodeBL2 d := graphNodeBRiesz d (M V + G)
  have hfix : step X = X := by
    have e : M X + G = H := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add (M X) G, (hmul X).coeFn_toLp, hH] with x h1 h2 h4
      rw [h1, Pi.add_apply, h2, h4]
    change graphNodeBRiesz d (M X + G) = X
    rw [e, ← hX]
  -- contraction in `L²`
  have hcontr (V W : GraphNodeBL2 d) : ‖step V - step W‖ ≤ 1 / 2 * ‖V - W‖ := by
    have e : step V - step W = graphNodeBRiesz d (M V - M W) := by
      change graphNodeBRiesz d (M V + G) - graphNodeBRiesz d (M W + G) = _
      rw [← map_sub, add_sub_add_right_eq_sub]
    rw [e]
    refine (graphNodeB_riesz_norm_le _).trans ?_
    have hae : (M V - M W : GraphNodeBL2 d) =ᵐ[volume] graphNodeBMulField m (⇑(V - W)) := by
      filter_upwards [Lp.coeFn_sub (M V) (M W), (hmul V).coeFn_toLp, (hmul W).coeFn_toLp,
        Lp.coeFn_sub V W] with x h1 h2 h4 h5
      rw [h1, Pi.sub_apply, h2, h4]
      ext i
      change (∑ j, (m x i j : ℂ) * V x j) - ∑ j, (m x i j : ℂ) * W x j =
        ∑ j, (m x i j : ℂ) * (⇑(V - W) x) j
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h5, Pi.sub_apply, PiLp.sub_apply, mul_sub]
    have h := graphNodeB_eLpNorm_mulField_le hc0.le hmm hm
      (Lp.aestronglyMeasurable (V - W)) 2
    rw [← eLpNorm_congr_ae hae] at h
    have h' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le, ← Lp.norm_def, ← Lp.norm_def] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
  -- the iterates
  let Y : ℕ → GraphNodeBL2 d := fun n => step^[n] 0
  have hY (n : ℕ) : Y (n + 1) = step (Y n) := Function.iterate_succ_apply' step n 0
  have hYX (n : ℕ) : ‖Y n - X‖ ≤ (1 / 2) ^ n * ‖Y 0 - X‖ := by
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih =>
      have h := hcontr (Y n) X
      rw [hfix, ← hY] at h
      refine h.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq ?_)
      rw [pow_succ]
      ring
  have hlim : Tendsto Y atTop (𝓝 X) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hYX ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const ‖Y 0 - X‖
    rwa [zero_mul] at h
  -- the uniform `L^p` bound
  set g := eLpNorm G (ENNReal.ofReal p) volume with hg
  have hgt : g ≠ ⊤ := hG.eLpNorm_ne_top
  set N : ℝ := 2 * A * g.toReal with hN
  have hN0 : 0 ≤ N := mul_nonneg (mul_nonneg two_pos.le hA.1) ENNReal.toReal_nonneg
  have hbound (n : ℕ) : eLpNorm (Y n) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal N := by
    induction n with
    | zero =>
      change eLpNorm (⇑(0 : GraphNodeBL2 d)) _ _ ≤ _
      rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
      exact zero_le
    | succ n ih =>
      have hae : (M (Y n) + G : GraphNodeBL2 d) =ᵐ[volume]
          graphNodeBMulField m (Y n) + ⇑G := by
        filter_upwards [Lp.coeFn_add (M (Y n)) G, (hmul (Y n)).coeFn_toLp] with x h1 h2
        rw [h1, Pi.add_apply, Pi.add_apply, h2]
      have hin : eLpNorm (⇑(M (Y n) + G)) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal c * ENNReal.ofReal N + g := by
        rw [eLpNorm_congr_ae hae]
        refine (eLpNorm_add_le hpE).trans (add_le_add ?_ le_rfl)
        exact (graphNodeB_eLpNorm_mulField_le hc0.le hmm hm
          (Lp.aestronglyMeasurable _) _).trans (mul_le_mul_right ih _)
      have hinm : MemLp (⇑(M (Y n) + G)) (ENNReal.ofReal p) volume :=
        hin.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ENNReal.ofReal_lt_top, hgt.lt_top⟩)
      rw [hY]
      refine (hA.2 _ hinm).trans ((mul_le_mul_right hin _).trans ?_)
      rw [← ENNReal.ofReal_toReal hgt, ← ENNReal.ofReal_mul hc0.le,
        ← ENNReal.ofReal_add (mul_nonneg hc0.le hN0) ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul hA.1]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := mul_le_mul_of_nonneg_right hAc hN0
      calc A * (c * N + g.toReal) = A * c * N + A * g.toReal := by ring
        _ ≤ 1 / 2 * N + A * g.toReal := add_le_add h1 le_rfl
        _ = N := by rw [hN]; ring
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun k => Lp.aestronglyMeasurable (Y (ns k))) _ (Lp.aestronglyMeasurable X) hae
  refine hfatou.trans_lt ?_
  exact (liminf_le_of_frequently_le'
    (Frequently.of_forall fun k => hbound (ns k))).trans_lt ENNReal.ofReal_lt_top

/-- **`l.rough#perturb`** (Section 6).

1. `ℛ H` is the gradient field with `-Δξ = ∇·H`; it has norm `1` on `L²`.
2. It has a finite norm `A_p` on `L^p`, `1 < p < ∞`, and `A_p ≤ max {1, A_{2d}}` for
   `2 ≤ p ≤ 2d`.
3. `c₂ = min {1/2, (2 A_{2d})⁻¹} ∈ (0, 1/2]`.
4. If `|m| ≤ c₂`, `G ∈ L² ∩ L^p` with `p ∈ [2, 2d]`, and the compactly supported
   `w ∈ H¹(ℝ^d)` satisfies `-Δw = ∇·(m∇w + G)`, then `∇w = ℛ(m∇w + G)` and `∇w ∈ L^p`. -/
theorem graphNodeB_l_rough_perturb (hd : 3 ≤ d) :
    (∀ H V : GraphNodeBL2 d, V = graphNodeBRiesz d H ↔
        V ∈ graphNodeBGradSpace d ∧ ∀ φ : WeakTestFunction (univ : Set (Vec d)),
          ∫ x, ∑ i, (φ.grad x i : ℂ) * (H x i + V x i) = 0) ∧
      graphNodeBRieszNorm d 2 = 1 ∧
      (∀ p : ℝ, 1 < p → graphNodeBRieszNorm d p ∈ graphNodeBRieszBounds d p) ∧
      (∀ p : ℝ, 2 ≤ p → p ≤ 2 * d →
        graphNodeBRieszNorm d p ≤ max 1 (graphNodeBRieszNorm d (2 * d))) ∧
      graphNodeBRoughConstant d =
        min (1 / 2) ((2 * graphNodeBRieszNorm d (2 * d))⁻¹) ∧
      0 < graphNodeBRoughConstant d ∧ graphNodeBRoughConstant d ≤ 1 / 2 ∧
      ∀ (p : ℝ), 2 ≤ p → p ≤ 2 * d →
      ∀ m : Vec d → Mat d, (∀ i j, AEStronglyMeasurable (fun x => m x i j) volume) →
        (∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
          vecEuclideanNorm (matVecMul (m x) ξ) ≤
            graphNodeBRoughConstant d * vecEuclideanNorm ξ) →
      ∀ G : Vec d → Vec d, (∀ i, MemLp (fun x => G x i) 2 volume) →
        (∀ i, MemLp (fun x => G x i) (ENNReal.ofReal p) volume) →
      ∀ (w : H1Function (univ : Set (Vec d))) (K : Set (Vec d)), IsCompact K →
        (∀ x ∉ K, w.toFun x = 0) → (∀ x ∉ K, w.grad x = 0) →
        (∀ φ : WeakTestFunction (univ : Set (Vec d)),
          ∫ x, vecDot (w.grad x) (φ.grad x) =
            -∫ x, vecDot (matVecMul (m x) (w.grad x) + G x) (φ.grad x)) →
        (∃ X H : GraphNodeBL2 d,
          X =ᵐ[volume] graphNodeBField w.grad 0 ∧
          H =ᵐ[volume] graphNodeBField (fun x => matVecMul (m x) (w.grad x) + G x) 0 ∧
          X = graphNodeBRiesz d H) ∧
          ∀ i, MemLp (fun x => w.grad x i) (ENNReal.ofReal p) volume := by
  have hd0 : 0 < d := by omega
  obtain ⟨hc0, hc2⟩ := graphNodeB_roughConstant_pos hd
  refine ⟨fun H V => ?_, graphNodeB_rieszNorm_two hd0,
    fun p hp => graphNodeB_riesz_finite hd0 hp,
    fun p hp hpd => graphNodeB_rieszNorm_le hd0 hp hpd, rfl, hc0, hc2, ?_⟩
  · rw [graphNodeB_riesz_unique, graphNodeB_mem_orthogonal_iff]
    refine and_congr_right fun _ => forall_congr' fun φ => ?_
    refine Eq.congr_left (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_add H V] with x hx
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx, Pi.add_apply, PiLp.add_apply]
  intro p hp hpd m hmm hm G hG2 hGp w K hK hw0 hwg0 heq
  set c := graphNodeBRoughConstant d with hc
  have hwg2 (i : Fin d) : MemLp (fun x => w.grad x i) 2 (volume : Measure (Vec d)) := by
    have h : MemLp (fun x => w.grad x i) 2 (volume.restrict (univ : Set (Vec d))) :=
      w.gradMemL2 i
    rwa [Measure.restrict_univ] at h
  -- fields
  have hfield {u : Vec d → Vec d} {r : ℝ≥0∞}
      (hu : ∀ i, MemLp (fun x => u x i) r (volume : Measure (Vec d))) :
      MemLp (graphNodeBField u 0) r (volume : Measure (Vec d)) := by
    have h : MemLp (fun x => fun i => (u x i : ℂ)) r (volume : Measure (Vec d)) :=
      MemLp.of_eval fun i => (hu i).ofReal
    have h' := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap
      |>.comp_memLp' h
    refine h'.ae_eq (Eventually.of_forall fun x => ?_)
    ext i
    change (u x i : ℂ) = (u x i : ℂ) + Complex.I * ((0 : ℝ) : ℂ)
    rw [Complex.ofReal_zero, mul_zero, add_zero]
  have hmw (i : Fin d) :
      MemLp (fun x => matVecMul (m x) (w.grad x) i) 2 (volume : Measure (Vec d)) := by
    have htop (j : Fin d) : MemLp (fun x => m x i j) ∞ (volume : Measure (Vec d)) := by
      refine memLp_top_of_bound (hmm i j) c ?_
      filter_upwards [hm] with x hx
      rw [Real.norm_eq_abs]
      exact Foundations.abs_apply_le_of_norm_matVecMul_le (c := m x) hx i j
    exact memLp_finsetSum _ fun j _ => (htop j).fun_mul (r := 2) (hwg2 j)
  set H0 : Vec d → Vec d := fun x => matVecMul (m x) (w.grad x) + G x with hH0
  have hH2 (i : Fin d) : MemLp (fun x => H0 x i) 2 (volume : Measure (Vec d)) :=
    (hmw i).add (hG2 i)
  set X : GraphNodeBL2 d := (hfield hwg2).toLp _ with hXdef
  set H : GraphNodeBL2 d := (hfield hH2).toLp _ with hHdef
  set GG : GraphNodeBL2 d := (hfield hG2).toLp _ with hGdef
  have hXae : X =ᵐ[volume] graphNodeBField w.grad 0 := (hfield hwg2).coeFn_toLp
  have hHae : H =ᵐ[volume] graphNodeBField H0 0 := (hfield hH2).coeFn_toLp
  have hGae : GG =ᵐ[volume] graphNodeBField G 0 := (hfield hG2).coeFn_toLp
  -- `∇w` is a gradient
  have hXmem : X ∈ graphNodeBGradSpace d := by
    obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_ball_lt 0 0
    set W := euclideanBall (0 : Vec d) (Real.sqrt d * R + 1) with hW
    have hWo : IsOpen W := isOpen_euclideanBall _ _
    have hKW : K ⊆ W := by
      intro x hx
      have h1 := hR hx
      rw [Metric.mem_ball, dist_zero_right] at h1
      rw [hW, mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero]
      have h2 : vecEuclideanNorm x ≤ Real.sqrt d * ‖x‖ := by
        rw [vecEuclideanNorm, ← Real.sqrt_sq (norm_nonneg x),
          ← Real.sqrt_mul (Nat.cast_nonneg d)]
        refine Real.sqrt_le_sqrt ?_
        rw [vecNormSq_eq_sum_sq]
        refine (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
          show x j ^ 2 ≤ ‖x‖ ^ 2 from ?_).trans_eq (by simp)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x j) 2
      exact (h2.trans (mul_le_mul_of_nonneg_left h1.le (Real.sqrt_nonneg _))).trans_lt
        (lt_add_one _)
    let v := Ch4Infra.toH10OfCompact hWo (w.restrict hWo (subset_univ W)) hKW hK
      (fun x _ hx => hw0 x hx)
    refine graphNodeB_h10_grad_mem v (hXae.trans (Eventually.of_forall fun x => ?_))
      hWo.measurableSet
    have e : W.indicator v.toH1Function.grad = w.grad := by
      funext y
      by_cases hy : y ∈ W
      · rw [indicator_of_mem hy]
        rfl
      · rw [indicator_of_notMem hy, hwg0 y fun h => hy (hKW h)]
    rw [e]
  have hXR : X = graphNodeBRiesz d H := by
    refine (graphNodeB_riesz_unique H X).mpr ⟨hXmem, ?_⟩
    rw [graphNodeB_mem_orthogonal_iff]
    intro φ
    have htest (i : Fin d) : MemLp (fun x => φ.grad x i) 2 (volume : Measure (Vec d)) := by
      have h : MemLp (fun x => φ.grad x i) 2 (volume.restrict (univ : Set (Vec d))) :=
        φ.memLp_partialDeriv i 2
      rwa [Measure.restrict_univ] at h
    have hdot {u : Vec d → Vec d}
        (hu : ∀ i, MemLp (fun x => u x i) 2 (volume : Measure (Vec d))) :
        Integrable (fun x => vecDot (u x) (φ.grad x)) volume :=
      integrable_finsetSum _ fun i _ => (hu i).integrable_mul (htest i)
    have hae : ∀ᵐ x ∂(volume : Measure (Vec d)),
        ∑ i, (φ.grad x i : ℂ) * (H + X) x i =
          ((vecDot (H0 x) (φ.grad x) + vecDot (w.grad x) (φ.grad x) : ℝ) : ℂ) := by
      filter_upwards [Lp.coeFn_add H X, hHae, hXae] with x h1 h2 h4
      rw [h1, Pi.add_apply, h2, h4]
      unfold vecDot
      rw [← Finset.sum_add_distrib, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PiLp.add_apply, graphNodeBField_apply, graphNodeBField_apply]
      simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero,
        Complex.ofReal_add, Complex.ofReal_mul]
      ring
    have hzero : ∫ x, (vecDot (H0 x) (φ.grad x) + vecDot (w.grad x) (φ.grad x)) = 0 := by
      rw [integral_add (hdot hH2) (hdot hwg2), heq φ]
      exact add_neg_cancel _
    rw [integral_congr_ae hae, integral_complex_ofReal, hzero, Complex.ofReal_zero]
  refine ⟨⟨X, H, hXae, hHae, hXR⟩, fun i => ?_⟩
  have hGGp : MemLp GG (ENNReal.ofReal p) volume := (hfield hGp).ae_eq hGae.symm
  have hHM : H =ᵐ[volume] fun x => graphNodeBMulField m X x + GG x := by
    filter_upwards [hHae, hXae, hGae] with x h1 h2 h4
    rw [h1, h4]
    ext j
    change ((H0 x j : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) =
      (∑ k, (m x j k : ℂ) * X x k) + ((G x j : ℂ) + Complex.I * ((0 : ℝ) : ℂ))
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    have e : ∑ k, (m x j k : ℂ) * X x k = ((matVecMul (m x) (w.grad x) j : ℝ) : ℂ) := by
      change _ = ((∑ k, m x j k * w.grad x k : ℝ) : ℂ)
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h2, graphNodeBField_apply]
      simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_mul]
    rw [e, ← Complex.ofReal_add]
    rfl
  have hXp := graphNodeB_neumann hd hp hpd hmm hm hGGp hHM hXR
  have hcomp := graphNodeB_memLp_apply hXp i
  have hre : MemLp (fun x => (X x i).re) (ENNReal.ofReal p) volume := hcomp.re
  refine hre.ae_eq (hXae.mono fun x hx => ?_)
  change (X x i).re = w.grad x i
  rw [hx, graphNodeBField_apply]
  simp

end IsotropicDrift.GraphNodesB

end
