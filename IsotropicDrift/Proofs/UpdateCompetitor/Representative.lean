/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.H1.ZeroExtension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The `C¹` representative of an `H¹₀` function with a continuous bounded weak gradient

For a test pair (Section 11) the field `F = V + ∇Ψ̄` is Hölder continuous, so `Ψ̄ ∈ H¹₀(U)`
has the continuous bounded weak gradient `F - V`.  Such a function has a representative `g`
which is Lipschitz on `ℝ^d` with the Euclidean constant `K = sup |∇Ψ̄|`, vanishes off `U`,
and is differentiable at every point of `U` with gradient `G`.  The proof mollifies the zero
extension of `Ψ̄`.
-/

public section

open MeasureTheory Set Filter Topology PDE PDE.Ch4Infra
open scoped Convolution

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

private theorem cmp_lsmul_conv (k f : Vec d → ℝ) (x : Vec d) :
    (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x = ∫ y, k (x - y) * f y := by
  rw [convolution_lsmul_swap]
  rfl

/-- The derivative of a mollification of a function with a weak gradient on `ℝ^d` is the
mollification of the weak gradient. -/
private theorem cmp_fderiv_mollify {f : Vec d → ℝ} {D : Vec d → Vec d}
    (hf : LocallyIntegrable f volume) (hD : HasWeakGradientOn univ f D)
    {k : Vec d → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k) (x : Vec d)
    (i : Fin d) :
    fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x (basisVec i) =
      ∫ y, k (x - y) * D y i := by
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by exact_mod_cast le_top)
  have h := hkc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk1 hf x
  rw [h.fderiv]
  have hex : ConvolutionExistsAt (fderiv ℝ k) f x
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Vec d)) volume :=
    (hkc.fderiv ℝ).convolutionExists_left _ (hk1.continuous_fderiv one_ne_zero) hf x
  have hint : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Vec d))
      (fderiv ℝ k t) (f (x - t))) volume := hex.integrable
  rw [convolution_def, ContinuousLinearMap.integral_apply hint]
  have h1 : (∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Vec d))
        (fderiv ℝ k t) (f (x - t)) (basisVec i)) =
      ∫ y, f y * fderiv ℝ k (x - y) (basisVec i) := by
    rw [← integral_sub_left_eq_self (fun y => f y * fderiv ℝ k (x - y) (basisVec i)) volume x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [sub_sub_cancel]
    change fderiv ℝ k t (basisVec i) * f (x - t) = _
    ring
  rw [h1]
  -- the weak gradient identity with the test function `y ↦ k (x - y)`
  let ψ : Vec d → ℝ := fun y => k (x - y)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hk.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hkc.comp_homeomorph (Homeomorph.subLeft x)
  have hψd (y : Vec d) : fderiv ℝ ψ y (basisVec i) = -fderiv ℝ k (x - y) (basisVec i) := by
    have hkd : HasFDerivAt k (fderiv ℝ k (x - y)) (x - y) :=
      (hk1.differentiable one_ne_zero (x - y)).hasFDerivAt
    have hs : HasFDerivAt (fun y : Vec d => x - y) (-ContinuousLinearMap.id ℝ (Vec d)) y :=
      (hasFDerivAt_id y).const_sub x
    have hc : HasFDerivAt ψ ((fderiv ℝ k (x - y)).comp
        (-ContinuousLinearMap.id ℝ (Vec d))) y := hkd.comp y hs
    rw [hc.fderiv, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id]
    rfl
  have hw := hD i ψ hψ hψc (subset_univ _)
  simp only [Measure.restrict_univ, hψd, mul_neg, integral_neg, neg_inj] at hw
  rw [hw]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)

/-- **The `C¹` representative.** Let `U` be open with every exterior point a limit of the
interior of the complement, `Ψ ∈ H¹₀(U)`, and `∇Ψ = G` a.e. on `U` with `G` continuous on `U`
and `|G| ≤ K` there.  Then `Ψ` agrees a.e. on `U` with a function `g` which is `K`-Lipschitz for
the Euclidean distance on `ℝ^d`, vanishes off `U`, and has the derivative `v ↦ G(x) · v` at
every `x ∈ U`. -/
theorem exists_cmpC1Representative {U : Set (Vec d)} (hU : IsOpen U)
    (hUext : Uᶜ ⊆ closure (closure U)ᶜ) (Ψ : H10Function U) {G : Vec d → Vec d}
    (hG : ContinuousOn G U) (hΨG : ∀ᵐ x ∂volume.restrict U, Ψ.grad x = G x) {K : ℝ}
    (hK : 0 ≤ K) (hGK : ∀ x ∈ U, vecEuclideanNorm (G x) ≤ K) :
    ∃ g : Vec d → ℝ, EucLip K g ∧ (∀ x ∉ U, g x = 0) ∧
      g =ᵐ[volume.restrict U] Ψ.toFun ∧
      ∀ x ∈ U, DifferentiableAt ℝ g x ∧ ∀ v, fderiv ℝ g x v = vecDot (G x) v := by
  classical
  let e := Ψ.zeroExtend isOpen_univ hU (subset_univ _)
  let f : Vec d → ℝ := U.indicator Ψ.toFun
  let D : Vec d → Vec d := U.indicator G
  have hef : e.toH1Function.toFun = f := rfl
  have heg : e.toH1Function.grad = U.indicator Ψ.grad := rfl
  have hfL : MemLp f 2 volume := by
    have h : MemLp f 2 (volume.restrict univ) := e.toH1Function.memL2
    rwa [Measure.restrict_univ] at h
  have hfi : LocallyIntegrable f volume := hfL.locallyIntegrable one_le_two
  have hDae : U.indicator Ψ.grad =ᵐ[volume] D := by
    have h := (ae_restrict_iff' hU.measurableSet).mp hΨG
    filter_upwards [h] with x hx
    by_cases hxU : x ∈ U
    · simp only [D, indicator_of_mem hxU, hx hxU]
    · simp only [D, indicator_of_notMem hxU]
  have hweak : HasWeakGradientOn univ f D := by
    intro i
    have h := e.toH1Function.hasWeakGradient i
    rw [hef, heg] at h
    intro φ hφ hφc hφU
    rw [h φ hφ hφc hφU]
    refine congrArg Neg.neg (integral_congr_ae ?_)
    simp only [Measure.restrict_univ]
    filter_upwards [hDae] with x hx
    rw [hx]
  have hDK (y : Vec d) : vecEuclideanNorm (D y) ≤ K := by
    by_cases hy : y ∈ U
    · simp only [D, indicator_of_mem hy]
      exact hGK y hy
    · simp only [D, indicator_of_notMem hy]
      rw [(vecEuclideanNorm_eq_zero_iff).mpr rfl]
      exact hK
  have hDm (i : Fin d) : AEStronglyMeasurable (fun y => D y i) volume := by
    have h : AEStronglyMeasurable (U.indicator fun y => G y i) volume :=
      (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr
        (((continuous_apply i).comp_continuousOn hG).aestronglyMeasurable hU.measurableSet)
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ U
    · simp only [D, indicator_of_mem hy]
    · simp only [D, indicator_of_notMem hy, Pi.zero_apply]
  have hDb (i : Fin d) (y : Vec d) : ‖D y i‖ ≤ K := by
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_vecEuclideanNorm _ _).trans (hDK y)
  have hDi (i : Fin d) : LocallyIntegrable (fun y => D y i) volume :=
    (memLp_top_of_bound (hDm i) K
      (Filter.Eventually.of_forall (hDb i))).locallyIntegrable le_top
  -- the mollifiers
  let φ (n : ℕ) : ContDiffBump (0 : Vec d) :=
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [this]⟩
  have hφout : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hφratio : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn := by
    refine Filter.Eventually.of_forall fun n => le_of_eq ?_
    change 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1)))
    field_simp
  let g' (n : ℕ) : Vec d → ℝ :=
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hg'd (n : ℕ) : Differentiable ℝ (g' n) :=
    ((φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((φ n).contDiff_normed (n := (1 : ℕ∞))) hfi).differentiable
        (by simp)
  have hkint (n : ℕ) (x : Vec d) : Integrable (fun y => (φ n).normed volume (x - y)) volume :=
    (φ n).integrable_normed.comp_sub_left x
  have hkone (n : ℕ) (x : Vec d) : ∫ y, (φ n).normed volume (x - y) = 1 := by
    rw [integral_sub_left_eq_self ((φ n).normed volume) volume x, (φ n).integral_normed]
  have hkD (n : ℕ) (x : Vec d) (i : Fin d) :
      Integrable (fun y => (φ n).normed volume (x - y) * D y i) volume :=
    (hkint n x).mul_bdd (hDm i) (Filter.Eventually.of_forall (hDb i))
  have hder (n : ℕ) (x v : Vec d) :
      fderiv ℝ (g' n) x v = ∫ y, (φ n).normed volume (x - y) * vecDot (D y) v := by
    have hbasis : v = ∑ i, v i • (basisVec i : Vec d) := by
      funext j
      simp [basisVec, Finset.sum_apply, Pi.single_apply]
    have hi (i : Fin d) : fderiv ℝ (g' n) x (basisVec i) =
        ∫ y, (φ n).normed volume (x - y) * D y i :=
      cmp_fderiv_mollify hfi hweak (φ n).contDiff_normed (φ n).hasCompactSupport_normed x i
    conv_lhs => rw [hbasis]
    rw [map_sum]
    simp only [map_smul, hi, smul_eq_mul]
    simp only [vecDot, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => by
      simpa only [mul_assoc] using (hkD n x i).mul_const (v i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have hderb (n : ℕ) (x v : Vec d) :
      |fderiv ℝ (g' n) x v| ≤ K * vecEuclideanNorm v := by
    rw [hder, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hkint n x).mul_const (K * vecEuclideanNorm v))
      (Filter.Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((φ n).nonneg_normed _)]
      exact mul_le_mul_of_nonneg_left ((abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (hDK y) (vecEuclideanNorm_nonneg _)))
        ((φ n).nonneg_normed _)
    · rw [integral_mul_const, hkone, one_mul]
  have hlip (n : ℕ) : EucLip K (g' n) := by
    intro a b
    have hline (t : ℝ) : HasDerivAt (fun t : ℝ => g' n (b + t • (a - b)))
        (fderiv ℝ (g' n) (b + t • (a - b)) (a - b)) t := by
      have hγ : HasDerivAt (fun t : ℝ => b + t • (a - b)) (a - b) t := by
        simpa using ((hasDerivAt_id t).smul_const (a - b)).const_add b
      exact (hg'd n _).hasFDerivAt.comp_hasDerivAt t hγ
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t : ℝ => g' n (b + t • (a - b)))
      (f' := fun t => fderiv ℝ (g' n) (b + t • (a - b)) (a - b))
      (C := K * vecEuclideanNorm (a - b))
      (fun t _ => (hline t).hasDerivWithinAt)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hderb n _ _)
    simp only [one_smul, zero_smul, add_zero, add_sub_cancel, Real.norm_eq_abs] at h
    exact h
  -- almost everywhere convergence, and convergence everywhere by equi-Lipschitz continuity
  have hae : ∀ᵐ x ∂volume, Tendsto (fun n => g' n x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hφout hφratio hfi
  have hdense : Dense {x | Tendsto (fun n => g' n x) atTop (𝓝 (f x))} :=
    Measure.dense_of_ae hae
  have hcauchy (x : Vec d) : CauchySeq fun n => g' n x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hs : 0 < Real.sqrt d + 1 := by positivity
    have hδ : 0 < ε / (4 * (K + 1) * (Real.sqrt d + 1)) := by positivity
    obtain ⟨a, ha, haA⟩ := hdense.exists_dist_lt x hδ
    have hcau : CauchySeq fun n => g' n a := ha.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcau (ε / 4) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hxa : K * vecEuclideanNorm (x - a) ≤ ε / 4 := by
      have h1 : vecEuclideanNorm (x - a) ≤
          (Real.sqrt d + 1) * (ε / (4 * (K + 1) * (Real.sqrt d + 1))) := by
        refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans ?_
        rw [← dist_eq_norm]
        exact mul_le_mul (le_add_of_nonneg_right zero_le_one) haA.le dist_nonneg hs.le
      have h2 : (Real.sqrt d + 1) * (ε / (4 * (K + 1) * (Real.sqrt d + 1))) =
          ε / (4 * (K + 1)) := by field_simp
      refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (h1.trans_eq h2)
        (vecEuclideanNorm_nonneg _) (by positivity : (0 : ℝ) ≤ K + 1)).trans_eq ?_
      field_simp
    have hm1 := (hlip m x a).trans hxa
    have hn1 : |g' n a - g' n x| ≤ ε / 4 := by
      refine (hlip n a x).trans ?_
      rwa [vecEuclideanNorm_sub_comm]
    have hmn := hN m hm n hn
    rw [Real.dist_eq] at hmn ⊢
    have htri : |g' m x - g' n x| ≤ |g' m x - g' m a| + |g' m a - g' n a| +
        |g' n a - g' n x| := by
      have h1 := abs_sub_le (g' m x) (g' m a) (g' n x)
      have h2 := abs_sub_le (g' m a) (g' n a) (g' n x)
      linarith only [h1, h2]
    linarith only [htri, hm1, hn1, hmn, hε]
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  have hglip : EucLip K g := fun a b =>
    le_of_tendsto' ((hg a).sub (hg b)).abs fun n => hlip n a b
  have hgf : g =ᵐ[volume] f := by
    filter_upwards [hae] with x hx
    exact tendsto_nhds_unique (hg x) hx
  have hgc : Continuous g := hglip.continuous hK
  have hg0 : ∀ x ∉ U, g x = 0 := by
    have hW : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
    have heq : EqOn g (fun _ => (0 : ℝ)) (closure U)ᶜ := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hW hgc.continuousOn
        continuousOn_const
      refine (ae_restrict_iff' hW.measurableSet).mpr ?_
      filter_upwards [hgf] with x hx hxW
      rw [hx]
      exact indicator_of_notMem (fun h => hxW (subset_closure h)) _
    have hcl : closure (closure U)ᶜ ⊆ {x | g x = 0} :=
      closure_minimal (fun x hx => heq hx) (isClosed_eq hgc continuous_const)
    exact fun x hx => hcl (hUext hx)
  refine ⟨g, hglip, hg0, ?_, fun x hx => ?_⟩
  · refine (ae_restrict_iff' hU.measurableSet).mpr ?_
    filter_upwards [hgf] with y hy hyU
    rw [hy]
    exact indicator_of_mem hyU _
  -- the derivative: the mollified derivatives converge uniformly near `x`
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let L (w : Vec d) : Vec d →L[ℝ] ℝ := ∑ i, w i • ContinuousLinearMap.proj (R := ℝ) i
  have hL (w v : Vec d) : L w v = vecDot w v := by
    simp [L, vecDot]
  let dn (n : ℕ) (z : Vec d) : Vec d := fun i => ∫ y, (φ n).normed volume (z - y) * D y i
  have hfd (n : ℕ) (z : Vec d) : fderiv ℝ (g' n) z = L (dn n z) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hder, hL]
    simp only [vecDot, Finset.mul_sum, dn]
    rw [integral_finsetSum _ fun i _ => by
      simpa only [mul_assoc] using (hkD n z i).mul_const (v i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have hhalf : 0 < r / 2 := by positivity
  have huc : UniformContinuousOn G (Metric.closedBall x r) :=
    (isCompact_closedBall x r).uniformContinuousOn_of_continuous (hG.mono hball)
  have hunif (i : Fin d) : TendstoUniformlyOn (fun n z => dn n z i) (fun z => G z i) atTop
      (Metric.ball x (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, huδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
    have hev : ∀ᶠ n in atTop, (φ n).rOut < min δ (r / 2) :=
      hφout.eventually (gt_mem_nhds (lt_min hδ hhalf))
    filter_upwards [hev] with n hn z hz
    have hzr : z ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall]
      exact (Metric.mem_ball.mp hz).le.trans (by linarith only [hr])
    have hzU : z ∈ U := hball hzr
    have hnear : ∀ y ∈ Metric.ball z (φ n).rOut, dist (D y i) (D z i) ≤ ε / 2 := by
      intro y hy
      have hyz : dist y z < min δ (r / 2) := (Metric.mem_ball.mp hy).trans hn
      have hyr : y ∈ Metric.closedBall x r := by
        rw [Metric.mem_closedBall]
        have h1 := dist_triangle y z x
        have h2 := Metric.mem_ball.mp hz
        have h3 := hyz.trans_le (min_le_right _ _)
        linarith only [h1, h2, h3]
      have hyU : y ∈ U := hball hyr
      have h := huδ y hyr z hzr (hyz.trans_le (min_le_left _ _))
      simp only [D, indicator_of_mem hyU, indicator_of_mem hzU]
      exact (dist_le_pi_dist (G y) (G z) i).trans h.le
    have hmain := (φ n).dist_normed_convolution_le (μ := volume) (g := fun y => D y i)
      (x₀ := z) (ε := ε / 2) (hDm i) hnear
    have hconv : ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun y => D y i) z = dn n z i := cmp_lsmul_conv _ _ z
    rw [hconv] at hmain
    have hDz : D z i = G z i := by simp only [D, indicator_of_mem hzU]
    rw [hDz, dist_comm] at hmain
    exact hmain.trans_lt (by linarith only [hε])
  have hunifL : TendstoUniformlyOn (fun n z => L (dn n z)) (fun z => L (G z)) atTop
      (Metric.ball x (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hd1 : (0 : ℝ) < d + 1 := by positivity
    have hall : ∀ᶠ n in atTop, ∀ i : Fin d, ∀ z ∈ Metric.ball x (r / 2),
        dist (G z i) (dn n z i) < ε / (d + 1) :=
      eventually_all.mpr fun i =>
        Metric.tendstoUniformlyOn_iff.mp (hunif i) _ (div_pos hε hd1)
    filter_upwards [hall] with n hn z hz
    rw [dist_eq_norm]
    have hnorm : ‖L (G z) - L (dn n z)‖ ≤ (d : ℝ) * (ε / (d + 1)) := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (Nat.cast_nonneg d) (div_pos hε hd1).le) fun v => ?_
      rw [sub_apply, hL, hL, Real.norm_eq_abs]
      have hsum : vecDot (G z) v - vecDot (dn n z) v = ∑ i, (G z i - dn n z i) * v i := by
        simp only [vecDot, sub_mul, Finset.sum_sub_distrib]
      rw [hsum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (ε / (d + 1) * ‖v‖) fun i _ => ?_).trans_eq ?_
      · rw [abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (div_pos hε hd1).le
        · rw [← Real.dist_eq]
          exact (hn i z hz).le
        · rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm v i
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    refine hnorm.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hd1]
    linarith only [hε]
  have hgg : ∀ n, g' n = (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g :=
    fun n => convolution_congr _ EventuallyEq.rfl hgf.symm
  have hfinal : HasFDerivAt g (L (G x)) x :=
    hasFDerivAt_of_tendstoUniformlyOn (f := g') (f' := fun n z => L (dn n z))
      (g' := fun z => L (G z)) Metric.isOpen_ball hunifL
      (fun n z _ => hfd n z ▸ (hg'd n z).hasFDerivAt) (fun z _ => hg z)
      (Metric.mem_ball_self hhalf)
  exact ⟨hfinal.differentiableAt, fun v => by rw [hfinal.fderiv, hL]⟩

end IsotropicDrift.UpdateCompetitor
