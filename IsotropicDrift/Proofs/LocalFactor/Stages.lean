/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Frozen.Defs.StructureBounds
public import IsotropicDrift.Proofs.LocalFactor.Ball
import IsotropicDrift.Proofs.LocalFactor.Coefficient
import IsotropicDrift.Proofs.LocalFactor.Caccioppoli
import IsotropicDrift.Foundations.Gauge.Skew
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.Truncation.WeightedNorm
import IsotropicDrift.Foundations.DriftLimit.CubeNorm
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The equation of the invariant density (Section 15)

If the stage densities `ρ_n` converge uniformly near `B_z` and the residuals
`aᵗ∇ρ_n + ρ_n b - ∇·h_n` tend to zero in `L²` there, the limit is a weak solution of
`∇·(aᵗ∇ρ + ρ b) = 0` in `B_z`. The residual bound of `t.structure`(ii) with `B_* = ∅` gives this
decay.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.LocalFactor

open Foundations Foundations.RoughDrift

variable {d : ℕ}

/-- The column divergence of a skew field has no weak flux through `H¹₀` gradients. -/
private theorem integral_columnDiv_h10 {V : Set (Vec d)} (hV : IsOpen V)
    {H : Vec d → Mat d} {D : Fin d → Fin d → Vec d → Vec d}
    (hD : ∀ i j, HasWeakGradientOn V (fun x => H x i j) (D i j))
    (hskew : ∀ x, ∀ i j, H x i j = -H x j i)
    (hD2 : ∀ i j, MemL2On V (fun x => D i j x i))
    (φ : H10Function V) :
    ∫ x in V, vecDot (fun j => ∑ i, D i j x i) (φ.grad x) = 0 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let G : Vec d → Vec d := fun x j => ∑ i, D i j x i
  have hG : MemVectorL2On V G := fun j => memLp_finsetSum _ fun i _ => hD2 i j
  let ψ (n : ℕ) : WeakTestFunction V :=
    { toFun := φ.approx n
      contDiff := φ.approx_smooth n
      hasCompactSupport := φ.approx_hasCompactSupport n
      tsupport_subset := φ.approx_support_subset n }
  have h0 (n : ℕ) : ∫ x in V, ∑ j, G x j * (ψ n).partialDeriv j x = 0 :=
    integral_columnDivergence_dot_grad_eq_zero hV hD
      (Eventually.of_forall fun x => hskew x)
      (fun i j => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hD2 i j).locallyIntegrable (by norm_num))) (ψ n)
  have hψ (n : ℕ) (j : Fin d) :
      MemLp ((ψ n).partialDeriv j) 2 (volume.restrict V) :=
    (ψ n).memLp_partialDeriv j 2
  have hlim (j : Fin d) : Tendsto (fun n => ∫ x in V, G x j * (ψ n).partialDeriv j x) atTop
      (𝓝 (∫ x in V, G x j * φ.grad x j)) := by
    have hφ : MemLp (fun x => φ.grad x j) 2 (volume.restrict V) := φ.gradMemL2 j
    have hconv : Tendsto (fun n => (hψ n j).toLp ((ψ n).partialDeriv j)) atTop
        (𝓝 (hφ.toLp (fun x => φ.grad x j))) := by
      refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (ψ n).partialDeriv j)
        (fun n => hψ n j) _ hφ).mpr ?_
      exact φ.tendsto_approx_grad j
    have h := ((innerSL ℝ ((hG j).toLp (fun x => G x j))).continuous.tendsto _).comp hconv
    have he {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict V)) :
        innerSL ℝ ((hG j).toLp (fun x => G x j)) (hf.toLp f) = ∫ x in V, G x j * f x := by
      rw [innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hG j).coeFn_toLp, hf.coeFn_toLp] with x hx hy
      rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [he hφ] at h
    exact h.congr fun n => he (hψ n j)
  have hsum : Tendsto (fun n => ∫ x in V, ∑ j, G x j * (ψ n).partialDeriv j x) atTop
      (𝓝 (∫ x in V, ∑ j, G x j * φ.grad x j)) := by
    rw [integral_finsetSum _ fun j _ => (show Integrable (fun x => G x j * φ.grad x j)
      (volume.restrict V) from (hG j).integrable_mul (φ.gradMemL2 j))]
    have h (n : ℕ) : ∫ x in V, ∑ j, G x j * (ψ n).partialDeriv j x =
        ∑ j, ∫ x in V, G x j * (ψ n).partialDeriv j x :=
      integral_finsetSum _ fun j _ => (hG j).integrable_mul (hψ n j)
    simp only [h]
    exact tendsto_finsetSum _ fun j _ => hlim j
  exact tendsto_nhds_unique hsum (by simp only [h0]; exact tendsto_const_nhds)

/-- **The limit equation**: stage fields with uniformly convergent densities and residuals
tending to zero in `L²` near `B_z` give a weak solution `ρ` of `∇·(aᵗ∇ρ + ρ b) = 0` in `B_z`. -/
theorem localFactor_equation_of_stages (hd : 3 ≤ d) (z : Vec d) {a : CoeffField d}
    {b : Vec d → Vec d} {c : ℝ} (hc : c ≤ 1 / 2)
    (ha : AEStronglyMeasurable a (volume.restrict (eBall z (2 * Real.sqrt d))))
    (hnear : ∀ᵐ x ∂volume.restrict (eBall z (2 * Real.sqrt d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x - 1) ξ) ≤ c * vecEuclideanNorm ξ)
    (hb : ∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ)
      (volume.restrict (eBall z (2 * Real.sqrt d))))
    (ρ : ℕ → Vec d → ℝ) (Dρ : ℕ → Vec d → Vec d) (h : ℕ → Vec d → Mat d)
    (Dh : ℕ → Fin d → Fin d → Vec d → Vec d)
    (hρc : ∀ n, Continuous (ρ n))
    (hρw : ∀ n, HasWeakGradientOn univ (ρ n) (Dρ n))
    (hhw : ∀ n i j, HasWeakGradientOn univ (fun x => h n x i j) (Dh n i j))
    (hLp : ∀ n, ∀ s : Set (Vec d), Bornology.IsBounded s →
      (∀ i, MemLp (fun x => Dρ n x i) (2 * d : ℕ) (volume.restrict s)) ∧
        ∀ i j k, MemLp (fun x => Dh n i j x k) (2 * d : ℕ) (volume.restrict s))
    (hskew : ∀ n x, (h n x).transpose = -h n x)
    (ρlim : Vec d → ℝ) (hρlim : Continuous ρlim)
    (huni : TendstoUniformlyOn ρ ρlim atTop (eBall z (2 * Real.sqrt d)))
    (herr : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm
        (gaugedDrift a b (ρ n) (Dρ n) (Dh n) x)) 2
      (volume.restrict (eBall z (2 * Real.sqrt d)))) atTop (𝓝 0)) :
    ∃ v : H1Function (eBall z (Real.sqrt d)), v.toFun = ρlim ∧
      IsWeakAdjointSol a b (eBall z (Real.sqrt d)) v := by
  have hr := localFactor_radius_pos hd
  have hr2 : (0 : ℝ) < 2 * Real.sqrt d := mul_pos two_pos hr
  have hUo : IsOpen (eBall z (2 * Real.sqrt d)) := localFactor_isOpen_eBall z hr2
  have hUb : Bornology.IsBounded (eBall z (2 * Real.sqrt d)) :=
    localFactor_isBounded_eBall z hr2
  have hBo : IsOpen (eBall z (Real.sqrt d)) := localFactor_isOpen_eBall z hr
  have hBB : eBall z (Real.sqrt d) ⊆ eBall z (2 * Real.sqrt d) :=
    localFactor_eBall_mono z (by linarith only [hr])
  have : IsFiniteMeasure (volumeOn (eBall z (2 * Real.sqrt d))) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hp : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hac := localFactor_isBoundedCoercive hc ha hnear
  have hbm : MemDriftLpOn (eBall z (2 * Real.sqrt d)) b := memDriftLpOn_of_components hb
  have hb2 : MemLp (fun x => vecEuclideanNorm (b x)) 2
      (volume.restrict (eBall z (2 * Real.sqrt d))) := by
    refine hbm.2.mono_exponent ?_
    rw [driftExponent, ← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith only [this]
  -- continuous functions are bounded on the doubled ball
  have hcont {f : Vec d → ℝ} (hf : Continuous f) :
      MemLp f ∞ (volume.restrict (eBall z (2 * Real.sqrt d))) := by
    obtain ⟨C, hC⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    exact memLp_top_of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem hUo.measurableSet).mono fun x hx => hC x (subset_closure hx))
  have hDρ2 (n : ℕ) : MemVectorL2On (eBall z (2 * Real.sqrt d)) (Dρ n) := fun i =>
    (((hLp n _ hUb).1 i).mono_exponent hp)
  have hρ2 (n : ℕ) : MemLp (ρ n) 2 (volume.restrict (eBall z (2 * Real.sqrt d))) :=
    (hcont (hρc n)).mono_exponent le_top
  let u : ℕ → H1Function (eBall z (2 * Real.sqrt d)) := fun n =>
    { toFun := ρ n
      grad := Dρ n
      memL2 := hρ2 n
      gradMemL2 := hDρ2 n
      hasWeakGradient := (hρw n).restrict hUo (subset_univ _) }
  let G : ℕ → Vec d → Vec d := fun n x j => ∑ i, Dh n i j x i
  have hG (n : ℕ) : MemVectorL2On (eBall z (2 * Real.sqrt d)) (G n) := fun j =>
    memLp_finsetSum _ fun i _ => ((hLp n _ hUb).2 i j i).mono_exponent hp
  have hflux (n : ℕ) : MemVectorL2On (eBall z (2 * Real.sqrt d))
      (fun x => matVecMul (a x).transpose (Dρ n x)) :=
    memVectorL2On_matVecMul_transpose hac (hDρ2 n)
  let F : ℕ → Vec d → Vec d := fun n x => matVecMul (a x).transpose (Dρ n x) - G n x
  have hF (n : ℕ) : MemVectorL2On (eBall z (2 * Real.sqrt d)) (F n) := fun i =>
    (hflux n i).sub (hG n i)
  let F₀ : Vec d → Vec d := fun x => -(ρlim x • b x)
  have hbρ {f : Vec d → ℝ} (hf : Continuous f) (i : Fin d) :
      MemLp (fun x => f x * b x i) 2 (volume.restrict (eBall z (2 * Real.sqrt d))) := by
    refine (((hb i).mono_exponent hp).mul (r := 2) (hcont hf)).ae_eq
      (Eventually.of_forall fun x => ?_)
    exact mul_comm _ _
  have hF₀ : MemVectorL2On (eBall z (2 * Real.sqrt d)) F₀ := fun i => (hbρ hρlim i).neg
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∀ᵐ x ∂volume.restrict (eBall z (2 * Real.sqrt d)), |ρ n x - ρlim x| ≤ ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni ε hε] with n hn
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    have h := hn x hx
    rw [dist_comm, Real.dist_eq] at h
    exact h.le
  -- a small factor times a fixed finite norm tends to zero
  have hvanish {f : ℕ → Vec d → ℝ} {g : Vec d → ℝ}
      (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (eBall z (2 * Real.sqrt d))))
      (hg : MemLp g 2 (volume.restrict (eBall z (2 * Real.sqrt d))))
      (hfg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ᵐ x ∂volume.restrict (eBall z (2 * Real.sqrt d)), ‖f n x‖ ≤ ε * ‖g x‖) :
      Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict (eBall z (2 * Real.sqrt d))))
        atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    have h : Tendsto (fun ε : ℝ => ENNReal.ofReal ε *
        eLpNorm g 2 (volume.restrict (eBall z (2 * Real.sqrt d)))) (𝓝 0) (𝓝 0) := by
      have h := ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
        (Or.inr hg.eLpNorm_ne_top)
      simpa only [ENNReal.ofReal_zero, zero_mul, id] using h
    have h' := (h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
      (gt_mem_nhds hδ)
    obtain ⟨ε, hεδ, hε⟩ := (h'.and self_mem_nhdsWithin).exists
    filter_upwards [hfg ε hε] with n hn
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf n) hn 2).trans hεδ.le
  have hulim : Tendsto (fun n => eLpNorm (fun x => u n x - ρlim x) 2
      (volume.restrict (eBall z (2 * Real.sqrt d)))) atTop (𝓝 0) := by
    refine hvanish (g := fun _ => 1)
      (fun n => ((hρc n).sub hρlim).aestronglyMeasurable) (memLp_const 1) fun ε hε => ?_
    filter_upwards [hsmall ε hε] with n hn
    filter_upwards [hn] with x hx
    rw [norm_one, mul_one, Real.norm_eq_abs]
    exact hx
  -- the forcing
  have hFlim : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (F n x - F₀ x)) 2
      (volume.restrict (eBall z (2 * Real.sqrt d)))) atTop (𝓝 0) := by
    have hrest : Tendsto (fun n => eLpNorm
        (fun x => |ρ n x - ρlim x| * vecEuclideanNorm (b x)) 2
        (volume.restrict (eBall z (2 * Real.sqrt d)))) atTop (𝓝 0) := by
      refine hvanish (g := fun x => vecEuclideanNorm (b x)) (fun n => ?_) hb2 fun ε hε => ?_
      · exact ((hρc n).sub hρlim).aestronglyMeasurable.norm.mul hb2.aestronglyMeasurable
      filter_upwards [hsmall ε hε] with n hn
      filter_upwards [hn] with x hx
      rw [norm_mul, Real.norm_eq_abs, abs_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hsum := herr.add hrest
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) fun n => ?_
    have hdec (x : Vec d) : F n x - F₀ x =
        gaugedDrift a b (ρ n) (Dρ n) (Dh n) x + (-(ρ n x - ρlim x)) • b x := by
      funext j
      simp only [F, F₀, G, gaugedDrift, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have he : MemLp (fun x => vecEuclideanNorm (gaugedDrift a b (ρ n) (Dρ n) (Dh n) x)) 2
        (volume.restrict (eBall z (2 * Real.sqrt d))) := by
      have h : MemVectorL2On (eBall z (2 * Real.sqrt d))
          (gaugedDrift a b (ρ n) (Dρ n) (Dh n)) := fun j =>
        ((hflux n j).add (hbρ (hρc n) j)).sub (hG n j)
      exact h.memLp_vecEuclideanNorm
    have hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (F n x - F₀ x))
        (volume.restrict (eBall z (2 * Real.sqrt d))) := by
      have h : MemVectorL2On (eBall z (2 * Real.sqrt d)) (fun x => F n x - F₀ x) :=
        fun i => (hF n i).sub (hF₀ i)
      exact h.memLp_vecEuclideanNorm.aestronglyMeasurable
    refine le_trans (eLpNorm_mono_real hm (g := fun x =>
      vecEuclideanNorm (gaugedDrift a b (ρ n) (Dρ n) (Dh n) x) +
        |ρ n x - ρlim x| * vecEuclideanNorm (b x)) fun x => ?_)
      (eLpNorm_add_le (by norm_num))
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), hdec]
    refine (vecEuclideanNorm_add_le _ _).trans_eq ?_
    rw [vecEuclideanNorm_smul, abs_neg]
  -- the stage equations on any open subset
  have hstage (n : ℕ) (V : Set (Vec d)) (hV : IsOpen V) (hVU : V ⊆ eBall z (2 * Real.sqrt d))
      (φ : H10Function V) :
      ∫ x in V, vecDot (matVecMul (a x).transpose ((u n).grad x)) (φ.grad x) =
        ∫ x in V, vecDot (F n x) (φ.grad x) := by
    have hμ := Measure.restrict_mono_set volume hVU
    have hfluxV : MemVectorL2On V (fun x => matVecMul (a x).transpose (Dρ n x)) :=
      fun i => (hflux n i).mono_measure hμ
    have hGV : MemVectorL2On V (G n) := fun i => (hG n i).mono_measure hμ
    have h0 := integral_columnDiv_h10 hV (H := h n) (D := Dh n)
      (fun i j => (hhw n i j).restrict hV (subset_univ _))
      (fun x i j => by
        have := congrFun (congrFun (hskew n x) j) i
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using this)
      (fun i j => (((hLp n _ hUb).2 i j i).mono_exponent hp).mono_measure hμ) φ
    have hsplit : (fun x => vecDot (F n x) (φ.grad x)) =
        fun x => vecDot (matVecMul (a x).transpose (Dρ n x)) (φ.grad x) -
          vecDot (G n x) (φ.grad x) := by
      funext x
      simp only [F, vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have h1 : Integrable (fun x => vecDot (matVecMul (a x).transpose (Dρ n x)) (φ.grad x))
        (volume.restrict V) := integrableOn_vecDot_of_memVectorL2On hfluxV φ.gradMemL2
    have h2 : Integrable (fun x => vecDot (G n x) (φ.grad x)) (volume.restrict V) :=
      integrableOn_vecDot_of_memVectorL2On hGV φ.gradMemL2
    rw [hsplit, integral_sub h1 h2]
    change _ = _ - ∫ x in V, vecDot (fun j => ∑ i, Dh n i j x i) (φ.grad x)
    rw [h0, sub_zero]
  obtain ⟨v, hv, hveq⟩ := localFactor_limit_equation hd z hc ha hnear u F F₀ ρlim hF hF₀
    ((hcont hρlim).mono_exponent le_top) hFlim hulim
    (fun n => hstage n _ hUo Subset.rfl) (fun n => hstage n _ hBo hBB)
  refine ⟨v, hv, fun φ => ?_⟩
  obtain ⟨hint, heq⟩ := hveq φ
  have hF₀B : MemVectorL2On (eBall z (Real.sqrt d)) F₀ := fun i =>
    (hF₀ i).mono_measure (Measure.restrict_mono_set volume hBB)
  have hneg : (fun x => vecDot (b x) (φ.grad x) * v x) =
      fun x => -vecDot (F₀ x) (φ.grad x) := by
    funext x
    rw [show v x = ρlim x from congrFun hv x]
    simp only [F₀, vecDot, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib, neg_neg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hF₀int : Integrable (fun x => vecDot (F₀ x) (φ.grad x))
      (volume.restrict (eBall z (Real.sqrt d))) :=
    integrableOn_vecDot_of_memVectorL2On hF₀B φ.gradMemL2
  refine ⟨hint, ?_, ?_⟩
  · rw [hneg]
    exact hF₀int.neg
  · rw [hneg, heq, integral_neg, add_neg_cancel]

/-- A flux is controlled by its dual weighted magnitude through the gauged coefficient
`ρ a - h` with `h` skew. -/
private theorem vecEuclideanNorm_le_fluxMagnitude {A H : Mat d} {r : ℝ} (hr : 0 < r)
    (hbound : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul A ξ) ≤ 2 * vecEuclideanNorm ξ)
    (hcoer : ∀ ξ : Vec d, 1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul A ξ))
    (hskew : H.transpose = -H) (e : Vec d) :
    vecEuclideanNorm e ≤ Real.sqrt (2 * r) *
      Truncation.fluxMagnitude (r • A - H) e := by
  have hH (v : Vec d) : vecDot v (matVecMul H v) = 0 := by
    have h : v ⬝ᵥ H.mulVec v = -(v ⬝ᵥ H.mulVec v) := by
      calc v ⬝ᵥ H.mulVec v = v ⬝ᵥ H.transpose.mulVec v :=
            (Matrix.dotProduct_transpose_mulVec H v v).symm
        _ = -(v ⬝ᵥ H.mulVec v) := by rw [hskew, Matrix.neg_mulVec, dotProduct_neg]
    change v ⬝ᵥ H.mulVec v = 0
    linarith only [h]
  have hform (v : Vec d) :
      vecDot v (matVecMul (symmPart (r • A - H)) v) = r * vecDot v (matVecMul A v) := by
    rw [Truncation.vecDot_matVecMul_symmPart]
    change v ⬝ᵥ (r • A - H).mulVec v = r * (v ⬝ᵥ A.mulVec v)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h0 : v ⬝ᵥ H.mulVec v = 0 := hH v
    rw [h0, sub_zero]
  have hpos : (symmPart (r • A - H)).PosDef := by
    refine Truncation.symmPart_posDef (c := r / 2) (half_pos hr) fun v => ?_
    rw [hform]
    have h := mul_le_mul_of_nonneg_left (hcoer v) hr.le
    linarith only [h]
  have hmag : Truncation.formMagnitude (symmPart (r • A - H)) e ≤
      Real.sqrt (2 * r) * vecEuclideanNorm e := by
    unfold Truncation.formMagnitude
    rw [vecEuclideanNorm, ← Real.sqrt_mul (mul_nonneg zero_le_two hr.le)]
    refine Real.sqrt_le_sqrt ?_
    rw [hform]
    have h : vecDot e (matVecMul A e) ≤ 2 * vecNormSq e := by
      refine (le_abs_self _).trans ((abs_vecDot_le_vecEuclideanNorm_mul _ _).trans ?_)
      rw [← vecEuclideanNorm_sq, pow_two]
      exact (mul_le_mul_of_nonneg_left (hbound e) (vecEuclideanNorm_nonneg _)).trans_eq
        (by ring)
    exact (mul_le_mul_of_nonneg_left h hr.le).trans_eq (by ring)
  have hcs := (le_abs_self _).trans (Truncation.abs_vecDot_le_formMagnitude hpos e e)
  have hflux : 0 ≤ Truncation.fluxMagnitude (r • A - H) e := Real.sqrt_nonneg _
  have hsq : vecEuclideanNorm e * vecEuclideanNorm e ≤
      (Real.sqrt (2 * r) * Truncation.fluxMagnitude (r • A - H) e) *
        vecEuclideanNorm e := by
    rw [← pow_two, vecEuclideanNorm_sq]
    refine hcs.trans ?_
    refine (mul_le_mul_of_nonneg_left hmag hflux).trans_eq ?_
    ring
  rcases (vecEuclideanNorm_nonneg e).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (Real.sqrt_nonneg _) hflux
  · exact le_of_mul_le_mul_right hsq h0

/-- **Decay of the residual** from the fourth bound of `t.structure`(ii) with `B_* = ∅`, along
scales `m_k → ∞` on which the stage densities stay bounded near `B_z`. -/
theorem localFactor_residual_tendsto (hd : 3 ≤ d) (z : Vec d) {K : DimensionalConstants d}
    {α : ℝ} (S : ScaleParameters K α) (C : ℝ) {a : CoeffField d} {b : Vec d → Vec d} {c : ℝ}
    (hc : c ≤ 1 / 2)
    (hnear : ∀ᵐ x ∂volume.restrict (eBall z (2 * Real.sqrt d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x - 1) ξ) ≤ c * vecEuclideanNorm ξ)
    (m N : ℕ → ℕ) (hm : Tendsto m atTop atTop) (σ : ℕ → ℝ) (ρ : ℕ → Vec d → ℝ)
    (Dρ : ℕ → Vec d → Vec d) (h : ℕ → Vec d → Mat d)
    (Dh : ℕ → Fin d → Fin d → Vec d → Vec d) (H : ℕ → Set (Label d))
    (hs : ∀ k, StructureBounds S C a b (N k) (σ k) (ρ k) (Dρ k) (h k) (Dh k) (H k) (m k) ∅)
    (hskew : ∀ k x, (h k x).transpose = -h k x)
    (R : ℝ) (hρ : ∀ᶠ k in atTop, ∀ x ∈ eBall z (2 * Real.sqrt d), 0 < ρ k x ∧ ρ k x ≤ R)
    (hmeas : ∀ k, AEStronglyMeasurable (fun x => vecEuclideanNorm
        (gaugedDrift a b (ρ k) (Dρ k) (Dh k) x))
      (volume.restrict (eBall z (2 * Real.sqrt d)))) :
    Tendsto (fun k => eLpNorm (fun x => vecEuclideanNorm
        (gaugedDrift a b (ρ k) (Dρ k) (Dh k) x)) 2
      (volume.restrict (eBall z (2 * Real.sqrt d)))) atTop (𝓝 0) := by
  have hr := localFactor_radius_pos hd
  have hr2 : (0 : ℝ) < 2 * Real.sqrt d := mul_pos two_pos hr
  have hUo : IsOpen (eBall z (2 * Real.sqrt d)) := localFactor_isOpen_eBall z hr2
  have hUb : Bornology.IsBounded (eBall z (2 * Real.sqrt d)) :=
    localFactor_isBounded_eBall z hr2
  have : IsFiniteMeasure (volumeOn (eBall z (2 * Real.sqrt d))) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hd₀ : 0 < d := by omega
  have hp : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hτ : 0 < K.tau α := K.tau_pos S.one_lt_alpha
  -- the decay factor
  have hdecay : Tendsto (fun k => ENNReal.ofReal
      (C * (3 : ℝ) ^ (-(K.tau α * m k / 5)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => K.tau α * (m k : ℝ) / 5) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop hτ).atTop_div_const
        (by norm_num)
    have h2 := (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_neg_atTop_atBot.comp h1)
    have h3 := ENNReal.tendsto_ofReal (h2.const_mul C)
    rwa [mul_zero, ENNReal.ofReal_zero] at h3
  let V : ℝ≥0∞ := (volume.restrict (eBall z (2 * Real.sqrt d))) univ ^
    (1 / (2 : ℝ≥0∞).toReal - 1 / ((2 * d : ℕ) : ℝ≥0∞).toReal)
  have hV : V ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rw [sub_nonneg, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
    exact one_div_le_one_div_of_le two_pos (by exact_mod_cast (show 2 ≤ 2 * d by omega))
  have hfinal : Tendsto (fun k => ENNReal.ofReal (Real.sqrt (2 * R)) * ENNReal.ofReal
      (C * (3 : ℝ) ^ (-(K.tau α * m k / 5))) * V) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hdecay
      (Or.inr (ENNReal.ofReal_ne_top (r := Real.sqrt (2 * R))))) (Or.inr hV)
    rwa [mul_zero, zero_mul] at h
  -- the balls lie in the large cubes
  have hcube : ∀ᶠ k in atTop, eBall z (2 * Real.sqrt d) ⊆ cube 0 ((3 : ℝ) ^ (m k)) := by
    obtain ⟨M, hM⟩ := hUb.exists_norm_le
    have h3 : Tendsto (fun k => (3 : ℝ) ^ (m k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).comp hm
    filter_upwards [h3.eventually_gt_atTop (2 * M)] with k hk y hy
    refine mem_univ_pi.mpr fun j => ?_
    have h := (norm_le_pi_norm y j).trans (hM y hy)
    rw [Real.norm_eq_abs, abs_le] at h
    simp only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo]
    exact ⟨by linarith only [h.1, hk], by linarith only [h.2, hk]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfinal
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hcube, hρ] with k hk hρk
  set e := gaugedDrift a b (ρ k) (Dρ k) (Dh k) with he
  set Φ : Vec d → ℝ := (triadicCube d (m k) \ ∅).indicator fun x =>
    Real.sqrt (vecDot (e x) (matVecMul (symmPart (gaugedCoeff a (ρ k) (h k) x))⁻¹ (e x)))
    with hΦ
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (m k) := by positivity
  have h31 : (1 : ℝ) ≤ (3 : ℝ) ^ (m k) := one_le_pow₀ (by norm_num)
  have hΦb : eLpNorm Φ (2 * d : ℕ) (volume.restrict (cube 0 ((3 : ℝ) ^ (m k)))) ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (-(K.tau α * m k / 5))) := by
    rw [DriftLimit.restrict_eLpNorm_cube_eq hd₀ 0 h3]
    refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (hs k).2.2.2
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt ((3 : ℝ) ^ (m k)) ≤ Real.sqrt (((3 : ℝ) ^ (m k)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left h3.le h31)
      _ = (3 : ℝ) ^ (m k) := Real.sqrt_sq h3.le
  have hpt : ∀ᵐ x ∂volume.restrict (eBall z (2 * Real.sqrt d)),
      ‖vecEuclideanNorm (e x)‖ ≤ Real.sqrt (2 * R) * ‖Φ x‖ := by
    filter_upwards [hnear, ae_restrict_mem hUo.measurableSet] with x hx hxU
    have hΦx : Φ x = Truncation.fluxMagnitude (gaugedCoeff a (ρ k) (h k) x) (e x) := by
      have hmem : x ∈ triadicCube d (m k) \ ∅ := ⟨hk hxU, notMem_empty x⟩
      rw [hΦ, indicator_of_mem hmem]
      rfl
    have hflux : 0 ≤ Truncation.fluxMagnitude (gaugedCoeff a (ρ k) (h k) x) (e x) :=
      Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), hΦx, Real.norm_of_nonneg hflux]
    refine (vecEuclideanNorm_le_fluxMagnitude (A := a x) (H := h k x) (hρk x hxU).1
      (fun ξ => (localFactor_matrix_bounds hc hx ξ).1)
      (fun ξ => (localFactor_matrix_bounds hc hx ξ).2) (hskew k x) (e x)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (hρk x hxU).2 zero_le_two)) hflux
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hmeas k) hpt ((2 * d : ℕ) : ℝ≥0∞)
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict (eBall z (2 * Real.sqrt d))) hp (hmeas k)
  refine h2.trans (mul_le_mul_left (h1.trans (mul_le_mul_right ?_ _)) _)
  exact le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hk)) hΦb

end IsotropicDrift.LocalFactor
