/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Measure.LpSpace
import PDEFoundation.Analysis.NativeLpInjectedDuality
import PDEFoundation.Sobolev.W1p.ZeroBoundary
import SobolevStatements.Sobolev

/-! # Divergence-form representation of a scalar source

For `d ≥ 3`, `p ≥ 2` and `1 / q = 1 / p + 1 / d`, every `h ∈ L^q(U)` on a set of finite
measure is a divergence: `∫ h φ = -∫ H · ∇φ` for all test functions `φ`, with `H ∈ L^p(U)`.
This is the duality step which replaces the Newtonian potential and the
Hardy--Littlewood--Sobolev inequality in the proof of Lemma `l.rough`(ii)
(Section 6, "Bootstrap"). It combines the Sobolev inequality at the conjugate
exponent `p / (p - 1) < d` with the representation of the dual of conjugate `L^p`.
-/

public section

namespace IsotropicDrift.Foundations.RoughGradient

open MeasureTheory PDE
open scoped ENNReal

variable {d : ℕ} {U : Set (Vec d)}

private theorem continuous_vecEuclideanNorm_grad (φ : WeakTestFunction U) :
    Continuous (fun x => vecEuclideanNorm (φ.grad x)) := by
  unfold vecEuclideanNorm vecNormSq vecDot WeakTestFunction.grad WeakTestFunction.partialDeriv
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const))

/-- The Sobolev inequality for a test function, with both norms taken over `U`. -/
private theorem exists_sobolev_testFunction (hd : 3 ≤ d) {s : ℝ} (hs1 : 1 ≤ s)
    (hsd : s < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : WeakTestFunction U,
      eLpNorm φ.toFun (ENNReal.ofReal (sobolevConjugate d s)) (volumeOn U) ≤
        ENNReal.ofReal K *
          eLpNorm (fun x => vecEuclideanNorm (φ.grad x)) (ENNReal.ofReal s) (volumeOn U) := by
  obtain ⟨C, hC, hS⟩ := exists_sobolev_constant d (by omega)
  have hfac : (0 : ℝ) ≤ s * ((d : ℝ) - 1) / ((d : ℝ) - s) := by
    have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_nonneg (mul_nonneg (by linarith only [hs1]) (by linarith only [h3]))
      (sub_nonneg.mpr hsd.le)
  refine ⟨C * (s * ((d : ℝ) - 1) / ((d : ℝ) - s)), mul_nonneg hC.le hfac, fun φ => ?_⟩
  have h := (hS s hs1 hsd).1 (W1pFunction.ofContDiff isOpen_univ
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (ENNReal.ofReal s))
  have hsupp : Function.support (fun x => vecEuclideanNorm (φ.grad x)) ⊆ U := by
    intro x hx
    apply φ.tsupport_subset
    by_contra hxs
    apply hx
    have hz : fderiv ℝ φ.toFun x = 0 := fderiv_of_notMem_tsupport ℝ hxs
    simp [vecEuclideanNorm, vecNormSq, vecDot, WeakTestFunction.partialDeriv, hz]
  rw [volumeOn, eLpNorm_restrict_eq_of_support_subset
    (continuous_vecEuclideanNorm_grad φ).aestronglyMeasurable hsupp]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans h

/-- Every `L^q` source with `1 / q = 1 / p + 1 / d` is the divergence of an `L^p` field,
tested against smooth compactly supported functions. -/
theorem exists_divergence_representation (hd : 3 ≤ d) (hU : IsOpen U)
    [IsFiniteMeasure (volumeOn U)] {p q : ℝ} (hp : 2 ≤ p)
    (hpq : q⁻¹ = p⁻¹ + (d : ℝ)⁻¹) {h : Vec d → ℝ}
    (hh : MemLp h (ENNReal.ofReal q) (volumeOn U)) :
    ∃ H : Vec d → Vec d,
      (∀ i, MemLp (fun x => H x i) (ENNReal.ofReal p) (volumeOn U)) ∧
      ∀ φ : WeakTestFunction U,
        ∫ x in U, h x * φ x = -∫ x in U, vecDot (H x) (φ.grad x) := by
  have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith only [hp]
  have hp1 : 1 < p := by linarith only [hp]
  have hpinv : p⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp
  have hdinv : (d : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h3
  have hdinv0 : 0 < (d : ℝ)⁻¹ := inv_pos.mpr (by linarith only [h3])
  have hqinv0 : 0 < q⁻¹ := by
    rw [hpq]
    exact add_pos (inv_pos.mpr hp0) hdinv0
  have hq0 : 0 < q := inv_pos.mp hqinv0
  have hq1 : 1 < q := by
    have : q⁻¹ < 1 := by
      rw [hpq]
      linarith only [hpinv, hdinv]
    exact (inv_lt_one₀ hq0).mp this
  -- the conjugate exponents
  set s : ℝ := p / (p - 1) with hs_def
  set t : ℝ := q / (q - 1) with ht_def
  have hps : p.HolderConjugate s := Real.HolderConjugate.conjExponent hp1
  have hqt : q.HolderConjugate t := Real.HolderConjugate.conjExponent hq1
  have hs1 : 1 < s := hps.symm.lt
  have hs2 : s ≤ 2 := by
    rw [hs_def, div_le_iff₀ (by linarith only [hp1])]
    linarith only [hp]
  have hsd : s < (d : ℝ) := by linarith only [hs2, h3]
  have hconj : sobolevConjugate d s = t := by
    have hsinv : s⁻¹ = 1 - p⁻¹ := by
      linarith only [hps.inv_add_inv_eq_one]
    have htinv : t⁻¹ = 1 - q⁻¹ := by
      linarith only [hqt.inv_add_inv_eq_one]
    have hne : (d : ℝ) - s ≠ 0 := (sub_pos.mpr hsd).ne'
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hs0 : s ≠ 0 := by positivity
    apply inv_injective
    have : (sobolevConjugate d s)⁻¹ = s⁻¹ - (d : ℝ)⁻¹ := by
      rw [sobolevConjugate, inv_div]
      field_simp
    rw [this, hsinv, htinv, hpq]
    ring
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr hs1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ‹Fact (1 ≤ ENNReal.ofReal s)›
  obtain ⟨K, hK0, hK⟩ := exists_sobolev_testFunction (U := U) hd hs1.le hsd
  rw [hconj] at hK
  -- the gradient embedding of test functions
  let A : WeakTestFunction U →ₗ[ℝ] HilbertVectorLp U (ENNReal.ofReal s) :=
    { toFun := fun φ => (smoothCompactlySupportedW1pGraph (p := ENNReal.ofReal s) hU φ).1.2
      map_add' := fun φ ψ => by
        rw [smoothCompactlySupportedW1pGraph_add]
        rfl
      map_smul' := fun c φ => by
        rw [smoothCompactlySupportedW1pGraph_smul]
        rfl }
  have hAae (φ : WeakTestFunction U) :
      ⇑(A φ) =ᵐ[volumeOn U] toHilbertVecField φ.grad :=
    W1pFunction.coeFn_toW1pGraph_snd (W1pFunction.ofContDiff hU
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (ENNReal.ofReal s))
  have hAnorm (φ : WeakTestFunction U) :
      eLpNorm (fun x => vecEuclideanNorm (φ.grad x)) (ENNReal.ofReal s) (volumeOn U) =
        eLpNorm (A φ) (ENNReal.ofReal s) (volumeOn U) := by
    refine eLpNorm_congr_norm_ae (continuous_vecEuclideanNorm_grad φ).aestronglyMeasurable
      (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hAae φ] with x hx
    rw [hx, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact Vec.vecEuclideanNorm_eq_norm_toHilbertVec _
  have hbound (φ : WeakTestFunction U) :
      eLpNorm φ.toFun (ENNReal.ofReal t) (volumeOn U) ≤
        ENNReal.ofReal K * eLpNorm (A φ) (ENNReal.ofReal s) (volumeOn U) := by
    rw [← hAnorm]
    exact hK φ
  have hAinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ
    have h0 : eLpNorm φ.toFun (ENNReal.ofReal t) (volumeOn U) = 0 := by
      have h1 := hbound φ
      rw [hφ, eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero, mul_zero] at h1
      exact le_antisymm h1 bot_le
    have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr hqt.symm.pos).ne'
    have hae : φ.toFun =ᵐ[volume.restrict U] (fun _ => (0 : ℝ)) :=
      (eLpNorm_eq_zero_iff ht0).mp h0
    have hEq : Set.EqOn φ.toFun (fun _ => (0 : ℝ)) U :=
      Measure.eqOn_open_of_ae_eq hae hU φ.contDiff.continuous.continuousOn continuousOn_const
    have hzero : φ.toFun = 0 := by
      funext x
      by_cases hx : x ∈ U
      · exact hEq hx
      · exact image_eq_zero_of_notMem_tsupport fun hxs => hx (φ.tsupport_subset hxs)
    cases φ
    cases hzero
    rfl
  -- the functional and its representation
  have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal t) := hqt.ennrealOfReal
  have hmem (φ : WeakTestFunction U) : MemLp φ.toFun (ENNReal.ofReal t) (volumeOn U) :=
    φ.memLp_toFun _
  have hint (φ : WeakTestFunction U) : Integrable (fun x => h x * φ x) (volumeOn U) :=
    hh.integrable_mul (hmem φ)
  let L₀ : WeakTestFunction U →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ x, h x * φ x ∂volumeOn U
      map_add' := fun φ ψ => by
        rw [← integral_add (hint φ) (hint ψ)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact mul_add (h x) (φ x) (ψ x)
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact mul_left_comm (h x) c (φ x) }
  let : NormedAddCommGroup (WeakTestFunction U) :=
    NormedAddCommGroup.induced (WeakTestFunction U)
      (Lp (HilbertVec d) (ENNReal.ofReal (p / (p - 1))) (volumeOn U)) A hAinj
  let : NormedSpace ℝ (WeakTestFunction U) :=
    NormedSpace.induced ℝ (WeakTestFunction U)
      (Lp (HilbertVec d) (ENNReal.ofReal (p / (p - 1))) (volumeOn U)) A
  have hL (φ : WeakTestFunction U) :
      ‖L₀ φ‖ ≤ ((eLpNorm h (ENNReal.ofReal q) (volumeOn U)).toReal * K) * ‖φ‖ := by
    have hA_top : eLpNorm (A φ) (ENNReal.ofReal s) (volumeOn U) ≠ ∞ :=
      (Lp.memLp (A φ)).eLpNorm_ne_top
    have h1 : eLpNorm (fun x => h x * φ x) 1 (volumeOn U) ≤
        eLpNorm h (ENNReal.ofReal q) (volumeOn U) *
          (ENNReal.ofReal K * eLpNorm (A φ) (ENNReal.ofReal s) (volumeOn U)) := by
      refine le_trans ?_ (mul_le_mul_right (hbound φ) _)
      exact eLpNorm_smul_le_mul_eLpNorm (r := 1) hh.aestronglyMeasurable
        (hmem φ).aestronglyMeasurable
    have h2 : ‖L₀ φ‖ ≤ (eLpNorm (fun x => h x * φ x) 1 (volumeOn U)).toReal := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [integral_norm_eq_lintegral_enorm (hint φ).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_enorm (hint φ).aestronglyMeasurable]
    refine h2.trans ((ENNReal.toReal_mono (ENNReal.mul_ne_top hh.eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_top)) h1).trans_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0]
    change _ * (K * ‖A φ‖) = _ * K * ‖A φ‖
    ring
  obtain ⟨H, hHm, hHLp, hHrep, -⟩ :=
    exists_nativeLp_density_through_injective (μ := volumeOn U) (d := d) (p := p) hp1 A hAinj
      (L₀.mkContinuous _ hL)
  refine ⟨H, fun i => ?_, fun φ => ?_⟩
  · refine hHLp.mono (hHm i) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_eq_abs]
    exact Real.abs_le_sqrt (sq_apply_le_vecNormSq (H x) i)
  · refine (hHrep φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [hAae φ] with x hx
    rw [hx]
    rfl

end IsotropicDrift.Foundations.RoughGradient
