/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.AnnulusGeometry
public import IsotropicDrift.Foundations.Neumann.StarRiesz
public import PDEFoundation.Measure.LpTendsto
public import PDEFoundation.Sobolev.W1p.Smooth
public import PDEFoundation.Sobolev.Trace.Density.Atlas
public import PDEFoundation.Sobolev.Trace.Chart.AtlasPartition
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The supercritical Sobolev bound on round shells

The shell embedding in Section 4 of an earlier version, follows
by applying the scalar embedding to each weak derivative at exponent 2d.
The cap-core representation gives a uniform bound on the unit template.
-/

@[expose] public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {V S : Set (Vec d)}

private theorem core_mean_bound (hSpos : 0 < volume S) (hStop : volume S < ∞)
    {p : ℝ} (hp : 1 ≤ p) {f : Vec d → ℝ} (hf : MemLpOn S (ENNReal.ofReal p) f) :
    ENNReal.ofReal |integralAverage S f| ≤
      ((volume S)⁻¹ * volume S ^ (1 - 1 / p)) *
        eLpNormOn S (ENNReal.ofReal p) f := by
  have hV : 0 < (volume S).toReal := ENNReal.toReal_pos hSpos.ne' hStop.ne
  rw [integralAverage, abs_mul, abs_of_nonneg (inv_nonneg.mpr hV.le),
    ENNReal.ofReal_mul (inv_nonneg.mpr hV.le), ← ENNReal.toReal_inv,
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hSpos.ne')]
  have hi := enorm_integral_le_lintegral_enorm (μ := volumeOn S) f
  rw [Real.enorm_eq_ofReal_abs, ← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable] at hi
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volumeOn S) (ENNReal.one_le_ofReal.mpr hp) hf.aestronglyMeasurable
  rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal (zero_le_one.trans hp)] at he
  change eLpNorm f 1 (volumeOn S) ≤ _ * (volume.restrict S) univ ^ _ at he
  rw [Measure.restrict_apply_univ] at he
  simpa only [eLpNormOn, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_right (hi.trans he) (volume S)⁻¹

private noncomputable def kernelNorm (d : ℕ) (D p : ℝ) : ℝ≥0∞ :=
  (∫⁻ y in euclideanBall (0 : Vec d) (2 * D),
    ENNReal.ofReal (vecEuclideanNorm y ^ (((1 : ℝ) - d) * Real.conjExponent p))) ^
      (1 / Real.conjExponent p)

private theorem kernelNorm_lt_top {p : ℝ} (hd : 0 < d) (hp : (d : ℝ) < p)
    {D : ℝ} (hD : 0 < D) : kernelNorm d D p < ∞ := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpq : p.HolderConjugate (Real.conjExponent p) := .conjExponent (hdR.trans_lt hp)
  unfold kernelNorm
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpq.symm.nonneg) ?_
  apply LT.lt.ne
  apply Integrable.lintegral_lt_top
  apply (integrableOn_vecEuclideanNorm_rpow_euclideanBall_iff hd
    (show 0 < 2 * D by positivity)).2
  unfold Real.conjExponent
  have hp₀ : 0 < p - 1 := sub_pos.mpr hpq.lt
  rw [← mul_div_assoc, lt_div_iff₀ hp₀]
  nlinarith only [hp]

private theorem kernel_holder {p : ℝ} (hd : 0 < d) (hp : (d : ℝ) < p)
    {D : ℝ} (hD : 0 < D) (hVD : HasEuclideanDiameterLE V D)
    {x : Vec d} (hx : x ∈ V) {g : Vec d → ℝ}
    (hg : MemLpOn V (ENNReal.ofReal p) g) :
    (∫⁻ y in V, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d)) * ‖g y‖ₑ) ≤
        kernelNorm d D p * eLpNormOn V (ENNReal.ofReal p) g := by
  let q := Real.conjExponent p
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpq : p.HolderConjugate q := .conjExponent (hdR.trans_lt hp)
  let L := ∫⁻ y in euclideanBall (0 : Vec d) (2 * D),
    ENNReal.ofReal (vecEuclideanNorm y ^ (((1 : ℝ) - d) * q))
  let w y := vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d)
  have hwm : Measurable w :=
    ((continuous_vecEuclideanNorm.comp (continuous_const.sub continuous_id)).measurable).pow_const _
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volumeOn V) hpq.symm
    (ENNReal.measurable_ofReal.comp hwm).aemeasurable hg.aestronglyMeasurable.enorm
  change (∫⁻ y in V, ENNReal.ofReal (w y) * ‖g y‖ₑ) ≤
    (∫⁻ y in V, (ENNReal.ofReal (w y)) ^ q) ^ (1 / q) *
      (∫⁻ y in V, ‖g y‖ₑ ^ p) ^ (1 / p) at hH
  have heq : eLpNormOn V (ENNReal.ofReal p) g =
      (∫⁻ y in V, ‖g y‖ₑ ^ p) ^ (1 / p) := by
    unfold eLpNormOn
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hpq.nonneg]
  have hK : (∫⁻ y in V, ENNReal.ofReal (w y) ^ q) ≤ L := by
    have hpow (y : Vec d) :
        ENNReal.ofReal (w y) ^ q =
          ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (((1 : ℝ) - d) * q)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)
        hpq.symm.nonneg, Real.rpow_mul (vecEuclideanNorm_nonneg _)]
    simp_rw [hpow]
    dsimp only [L]
    rw [← lintegral_riesz_kernel_ball x (show 0 < 2 * D by positivity)]
    exact lintegral_mono_set (fun y hy => (hVD hx hy).trans_lt (by linarith))
  apply hH.trans
  rw [heq]
  change _ ≤ L ^ (1 / q) * _
  exact mul_le_mul_left (ENNReal.rpow_le_rpow hK (one_div_nonneg.mpr hpq.symm.nonneg)) _

private theorem exists_smooth_bound_on_piece
    (hd : 0 < d) {p : ℝ} (hp : (d : ℝ) < p)
    {D : ℝ} (hD : 0 < D) (hVo : IsOpen V) (hVb : Bornology.IsBounded V)
    (hVD : HasEuclideanDiameterLE V D)
    (hS : IsOpen S) (hSV : S ⊆ V) (hSne : S.Nonempty)
    (hseg : ∀ x ∈ V, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, segmentBlend x t y ∈ V) :
    ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ f : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ∀ x ∈ V,
        ‖f x‖ₑ ≤ K * w1pPairNorm V p f (classicalGradient f) := by
  have hp₁ : 1 ≤ p := le_of_lt ((show (1 : ℝ) ≤ d by exact_mod_cast hd).trans_lt hp)
  let T := kernelNorm d D p
  have hSpos : 0 < volume S := hS.measure_pos volume hSne
  have hStop : volume S < ∞ := (hVb.subset hSV).measure_lt_top
  let M := (volume S)⁻¹ * volume S ^ (1 - 1 / p)
  let N := ENNReal.ofReal (D ^ d / (d * (volume S).toReal)) * T
  have hT : T < ∞ := kernelNorm_lt_top hd hp hD
  refine ⟨M + N, ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hSpos)
      (ENNReal.rpow_lt_top_of_nonneg (by
        rw [sub_nonneg, div_le_iff₀ (zero_lt_one.trans_le hp₁), one_mul]
        exact hp₁) hStop.ne)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT
  intro f hf x hx
  let v := W1pFunction.ofContDiffOnIsSobolevRegularDomain (p := ENNReal.ofReal p)
    ⟨hVo.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hVb⟩
    (hf.of_le (by simp) : ContDiff ℝ 1 f)
  have hreduce : eLpNormOn S (ENNReal.ofReal p) f ≤ eLpNormOn V (ENNReal.ofReal p) f :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hSV le_rfl)
  have hm := (core_mean_bound hSpos hStop hp₁ (memLpOn_mono hSV v.memLp)).trans
    (mul_le_mul_right hreduce M)
  have hg : MemLpOn V (ENNReal.ofReal p) (fun x => vecEuclideanNorm (classicalGradient f x)) :=
    v.gradMemLp.memLp_vecEuclideanNorm
  have hK := kernel_holder hd hp hD hVD hx hg
  simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)] at hK
  have hr := ofReal_abs_sub_coreAverage_le_lintegral_riesz hd hD hVo hVb hVD hf
    hS.measurableSet hSV hSpos hx (hseg x hx)
  have hr' : ENNReal.ofReal |f x - integralAverage S f| ≤
      N * euclideanFieldELpNormOn V (ENNReal.ofReal p) (classicalGradient f) :=
    hr.trans (by simpa only [N, T, euclideanFieldELpNormOn, mul_assoc] using
      mul_le_mul_right hK (ENNReal.ofReal (D ^ d / (d * (volume S).toReal))))
  rw [Real.enorm_eq_ofReal_abs]
  calc
    _ ≤ ENNReal.ofReal (|integralAverage S f| + |f x - integralAverage S f|) := by
      apply ENNReal.ofReal_le_ofReal
      have h := abs_add_le (integralAverage S f) (f x - integralAverage S f)
      rwa [add_comm (integralAverage S f), sub_add_cancel] at h
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      apply (add_le_add hm hr').trans
      unfold w1pPairNorm euclideanFieldELpNormOn eLpNormOn
      rw [add_mul, mul_add, mul_add]
      exact add_le_add (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_left bot_le)

private theorem exists_smooth_bound_on_roundAnnulus_zero
    (hd : 0 < d) {a b p : ℝ} (ha : 0 < a) (hab : a < b) (hp : (d : ℝ) < p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x ∈ roundAnnulus 0 a b, ‖f x‖ₑ ≤
        C * w1pPairNorm (roundAnnulus 0 a b) p f (classicalGradient f) := by
  let U := roundAnnulus (0 : Vec d) a b
  have hb := ha.trans hab
  have hs := roundAnnulus_subset_ball (0 : Vec d) a hb
  have hUb : Bornology.IsBounded U :=
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) hb).isBoundedDomain.isBounded.subset hs
  obtain ⟨N, V, S, hUnion, hVo, hS⟩ := exists_annulus_cap_cover (d := d) ha.le hab
  have hVU (i : Fin N) : V i ⊆ U := by
    change V i ⊆ roundAnnulus 0 a b
    rw [← hUnion]
    exact subset_iUnion V i
  have hlocal (i : Fin N) := exists_smooth_bound_on_piece hd hp
    (D := 2*b) (by positivity) (hVo i) (hUb.subset (hVU i))
    (fun {_} hx {_} hy => hasEuclideanDiameterLE_euclideanBall (0 : Vec d) hb
      (hs (hVU i hx)) (hs (hVU i hy)))
    (hS i).1 (hS i).2.2.1 (hS i).2.1 (hS i).2.2.2
  choose K hK hBounds using hlocal
  refine ⟨∑ i, K i, ENNReal.sum_lt_top.mpr (fun i _ => hK i), ?_⟩
  intro f hf x hx
  have hx' : x ∈ ⋃ i, V i := hUnion.symm ▸ hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
  have hNorm :
      w1pPairNorm (V i) p f (classicalGradient f) ≤
        w1pPairNorm U p f (classicalGradient f) :=
    add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono (hVU i) le_rfl))
      (eLpNorm_mono_measure _ (Measure.restrict_mono (hVU i) le_rfl))
  exact (hBounds i f hf x hi).trans <|
    mul_le_mul' (Finset.single_le_sum (fun j _ => bot_le (a := K j)) (Finset.mem_univ i)) hNorm

private theorem tendsto_euclidean_norm_sub {p : ℝ≥0∞} {U : Set (Vec d)}
    {F : ℕ → Vec d → Vec d} {G : Vec d → Vec d}
    (hF : ∀ n, GradMemLpOn U p (F n)) (hG : GradMemLpOn U p G)
    (h : Tendsto (fun n => euclideanFieldELpNormOn U p (F n - G)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      ((fun x => vecEuclideanNorm (F n x)) - fun x => vecEuclideanNorm (G x))
      p (volumeOn U)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro n
  apply eLpNorm_mono ((hF n).memLp_vecEuclideanNorm.aestronglyMeasurable.sub
    hG.memLp_vecEuclideanNorm.aestronglyMeasurable)
  intro x
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
  rw [abs_le]
  have h₁ := vecEuclideanNorm_add_le (F n x - G x) (G x)
  have h₂ := vecEuclideanNorm_add_le (G x - F n x) (F n x)
  rw [sub_add_cancel] at h₁ h₂
  rw [vecEuclideanNorm_sub_comm (G x) (F n x)] at h₂
  exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

private theorem ae_bound_of_smooth_bound {n : ℕ} {U : Set (Vec (n+1))} {p : ℝ}
    (hp : 1 ≤ p) (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUbd : HasC1Boundary U)
    {C : ℝ≥0∞} (hC : C < ∞)
    (hSmooth : ∀ f : Vec (n+1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x ∈ U, ‖f x‖ₑ ≤ C * w1pPairNorm U p f (classicalGradient f))
    (u : W1pFunction U (ENNReal.ofReal p)) :
    ∀ᵐ x ∂volumeOn U, ‖u x‖ₑ ≤ C * w1pNorm U p u := by
  obtain ⟨A⟩ := TraceLane.exists_traceAtlas hUo hUb hUbd
  have happrox := TraceLane.exists_approxW1p hUo hUb A hp u
  choose F hF hdist using fun k : ℕ => happrox ((k : ℝ≥0∞)⁻¹)
    (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))
  let v (k : ℕ) := W1pFunction.ofContDiffOnIsSobolevRegularDomain (p := ENNReal.ofReal p)
    ⟨hUo.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hUb⟩
    ((hF k).of_le (by simp) : ContDiff ℝ 1 (F k))
  have ht : Tendsto (fun k => w1pPairNorm U p (F k - u.toFun)
      (classicalGradient (F k) - u.grad)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
      (fun _ => bot_le) (fun k => (hdist k).le)
  have htF : Tendsto (fun k => eLpNorm (F k - u.toFun) (ENNReal.ofReal p) (volumeOn U))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
      (fun _ => le_add_right le_rfl)
  have htG : Tendsto (fun k => euclideanFieldELpNormOn U (ENNReal.ofReal p)
      (classicalGradient (F k) - u.grad)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
      (fun _ => le_add_left le_rfl)
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hVAL := tendsto_eLpNorm_of_tendsto_sub hp' (fun k => (v k).memLp.aestronglyMeasurable)
    u.memLp.aestronglyMeasurable u.memLp.eLpNorm_ne_top htF
  have hG := u.gradMemLp.memLp_vecEuclideanNorm
  have hGn (k : ℕ) := (v k).gradMemLp.memLp_vecEuclideanNorm
  have hGRAD := tendsto_eLpNorm_of_tendsto_sub hp' (fun k => (hGn k).aestronglyMeasurable)
    hG.aestronglyMeasurable hG.eLpNorm_ne_top
    (tendsto_euclidean_norm_sub (fun k => (v k).gradMemLp) u.gradMemLp htG)
  have hLim : Tendsto (fun k => w1pPairNorm U p (F k) (classicalGradient (F k))) atTop
      (𝓝 (w1pNorm U p u)) := hVAL.add hGRAD
  obtain ⟨s, hs, hsae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm ((zero_lt_one.trans_le hp').ne') htF).exists_seq_tendsto_ae
  have hLim' := ENNReal.Tendsto.const_mul (a := C) (hLim.comp hs.tendsto_atTop) (Or.inr hC.ne)
  filter_upwards [hsae, ae_restrict_mem hUo.measurableSet] with x hx hxU
  exact le_of_tendsto_of_tendsto' hx.enorm hLim' (fun k => hSmooth _ (hF (s k)) x hxU)

/-- On a fixed round annular template, W¹ᵖ for p greater than the dimension
embeds into L∞ with a constant independent of the function. -/
theorem exists_ae_bound_w1p_on_roundAnnulus_zero
    (hd : 2 ≤ d) {a b p : ℝ} (ha : 0 < a) (hab : a < b) (hp : (d : ℝ) < p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ u : W1pFunction (roundAnnulus (0 : Vec d) a b) (ENNReal.ofReal p),
      ∀ᵐ x ∂volumeOn (roundAnnulus 0 a b), ‖u x‖ₑ ≤ C * w1pNorm (roundAnnulus 0 a b) p u := by
  have hd₀ : 0 < d := by omega
  have hp₁ : 1 ≤ p := (show (1 : ℝ) ≤ d by exact_mod_cast hd₀).trans hp.le
  have hb := ha.trans hab
  have hbdd := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) hb).isBoundedDomain.isBounded
  have hUb := hbdd.subset (roundAnnulus_subset_ball (0 : Vec d) a hb)
  obtain ⟨C, hC, hS⟩ := exists_smooth_bound_on_roundAnnulus_zero hd₀ ha hab hp
  cases d with
  | zero => omega
  | succ n =>
    exact ⟨C, hC, ae_bound_of_smooth_bound hp₁ (isOpen_roundAnnulus 0 a b) hUb
      (hasC1Boundary_roundAnnulus 0 ha hab) hC hS⟩

/-- The W²˒²ᵈ to W¹˒∞ bound on a fixed round annular template. The family
`D` records the W¹˒²ᵈ representatives of the weak first derivatives. -/
theorem exists_ae_bound_w2_two_mul_dim_on_roundAnnulus_zero
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let U := roundAnnulus (0 : Vec d) a b
    let p : ℝ := 2 * d
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (u : W1pFunction U (ENNReal.ofReal p))
        (D : Fin d → W1pFunction U (ENNReal.ofReal p)),
        (∀ i, (D i).toFun =ᵐ[volumeOn U] fun x => u.grad x i) →
        ∀ᵐ x ∂volumeOn U, ‖u x‖ₑ ≤ C * w1pNorm U p u ∧
          ENNReal.ofReal (vecEuclideanNorm (u.grad x)) ≤ C * ∑ i, w1pNorm U p (D i) := by
  dsimp only
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨C, hC, h⟩ := exists_ae_bound_w1p_on_roundAnnulus_zero hd ha hab
    (p := 2 * d) (by linarith only [hd'])
  refine ⟨C, hC, fun u D hD => ?_⟩
  filter_upwards [h u, ae_all_iff.mpr hD, ae_all_iff.mpr (fun i => h (D i))]
    with x hx hDx hb
  refine ⟨hx, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (∑ i, |u.grad x i|) :=
      ENNReal.ofReal_le_ofReal (vecEuclideanNorm_le_sum_abs _)
    _ = ∑ i, ‖(D i) x‖ₑ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
      simp only [Real.enorm_eq_ofReal_abs, hDx]
    _ ≤ ∑ i, C * w1pNorm _ _ (D i) := Finset.sum_le_sum fun i _ => hb i
    _ = _ := (Finset.mul_sum ..).symm

end IsotropicDrift.Foundations.Neumann
