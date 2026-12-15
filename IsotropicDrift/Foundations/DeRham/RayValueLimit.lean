/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayValueMajorant
public import IsotropicDrift.Foundations.DeRham.TruncatedDerivative
public import IsotropicDrift.Foundations.DeRham.BoundedKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral

/-!
# Limit of the value operator against bounded tests

This passes the finite-ray identities to the full homotopy in the skew-potential construction.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The scalar full ray component, before antisymmetrizing the two
matrix indices. -/
@[expose] noncomputable def rayComponent {d : ℕ} (θ f : Vec d → ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  kernelIntegral (fun x z => rayKernel θ x z i) f x

/-- One coordinate of the finite-time scalar ray kernel. -/
@[expose] noncomputable def finiteRayKernel {d : ℕ}
    (θ : Vec d → ℝ) (V : ℝ) (i : Fin d) (x z : Vec d) : ℝ :=
  ∫ v in Ioc 0 V, rayValueIntegrand θ (fun _ => 1) i x z v

private theorem measurable_time_integral {d : ℕ} {θ : Vec d → ℝ} (hθ : Continuous θ)
    (S : Set ℝ) (i : Fin d) :
    Measurable (fun p : Vec d × Vec d =>
      ∫ v in S, rayValueIntegrand θ (fun _ => 1) i p.1 p.2 v) := by
  have h : Continuous (fun p : (Vec d × Vec d) × ℝ =>
      rayValueIntegrand θ (fun _ => 1) i p.1.1 p.1.2 p.2) := by
    unfold rayValueIntegrand
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The full time integral gives a coordinate of the ray kernel paired with the source. -/
theorem integral_rayValueIntegrand {d : ℕ} (θ f : Vec d → ℝ) (i : Fin d) (x z : Vec d) :
    (∫ v in Ioi (0 : ℝ), rayValueIntegrand θ f i x z v) = rayKernel θ x z i * f z := by
  simp only [rayValueIntegrand, integral_mul_const, rayKernel, rayWeight,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply]

/-- The finite ray operator is integration against the finite-time kernel. -/
theorem finite_eq_kernelIntegral {d : ℕ} {θ f : Vec d → ℝ} (hθ : Continuous θ)
    (hf : Integrable f) {K : Set (Vec d)} (hK : IsCompact K) (hf₀ : ∀ z ∉ K, f z = 0)
    (V : ℝ) (i : Fin d) (x : Vec d) :
    truncatedRayComponent θ f K V i x = kernelIntegral (finiteRayKernel θ V i) f x := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 V)
  let ν := (volume : Measure (Vec d)).restrict K
  let g : ℝ × Vec d → ℝ := fun p => rayValueIntegrand θ (fun _ => 1) i x p.2 p.1
  have hg : Continuous g := by
    unfold g rayValueIntegrand
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hg.continuousOn
    (s := Icc (0 : ℝ) V ×ˢ K)
  have hmem : ∀ᵐ p ∂(μ.prod ν), p ∈ Icc (0 : ℝ) V ×ˢ K :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hK.isClosed.measurableSet)).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hv =>
        (ae_restrict_mem hK.isClosed.measurableSet).mono fun _ hz =>
          ⟨Ioc_subset_Icc_self hv, hz⟩)
  have hb : ∀ᵐ p ∂(μ.prod ν), ‖g p‖ ≤ M := hmem.mono (fun p hp => hM p hp)
  have hI' : Integrable (fun p : ℝ × Vec d => f p.2) (μ.prod ν) := by
    simpa only [one_mul] using (integrable_const (μ := μ) (1 : ℝ)).mul_prod (hf.integrableOn (s := K))
  have hI : Integrable (fun p : ℝ × Vec d => g p * f p.2) (μ.prod ν) :=
    (hI'.norm.const_mul M).mono' (hg.aestronglyMeasurable.mul hI'.aestronglyMeasurable)
      (hb.mono fun p hp => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have he : truncatedRayComponent θ f K V i x = ∫ p, g p * f p.2 ∂(μ.prod ν) := by
    simp only [truncatedRayComponent, g, rayValueIntegrand, mul_one, μ, ν]
  rw [he, integral_prod_symm _ hI]
  simp only [g, integral_mul_const, finiteRayKernel, kernelIntegral]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hf₀ z hz, mul_zero]

private theorem integrable_majorant_prod {d : ℕ} {f : Vec d → ℝ}
    (hf : Integrable f) {R : ℝ} (hK : Integrable (truncatedRayMajorant (d := d) (3 * R)))
    (hKm : Measurable (truncatedRayMajorant (d := d) (3 * R))) :
    Integrable (fun p : Vec d × Vec d => truncatedRayMajorant (3 * R) (p.1 - p.2) * |f p.2|)
      (volume.prod volume) := by
  let K := truncatedRayMajorant (d := d) (3 * R)
  suffices h : Integrable (fun p : Vec d × Vec d => K (p.2 - p.1) * |f p.1|)
      (volume.prod volume) by
    exact h.swap
  have hm : Measurable (fun p : Vec d × Vec d => K (p.2 - p.1)) := by fun_prop
  apply (integrable_prod_iff (hm.aestronglyMeasurable.mul hf.norm.aestronglyMeasurable.comp_fst)).2
  refine ⟨ae_of_all _ fun z => (hK.comp_sub_right z).mul_const |f z|, ?_⟩
  have he (z : Vec d) : (∫ x, ‖K (x - z) * |f z|‖) = (∫ w, ‖K w‖) * ‖f z‖ := by
    simp only [norm_mul, Real.norm_eq_abs (|f z|), abs_abs, integral_mul_const,
      Real.norm_eq_abs (f z)]
    rw [integral_sub_right_eq_self (μ := volume) (fun w => ‖K w‖) z]
  exact (hf.norm.const_mul (∫ w, ‖K w‖)).congr (ae_of_all _ fun z => (he z).symm)

/-- Pairings of the finite value integrals converge to the pairing of the
full ray component. Only integrability and compact support of the source
are used. -/
theorem tendsto_integral_truncatedRayComponent_mul {d : ℕ} (hd : 2 ≤ d)
    {θ f q : Vec d → ℝ} (hθ : Continuous θ) (hf : Integrable f) (hfm : Measurable f)
    {K : Set (Vec d)} (hK : IsCompact K) (hf₀ : ∀ z ∉ K, f z = 0)
    {c : Vec d} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hθB : Function.support θ ⊆ euclideanBall c R) (hθM : ∀ x, |θ x| ≤ M)
    (hfB : Function.support f ⊆ euclideanBall c R) (hqm : Measurable q)
    {B : ℝ} (_hB : 0 ≤ B) (hqb : ∀ x, ‖q x‖ ≤ B) (i : Fin d) :
    Tendsto (fun n : ℕ => ∫ x, truncatedRayComponent θ f K (n + 1) i x * q x)
      atTop (𝓝 (∫ x, rayComponent θ f i x * q x)) := by
  let A := M * (2 * R) ^ 2 * (4 * R) ^ (d - 2)
  let D := truncatedRayMajorant (d := d) (3 * R)
  let G : Vec d × Vec d → ℝ := fun p => B * A * (D (p.1 - p.2) * |f p.2|)
  let F (n : ℕ) : Vec d × Vec d → ℝ := fun p =>
    finiteRayKernel θ (n + 1) i p.1 p.2 * f p.2 * q p.1
  let Ffull : Vec d × Vec d → ℝ := fun p => rayKernel θ p.1 p.2 i * f p.2 * q p.1
  have hD : MemLp D 1 volume := by
    simpa only [ENNReal.ofReal_one] using memLp_truncatedRayMajorant (show 0 < d by omega)
      (r := 3 * R) (q := 1) (by positivity) zero_lt_one (by rw [mul_one]; linarith)
  have hDm : Measurable D := by
    unfold D truncatedRayMajorant
    exact Measurable.indicator (continuous_vecEuclideanNorm.measurable.pow_const _) (measurableSet_euclideanBall _ _)
  have hGI : Integrable G (volume.prod volume) :=
    (integrable_majorant_prod hf (memLp_one_iff_integrable.mp hD) hDm).const_mul _
  have hsect (x z : Vec d) := integrableOn_rayValueIntegrand (f := f) hθ hR hθB (x := x) (z := z) i
  have hb (n : ℕ) (p : Vec d × Vec d) : ‖F n p‖ ≤ G p := by
    have he : finiteRayKernel θ (n + 1) i p.1 p.2 * f p.2 =
        ∫ v in Ioc 0 ((n : ℝ) + 1), rayValueIntegrand θ f i p.1 p.2 v := by
      simp only [finiteRayKernel, rayValueIntegrand, mul_one, integral_mul_const]
    dsimp only [F]
    rw [he, norm_mul, Real.norm_eq_abs]
    have hbound := (abs_integral_le_integral_abs (μ := volume.restrict (Ioc 0 ((n : ℝ) + 1)))
      (f := rayValueIntegrand θ f i p.1 p.2)).trans
      (setIntegral_mono_set (hsect p.1 p.2).abs (ae_of_all _ fun _ => abs_nonneg _)
        (Eventually.of_forall fun _ h => h.1 : Ioc (0 : ℝ) ((n : ℝ) + 1) ≤ᵐ[volume] Ioi 0))
    have hsize := integral_abs_rayValueIntegrand_le hd hR hM hθB hθM hfB p.1 p.2 i
    calc
      _ ≤ (A * D (p.1 - p.2) * |f p.2|) * B :=
        mul_le_mul (hbound.trans hsize) (hqb _) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (by dsimp only [A]; positivity) (truncatedRayMajorant_nonneg _ _)) (abs_nonneg _))
      _ = G p := by dsimp only [G]; ring
  have hmono : Monotone (fun n : ℕ => Ioc (0 : ℝ) ((n : ℝ) + 1)) :=
    fun _ _ hn => Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi 0 := by
    ext v
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨_, hv, _⟩
      exact hv
    · intro hv
      obtain ⟨n, hn⟩ := exists_nat_gt v
      exact ⟨n, hv, by linarith⟩
  have hlim (p : Vec d × Vec d) : Tendsto (fun n => F n p) atTop (𝓝 (Ffull p)) := by
    have h := tendsto_setIntegral_of_monotone (f := rayValueIntegrand θ f i p.1 p.2)
      (fun _ => measurableSet_Ioc) hmono (hunion ▸ hsect p.1 p.2)
    rw [hunion, integral_rayValueIntegrand] at h
    simpa only [F, Ffull, finiteRayKernel, rayValueIntegrand, mul_one, integral_mul_const] using
      h.mul_const (q p.1)
  have hFm (n : ℕ) : Measurable (F n) :=
    ((measurable_time_integral hθ (Ioc 0 ((n : ℝ) + 1)) i).mul (hfm.comp measurable_snd)).mul
      (hqm.comp measurable_fst)
  have hFI (n : ℕ) : Integrable (F n) (volume.prod volume) :=
    hGI.mono' (hFm n).aestronglyMeasurable (ae_of_all _ (hb n))
  have hFfullm : Measurable Ffull :=
    ((measurable_rayKernel_apply hθ.measurable i).mul (hfm.comp measurable_snd)).mul
      (hqm.comp measurable_fst)
  have hFfullI : Integrable Ffull (volume.prod volume) :=
    hGI.mono' hFfullm.aestronglyMeasurable
      (ae_of_all _ fun p => le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hlim p))
        (Eventually.of_forall fun n => hb n p))
  have h := tendsto_integral_of_dominated_convergence G (fun n => (hFm n).aestronglyMeasurable)
    hGI (fun n => ae_of_all _ (hb n)) (ae_of_all _ hlim)
  have he (n : ℕ) : (∫ p, F n p ∂(volume.prod volume)) =
      ∫ x, truncatedRayComponent θ f K (n + 1) i x * q x := by
    rw [integral_prod _ (hFI n)]
    simp only [F, integral_mul_const, finite_eq_kernelIntegral hθ hf hK hf₀, kernelIntegral]
  have he' : (∫ p, Ffull p ∂(volume.prod volume)) = ∫ x, rayComponent θ f i x * q x := by
    rw [integral_prod _ hFfullI]
    simp only [Ffull, integral_mul_const, rayComponent, kernelIntegral]
  simpa only [he, he'] using h

end IsotropicDrift.Foundations.DeRham
