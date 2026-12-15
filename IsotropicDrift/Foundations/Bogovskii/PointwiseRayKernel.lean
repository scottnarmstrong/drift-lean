/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.CurrentKernel
public import IsotropicDrift.Foundations.Bogovskii.AffineAverageSymmetry
public import IsotropicDrift.Foundations.Bogovskii.AffineCurrentL2

/-!
# Pointwise kernel identification for smooth inputs

Both endpoint densities are bounded and integrable.
Changing source variables on the first half removes the small-time
factor from the absolute integral at each fixed observation point.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem abs_affineDensity {d : ℕ} (f θ : Vec d → ℝ) (x z : Vec d)
    {s : ℝ} (hs : 0 < s) :
    ‖affineDensity f θ s x z‖ = affineDensity (fun x => |f x|) (fun x => |θ x|) s x z := by
  rw [Real.norm_eq_abs, affineDensity, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _)), affineDensity]

private theorem integrable_affineDensity_at {d : ℕ} {f θ : Vec d → ℝ}
    (hf : Integrable f) (hθ : Measurable θ) {B : ℝ} (hB : ∀ y, |θ y| ≤ B)
    (x : Vec d) (s : ℝ) : Integrable (fun z => affineDensity f θ s x z) := by
  have hm : Measurable (fun z => θ (z + s⁻¹ • (x - z))) := hθ.comp (by fun_prop)
  exact (hf.mul_bdd hm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB _)).const_mul _

private theorem integral_norm_affineDensity_le {d : ℕ} {f θ : Vec d → ℝ}
    (hf : Integrable f) (hθ : Measurable θ) {B : ℝ} (hB : ∀ y, |θ y| ≤ B)
    (x : Vec d) {s : ℝ} (hs : 0 < s) (hhalf : 1 / 2 ≤ s) :
    (∫ z, ‖affineDensity f θ s x z‖) ≤ ((2 : ℝ) ^ d) * (∫ z, |f z|) * B := by
  have hp : 0 ≤ (s ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hs.le _)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have hbound (z : Vec d) : ‖affineDensity f θ s x z‖ ≤ (s ^ d)⁻¹ * |f z| * B := by
    rw [abs_affineDensity f θ _ _ hs, affineDensity, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)) hp
  have hi := integrable_affineDensity_at hf hθ hB x s
  have hbound' := integral_mono hi.norm ((hf.abs.const_mul _).mul_const B) hbound
  rw [integral_mul_const, integral_const_mul] at hbound'
  refine hbound'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => abs_nonneg _)) hB₀)
  rw [← inv_pow]
  apply pow_le_pow_left₀ (inv_nonneg.mpr hs.le)
  exact (inv_le_comm₀ hs (by norm_num : (0 : ℝ) < 2)).mpr (by rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]; exact hhalf)

private theorem integrable_weightedAffineDensity_at {d : ℕ} {f θ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) {Bf : ℝ} (hfB : ∀ z, |f z| ≤ Bf)
    (hθm : Measurable θ) (hθ : Integrable θ) {Bθ : ℝ} (hθB : ∀ z, |θ z| ≤ Bθ)
    (x : Vec d) :
    Integrable (fun q : ℝ × Vec d => (1 - q.1) * affineDensity f θ q.1 x q.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
  let T := Ioc (0 : ℝ) 1
  let K := (2 : ℝ) ^ d * ((∫ z, |f z|) * Bθ + (∫ z, |θ z|) * Bf)
  have hBf : 0 ≤ Bf := (abs_nonneg _).trans (hfB x)
  have hBθ : 0 ≤ Bθ := (abs_nonneg _).trans (hθB x)
  have hK : 0 ≤ K := mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hBθ)
    (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hBf))
  have hm : Measurable (fun q : ℝ × Vec d => (1 - q.1) * affineDensity f θ q.1 x q.2) := by
    unfold affineDensity
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun s => (integrable_affineDensity_at hf hθm hθB x s).const_mul (1 - s)
  · have hfin : volume T ≠ ⊤ := by
      change volume (Ioc (0 : ℝ) 1) ≠ ⊤
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    have hcont : IntegrableOn (fun _ : ℝ => K) T := integrableOn_const hfin
    apply hcont.mono'
    · exact hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · have ht : ∀ᵐ s : ℝ ∂volume.restrict T, s ∈ T := ae_restrict_mem measurableSet_Ioc
      have hn : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by
        rw [ae_iff]
        have he : {a : ℝ | ¬a ≠ 1} = {1} := by ext a; simp
        rw [he, measure_singleton]
      filter_upwards [ht, ae_restrict_of_ae hn] with s hs hn
      have hs₂ : s < 1 := lt_of_le_of_ne hs.2 hn
      have ha : ‖1 - s‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
        linarith [hs.1]
      simp only [norm_mul, integral_const_mul]
      rw [norm_norm, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) ha).trans ?_
      by_cases h : 1 / 2 ≤ s
      · exact (integral_norm_affineDensity_le hf hθm hθB x hs.1 h).trans (by
          dsimp only [K]
          rw [mul_assoc]
          gcongr
          exact le_add_of_nonneg_right (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hBf))
      · simp_rw [abs_affineDensity f θ _ _ hs.1]
        rw [integral_affineDensity_swap (fun z => |f z|) (fun z => |θ z|) x ⟨hs.1, hs₂⟩]
        simp_rw [← abs_affineDensity θ f _ _ (sub_pos.mpr hs₂)]
        exact (integral_norm_affineDensity_le hθ hfm hfB x (sub_pos.mpr hs₂) (by linarith)).trans (by
          dsimp only [K]
          rw [mul_assoc]
          gcongr
          exact le_add_of_nonneg_left (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hBθ))

/-- For compact smooth data the weighted current agrees with the
source-variable kernel at every observation point. -/
theorem weightedAffineCurrent_eq_integral_roundHomotopyKernel {d : ℕ} (hd : 2 ≤ d)
    {f θ : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (x : Vec d) (i : Fin d) :
    weightedAffineCurrent (fun s => 1 - s) f θ x i = ∫ z, f z * roundHomotopyKernel θ x z i := by
  have H (g h : Vec d → ℝ) (hg : Continuous g) (hh : Continuous h)
      (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) :
      Integrable (fun q : ℝ × Vec d => (1 - q.1) * affineDensity g h q.1 x q.2)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    obtain ⟨Bg, hBg⟩ := hg.bounded_above_of_compact_support hgc
    obtain ⟨Bh, hBh⟩ := hh.bounded_above_of_compact_support hhc
    exact integrable_weightedAffineDensity_at hg.measurable (hg.integrable_of_hasCompactSupport hgc)
      (fun z => Real.norm_eq_abs (g z) ▸ hBg z) hh.measurable (hh.integrable_of_hasCompactSupport hhc)
      (fun z => Real.norm_eq_abs (h z) ▸ hBh z) x
  have h₁ := H f (fun y => θ y * y i) hf.continuous (hθ.continuous.mul (continuous_apply i)) hfc hθc.mul_right
  have h₂ := H (fun y => f y * y i) θ (hf.continuous.mul (continuous_apply i)) hθ.continuous hfc.mul_right hθc
  simp only [weightedAffineCurrent, affineAverage]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun s z => (1 - s) * affineDensity f (fun y => θ y * y i) s x z) h₁,
    integral_integral_swap (f := fun s z => (1 - s) * affineDensity (fun y => f y * y i) θ s x z) h₂]
  have hi₁ := h₁.integral_prod_right
  have hi₂ := h₂.integral_prod_right
  rw [← integral_sub hi₁ hi₂]
  apply integral_congr_ae
  filter_upwards [h₁.prod_left_ae, h₂.prod_left_ae] with z hz₁ hz₂
  rw [← integral_sub hz₁ hz₂]
  simp_rw [← mul_sub]
  exact integral_affineDensity_sub_eq_roundHomotopyKernel hd f θ x z i

end IsotropicDrift.Foundations.Bogovskii
