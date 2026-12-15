/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.AffineVolume
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Affine averages of two densities

Write the Bogovskiĭ and supported skew operators in
Section 2 of an earlier version and Section 4 of an earlier version as averages of
densities under the map `(z,y) ↦ z + s • (y - z)`.
The fixed-time change of variables applies to both weak tests
and Fourier characters.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Spatial density of the affine average with mixing parameter `s > 0`. -/
@[expose] noncomputable def affineDensity {d : ℕ} (f θ : Vec d → ℝ)
    (s : ℝ) (x z : Vec d) : ℝ :=
  (s ^ d)⁻¹ * (f z * θ (z + s⁻¹ • (x - z)))

private theorem affine_inverse {d : ℕ} (x z : Vec d) {s : ℝ} (hs : 0 < s) :
    z + s • (z + s⁻¹ • (x - z) - z) = x := by
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]

private theorem integral_comp_affine_inverse {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Vec d → E) (z : Vec d) {s : ℝ} (hs : 0 < s) :
    (∫ x, g (z + s⁻¹ • (x - z))) = s ^ d • ∫ y, g y := by
  calc
    _ = ∫ x : Vec d, g (z + s⁻¹ • x) :=
      integral_sub_right_eq_self (fun x : Vec d => g (z + s⁻¹ • x)) z
    _ = ((s⁻¹) ^ d)⁻¹ • ∫ y : Vec d, g (z + y) := by
      simpa only [setIntegral_univ, smul_set_univ₀ (inv_ne_zero hs.ne')] using
        setIntegral_comp_smul_of_pos (inv_pos.mpr hs) univ (fun y : Vec d => g (z + y))
    _ = _ := by rw [inv_pow, inv_inv, integral_add_left_eq_self]

/-- Pairing one source slice with a test can be computed in the centre variable,
with the Jacobian cancelling the factor in `affineDensity`. -/
theorem integral_affineDensity_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f θ : Vec d → ℝ) (G : Vec d → E) (z : Vec d)
    {s : ℝ} (hs : 0 < s) :
    (∫ x, affineDensity f θ s x z • G x) =
      f z • ∫ y, θ y • G (z + s • (y - z)) := by
  have hpoint (x : Vec d) :
      affineDensity f θ s x z • G x =
        ((s ^ d)⁻¹ * f z) •
          ((fun y => θ y • G (z + s • (y - z))) (z + s⁻¹ • (x - z))) := by
    dsimp only [affineDensity]
    rw [affine_inverse _ _ hs, smul_smul, mul_assoc]
  simp_rw [hpoint]
  rw [integral_smul, integral_comp_affine_inverse (fun y => θ y • G (z + s • (y - z))) z hs,
    smul_smul, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]

/-- Each source slice has exactly the mass of the centre density, weighted by
the absolute source coefficient. -/
theorem integral_abs_affineDensity {d : ℕ} (f θ : Vec d → ℝ) (z : Vec d)
    {s : ℝ} (hs : 0 < s) :
    (∫ x, |affineDensity f θ s x z|) = |f z| * ∫ y, |θ y| := by
  have hpoint (x : Vec d) :
      |affineDensity f θ s x z| = affineDensity (fun z => |f z|) (fun y => |θ y|) s x z := by
    rw [affineDensity, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    rfl
  simp_rw [hpoint]
  simpa only [smul_eq_mul, mul_one] using
    (integral_affineDensity_smul (fun z => |f z|) (fun y => |θ y|)
      (fun _ => (1 : ℝ)) z hs)

/-- The spatial density is jointly measurable in time, observation and source. -/
theorem measurable_affineDensity {d : ℕ} {f θ : Vec d → ℝ}
    (hf : Measurable f) (hθ : Measurable θ) :
    Measurable (fun q : ℝ × (Vec d × Vec d) => affineDensity f θ q.1 q.2.1 q.2.2) := by
  dsimp only [affineDensity]
  fun_prop

/-- A source slice has finite spatial mass for an integrable centre density. -/
theorem integrable_affineDensity_left {d : ℕ} (f : Vec d → ℝ) {θ : Vec d → ℝ}
    (hθ : Integrable θ) (z : Vec d) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => affineDensity f θ s x z) := by
  have h₁ : Integrable (fun y : Vec d => θ (z + y)) :=
    (measurePreserving_add_left (volume : Measure (Vec d)) z).integrable_comp_of_integrable hθ
  have h₂ : Integrable (fun x : Vec d => θ (z + s⁻¹ • x)) :=
    h₁.comp_smul (inv_ne_zero hs.ne')
  have h₃ : Integrable (fun x : Vec d => θ (z + s⁻¹ • (x - z))) :=
    (measurePreserving_sub_right (volume : Measure (Vec d)) z).integrable_comp_of_integrable h₂
  exact (h₃.const_mul _).const_mul _

/-- At fixed positive time the density is integrable in both spatial variables. -/
theorem integrable_affineDensity_prod {d : ℕ} {f θ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f)
    (hθm : Measurable θ) (hθ : Integrable θ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun q : Vec d × Vec d => affineDensity f θ s q.1 q.2) (volume.prod volume) := by
  have hm : Measurable (fun q : Vec d × Vec d => affineDensity f θ s q.1 q.2) :=
    (measurable_affineDensity hfm hθm).comp (measurable_const.prodMk measurable_id)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact ae_of_all _ (fun z => integrable_affineDensity_left f hθ z hs)
  · simp_rw [Real.norm_eq_abs, integral_abs_affineDensity f θ _ hs]
    simpa only [Real.norm_eq_abs] using hf.norm.mul_const (∫ y, |θ y|)

/-- The (L^1) mass of the fixed-time joint density is independent of time. -/
theorem integral_norm_affineDensity_prod {d : ℕ} {f θ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f)
    (hθm : Measurable θ) (hθ : Integrable θ) {s : ℝ} (hs : 0 < s) :
    (∫ q : Vec d × Vec d, ‖affineDensity f θ s q.1 q.2‖ ∂volume.prod volume) =
      (∫ z, |f z|) * ∫ y, |θ y| := by
  rw [integral_prod_symm _ (integrable_affineDensity_prod hfm hf hθm hθ hs).norm]
  simp_rw [Real.norm_eq_abs, integral_abs_affineDensity f θ _ hs, integral_mul_const]

/-- Integrating the spatial density over time with a scalar time weight. -/
@[expose] noncomputable def affineAverage {d : ℕ} (T : Set ℝ) (a : ℝ → ℝ)
    (f θ : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ s in T, a s * ∫ z, affineDensity f θ s x z

/-- The weighted density has finite total mass jointly in time and space. -/
theorem integrable_weighted_affineDensity {d : ℕ} {T : Set ℝ} {a : ℝ → ℝ}
    {f θ : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f)
    (hθm : Measurable θ) (hθ : Integrable θ) (hT : MeasurableSet T)
    (hpos : T ⊆ Ioi 0) (ha : Measurable a) (hai : IntegrableOn a T) :
    Integrable (fun q : ℝ × (Vec d × Vec d) =>
      a q.1 * affineDensity f θ q.1 q.2.1 q.2.2) ((volume.restrict T).prod (volume.prod volume)) := by
  have hm : Measurable (fun q : ℝ × (Vec d × Vec d) =>
      a q.1 * affineDensity f θ q.1 q.2.1 q.2.2) :=
    (ha.comp measurable_fst).mul (measurable_affineDensity hfm hθm)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem hT] with s hs
    exact (integrable_affineDensity_prod hfm hf hθm hθ (hpos hs)).const_mul _
  · refine (hai.norm.mul_const ((∫ z, |f z|) * ∫ y, |θ y|)).congr ?_
    filter_upwards [ae_restrict_mem hT] with s hs
    simp_rw [norm_mul, integral_const_mul, integral_norm_affineDensity_prod hfm hf hθm hθ (hpos hs)]

/-- Test one time slice by the affine blend of source and centre. -/
theorem integral_integral_affineDensity_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f θ : Vec d → ℝ} {G : Vec d → E}
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ)
    (hG : StronglyMeasurable G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B) {s : ℝ} (hs : 0 < s) :
    (∫ x, (∫ z, affineDensity f θ s x z) • G x) =
      ∫ z, f z • ∫ y, θ y • G (z + s • (y - z)) := by
  have h := (integrable_affineDensity_prod hfm hf hθm hθ hs).smul_bdd B
    (hG.comp_measurable measurable_fst).aestronglyMeasurable (ae_of_all _ (fun q => hGB q.1))
  simp_rw [← integral_smul_const]
  rw [integral_integral_swap h]
  simp_rw [integral_affineDensity_smul f θ G _ hs]

private theorem integrable_weighted_affineDensity_assoc {d : ℕ} {T : Set ℝ} {a : ℝ → ℝ}
    {f θ : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f)
    (hθm : Measurable θ) (hθ : Integrable θ) (hT : MeasurableSet T)
    (hpos : T ⊆ Ioi 0) (ha : Measurable a) (hai : IntegrableOn a T) :
    Integrable (fun q : (ℝ × Vec d) × Vec d =>
      a q.1.1 * affineDensity f θ q.1.1 q.1.2 q.2)
      (((volume.restrict T).prod volume).prod volume) :=
  (measurePreserving_prodAssoc (volume.restrict T) (volume : Measure (Vec d)) volume).integrable_comp_of_integrable (integrable_weighted_affineDensity hfm hf hθm hθ hT hpos ha hai)

/-- The time average of the affine densities belongs to (L^1). -/
theorem integrable_affineAverage {d : ℕ} {T : Set ℝ} {a : ℝ → ℝ}
    {f θ : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f)
    (hθm : Measurable θ) (hθ : Integrable θ) (hT : MeasurableSet T)
    (hpos : T ⊆ Ioi 0) (ha : Measurable a) (hai : IntegrableOn a T) :
    Integrable (affineAverage T a f θ) := by
  have h := (integrable_weighted_affineDensity_assoc hfm hf hθm hθ hT hpos ha hai).integral_prod_left
  unfold affineAverage
  simpa only [integral_const_mul] using h.integral_prod_right

/-- Pair the affine average with a bounded test, with the time integral on the outside. -/
theorem integral_affineAverage_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : Set ℝ} {a : ℝ → ℝ}
    {f θ : Vec d → ℝ} {G : Vec d → E} (hfm : Measurable f) (hf : Integrable f)
    (hθm : Measurable θ) (hθ : Integrable θ) (hT : MeasurableSet T)
    (hpos : T ⊆ Ioi 0) (ha : Measurable a) (hai : IntegrableOn a T)
    (hG : StronglyMeasurable G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B) :
    (∫ x, affineAverage T a f θ x • G x) =
      ∫ s in T, a s • ∫ z, f z • ∫ y, θ y • G (z + s • (y - z)) := by
  have h : Integrable (Function.uncurry (fun (s : ℝ) (x : Vec d) =>
      (a s * ∫ z, affineDensity f θ s x z) • G x)) ((volume.restrict T).prod volume) := by
    simp_rw [← integral_const_mul]
    have hbase := (integrable_weighted_affineDensity_assoc hfm hf hθm hθ hT hpos ha hai)
    exact hbase.integral_prod_left.smul_bdd B (hG.comp_measurable measurable_snd).aestronglyMeasurable
        (ae_of_all _ (fun q => hGB q.2))
  simp_rw [affineAverage, ← integral_smul_const]
  rw [← integral_integral_swap h]
  apply setIntegral_congr_fun hT
  intro s hs
  simp_rw [mul_smul, integral_smul]
  rw [integral_integral_affineDensity_smul hfm hf hθm hθ hG hGB (hpos hs)]

/-- Pair the affine average with a bounded test, integrating along the segment
before averaging over its endpoints. -/
theorem integral_affineAverage_smul_segment {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : Set ℝ} {a : ℝ → ℝ}
    {f θ : Vec d → ℝ} {G : Vec d → E} (hfm : Measurable f) (hf : Integrable f)
    (hθm : Measurable θ) (hθ : Integrable θ) (hT : MeasurableSet T)
    (hpos : T ⊆ Ioi 0) (ha : Measurable a) (hai : IntegrableOn a T)
    (hG : StronglyMeasurable G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B) :
    (∫ x, affineAverage T a f θ x • G x) =
      ∫ z, f z • ∫ y, θ y • ∫ s in T, a s • G (z + s • (y - z)) := by
  have hcoeff : Integrable (fun q : ℝ × (Vec d × Vec d) => a q.1 * (f q.2.1 * θ q.2.2))
      ((volume.restrict T).prod (volume.prod volume)) :=
    hai.mul_prod (hf.mul_prod hθ)
  let blend (q : ℝ × (Vec d × Vec d)) : Vec d := q.2.1 + q.1 • (q.2.2 - q.2.1)
  have hblend : Measurable blend := by unfold blend; fun_prop
  let h (s : ℝ) (q : Vec d × Vec d) :=
    (a s * (f q.1 * θ q.2)) • G (q.1 + s • (q.2 - q.1))
  have hint : Integrable (Function.uncurry h) ((volume.restrict T).prod (volume.prod volume)) :=
    hcoeff.smul_bdd B (hG.comp_measurable hblend).aestronglyMeasurable (ae_of_all _ fun q => hGB _)
  have hspat (s : ℝ) : Integrable (h s) (volume.prod volume) := by
    have hm : Measurable (fun q : Vec d × Vec d => q.1 + s • (q.2 - q.1)) := by fun_prop
    exact ((hf.mul_prod hθ).const_mul _).smul_bdd B
      (hG.comp_measurable hm).aestronglyMeasurable (ae_of_all _ fun _ => hGB _)
  have hspat' : Integrable (fun q : Vec d × Vec d => ∫ s in T, h s q) (volume.prod volume) :=
    hint.integral_prod_right
  calc
    _ = ∫ s in T, a s • ∫ z, f z • ∫ y, θ y • G (z + s • (y - z)) :=
      integral_affineAverage_smul hfm hf hθm hθ hT hpos ha hai hG hGB
    _ = ∫ s in T, ∫ q, h s q ∂volume.prod volume := by
      apply setIntegral_congr_fun hT
      intro s _
      dsimp only
      rw [integral_prod _ (hspat s)]
      simp only [h, mul_smul, integral_smul]
    _ = ∫ q, (∫ s in T, h s q) ∂volume.prod volume := integral_integral_swap hint
    _ = _ := by
      rw [integral_prod _ hspat']
      simp_rw [h, mul_comm (a _) _, mul_smul, integral_smul]

/-- At almost every observation point the joint integrals in time and
source are absolutely convergent. -/
theorem integrable_affineDensity_time_source_ae {d : ℕ} {T : Set ℝ} {a : ℝ → ℝ}
    {f θ : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f)
    (hθm : Measurable θ) (hθ : Integrable θ) (hT : MeasurableSet T)
    (hpos : T ⊆ Ioi 0) (ha : Measurable a) (hai : IntegrableOn a T) :
    ∀ᵐ x ∂volume, Integrable (fun q : ℝ × Vec d => a q.1 * affineDensity f θ q.1 x q.2)
      ((volume.restrict T).prod volume) := by
  let μ : Measure ℝ := volume.restrict T
  let ν : Measure (Vec d) := volume
  have hperm : MeasurePreserving (Prod.map Prod.swap (id : Vec d → Vec d))
      ((ν.prod μ).prod ν) ((μ.prod ν).prod ν) :=
    MeasurePreserving.prod Measure.measurePreserving_swap (MeasurePreserving.id ν)
  have hassoc := measurePreserving_prodAssoc ν μ ν
  have hback : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      Vec d × (ℝ × Vec d) ≃ᵐ (Vec d × ℝ) × Vec d) (ν.prod (μ.prod ν)) ((ν.prod μ).prod ν) :=
    hassoc.symm _
  have h := (hperm.comp hback).integrable_comp_of_integrable
    (integrable_weighted_affineDensity_assoc hfm hf hθm hθ hT hpos ha hai)
  exact h.prod_right_ae

private theorem affineAverage_eq_integral_prod {d : ℕ} {T : Set ℝ} {a : ℝ → ℝ}
    {f θ : Vec d → ℝ} (x : Vec d)
    (h : Integrable (fun q : ℝ × Vec d => a q.1 * affineDensity f θ q.1 x q.2)
      ((volume.restrict T).prod volume)) :
    affineAverage T a f θ x =
      ∫ q : ℝ × Vec d, a q.1 * affineDensity f θ q.1 x q.2 ∂(volume.restrict T).prod volume := by
  rw [integral_prod _ h]
  simp only [affineAverage, integral_const_mul]

/-- The affine average is additive in the source in (L^1). -/
theorem affineAverage_add_ae {d : ℕ} {T : Set ℝ} {a : ℝ → ℝ}
    {f g θ : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f)
    (hgm : Measurable g) (hg : Integrable g) (hθm : Measurable θ) (hθ : Integrable θ)
    (hT : MeasurableSet T) (hpos : T ⊆ Ioi 0) (ha : Measurable a) (hai : IntegrableOn a T) :
    affineAverage T a (f + g) θ =ᵐ[volume] affineAverage T a f θ + affineAverage T a g θ := by
  filter_upwards [integrable_affineDensity_time_source_ae hfm hf hθm hθ hT hpos ha hai,
    integrable_affineDensity_time_source_ae hgm hg hθm hθ hT hpos ha hai] with x hx hy
  have hadd (q : ℝ × Vec d) : a q.1 * affineDensity (f + g) θ q.1 x q.2 =
      a q.1 * affineDensity f θ q.1 x q.2 + a q.1 * affineDensity g θ q.1 x q.2 := by
    simp only [affineDensity, Pi.add_apply]
    ring
  have hxy : Integrable (fun q : ℝ × Vec d => a q.1 * affineDensity (f + g) θ q.1 x q.2)
      ((volume.restrict T).prod volume) := by
    simp_rw [hadd]
    exact hx.add hy
  simp only [Pi.add_apply]
  rw [affineAverage_eq_integral_prod x hxy, affineAverage_eq_integral_prod x hx,
    affineAverage_eq_integral_prod x hy, ← integral_add hx hy]
  exact integral_congr_ae (ae_of_all _ hadd)

/-- The affine average commutes with scalar multiplication of the source. -/
theorem affineAverage_smul {d : ℕ} (T : Set ℝ) (a : ℝ → ℝ)
    (f θ : Vec d → ℝ) (b : ℝ) :
    affineAverage T a (b • f) θ = b • affineAverage T a f θ := by
  have hv (s : ℝ) (x z : Vec d) : affineDensity (b • f) θ s x z = b * affineDensity f θ s x z := by
    simp only [affineDensity, Pi.smul_apply, smul_eq_mul]
    ring
  ext x
  simp only [affineAverage, hv, integral_const_mul, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => mul_left_comm _ _ _

end IsotropicDrift.Foundations.Bogovskii
