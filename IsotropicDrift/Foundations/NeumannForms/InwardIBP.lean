/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardPairing
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Differentiating the test function in the weighted current pairing

Section 8 (`p.sweep`): for smooth compactly supported `g`, `φ`, a smooth compactly supported density `θ`
and a continuous time weight `a`, integration by parts in the source variable gives
`∫ C^a_i(∂_k g) φ = δ_{ik} ∫ A^a(g) φ - ∫ C^{(1-s) a}_i(g) ∂_k φ`.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

/-- Fubini in the three variables `(z, y, s)`: the source variable moves to the inside. -/
theorem integral_integral_integral_swap {H : Vec d → Vec d → ℝ → ℝ}
    (hH : Integrable (fun q : Vec d × Vec d × ℝ => H q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))))) :
    (∫ z, ∫ y, ∫ s in Ioc (0 : ℝ) 1, H z y s) =
      ∫ y, ∫ s in Ioc (0 : ℝ) 1, ∫ z, H z y s := by
  set μ := volume.restrict (Ioc (0 : ℝ) 1) with hμ
  set F : Vec d × Vec d × ℝ → ℝ := fun q => H q.1 q.2.1 q.2.2 with hF
  have e1 : (∫ z, ∫ y, ∫ s in Ioc (0 : ℝ) 1, H z y s) = ∫ q, F q ∂(volume.prod (volume.prod μ)) := by
    rw [integral_prod _ hH]
    apply integral_congr_ae
    filter_upwards [hH.prod_right_ae] with z hz
    exact (integral_prod (fun q : Vec d × ℝ => F (z, q)) hz).symm
  have e2 : (∫ q, F q ∂(volume.prod (volume.prod μ))) =
      ∫ y, ∫ s in Ioc (0 : ℝ) 1, ∫ z, H z y s := by
    rw [integral_prod_symm _ hH]
    exact integral_prod (fun q : Vec d × ℝ => ∫ z, F (z, q)) hH.integral_prod_right
  exact e1.trans e2

/-- Integration by parts in the source variable, for a fixed segment parameter and centre. -/
theorem integral_ibp_segment {g φ : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : Vec d) (s : ℝ) (i k : Fin d) :
    (∫ z, classicalGradient g z k * ((y i - z i) * φ (z + s • (y - z)))) =
      -∫ z, g z * ((if i = k then -φ (z + s • (y - z)) else 0) +
        (y i - z i) * ((1 - s) * classicalGradient φ (z + s • (y - z)) k)) := by
  let u : Vec d → ℝ := fun z => (y i - z i) * φ (z + s • (y - z))
  have hw : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d => z + s • (y - z)) := by fun_prop
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := by
    have : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d => y i - z i) := by fun_prop
    exact this.mul (hφ.comp hw)
  have hdu (z : Vec d) : fderiv ℝ u z (basisVec k) =
      (if i = k then -φ (z + s • (y - z)) else 0) +
        (y i - z i) * ((1 - s) * classicalGradient φ (z + s • (y - z)) k) := by
    have h1 : HasFDerivAt (fun z : Vec d => y i - z i)
        (-(ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) z := by
      have h0 : HasFDerivAt (fun f : Vec d => f i) (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ) z :=
        hasFDerivAt_apply i z
      have := (hasFDerivAt_const (y i) z).sub h0
      convert this using 1
      simp
    have hw' : HasFDerivAt (fun z : Vec d => z + s • (y - z))
        ((1 - s) • ContinuousLinearMap.id ℝ (Vec d)) z := by
      have hid : HasFDerivAt (fun z : Vec d => z) (ContinuousLinearMap.id ℝ (Vec d)) z := hasFDerivAt_id z
      have hc : HasFDerivAt (fun _ : Vec d => y) (0 : Vec d →L[ℝ] Vec d) z := hasFDerivAt_const y z
      have h := hid.add (HasFDerivAt.const_smul (R := ℝ) (hc.sub hid) s)
      convert h using 1
      ext v j
      simp
      ring
    have h2 := ((hφ.differentiable (by simp)) (z + s • (y - z))).hasFDerivAt.comp z hw'
    have h3 := h1.mul h2
    have h4 : fderiv ℝ u z = (y i - z i) • ((fderiv ℝ φ (z + s • (y - z))).comp
        ((1 - s) • ContinuousLinearMap.id ℝ (Vec d))) +
        (φ (z + s • (y - z))) • (-(ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) := h3.fderiv
    rw [h4]
    simp [classicalGradient, basisVec_apply]
    split_ifs <;> ring
  have hgd : Continuous (fun z => fderiv ℝ g z (basisVec k)) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hud : Continuous (fun z => fderiv ℝ u z (basisVec k)) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgdc : HasCompactSupport (fun z => fderiv ℝ g z (basisVec k)) :=
    hgc.fderiv_apply ℝ (basisVec k)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := g) (g := u)
    (v := basisVec k)
    ((hgd.mul hu.continuous).integrable_of_hasCompactSupport hgdc.mul_right)
    ((hg.continuous.mul hud).integrable_of_hasCompactSupport hgc.mul_right)
    ((hg.continuous.mul hu.continuous).integrable_of_hasCompactSupport hgc.mul_right)
    (fun x _ => hg.differentiable (by simp) x) (fun x _ => hu.differentiable (by simp) x)
  simp only [classicalGradient]
  rw [show (fun z => fderiv ℝ g z (basisVec k) * ((y i - z i) * φ (z + s • (y - z)))) =
    fun z => fderiv ℝ g z (basisVec k) * u z from rfl]
  rw [← neg_neg (∫ z, fderiv ℝ g z (basisVec k) * u z), ← h]
  congr 2
  funext z
  rw [hdu z]
  rfl

/-- A continuous function supported over compact sets in `z` and `y` is integrable on `ℝ^d × ℝ^d × (0,1]`. -/
theorem integrable_zys {H : Vec d → Vec d → ℝ → ℝ}
    (hc : Continuous (fun q : Vec d × Vec d × ℝ => H q.1 q.2.1 q.2.2)) {K₁ K₂ : Set (Vec d)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hs : ∀ z y t, H z y t ≠ 0 → z ∈ K₁ ∧ y ∈ K₂) :
    Integrable (fun q : Vec d × Vec d × ℝ => H q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod (volume.restrict (Ioc (0 : ℝ) 1)))) := by
  have e : (volume : Measure (Vec d)).prod ((volume : Measure (Vec d)).prod
      (volume.restrict (Ioc (0 : ℝ) 1))) =
      ((volume : Measure (Vec d)).prod ((volume : Measure (Vec d)).prod
        (volume : Measure ℝ))).restrict (univ ×ˢ (univ ×ˢ Ioc (0 : ℝ) 1)) := by
    have h1 : (volume : Measure (Vec d)).prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) =
        ((volume : Measure (Vec d)).prod (volume : Measure ℝ)).restrict
          (univ ×ˢ Ioc (0 : ℝ) 1) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have h2 : (volume : Measure (Vec d)).prod (((volume : Measure (Vec d)).prod
        (volume : Measure ℝ)).restrict (univ ×ˢ Ioc (0 : ℝ) 1)) =
        ((volume : Measure (Vec d)).prod ((volume : Measure (Vec d)).prod
          (volume : Measure ℝ))).restrict (univ ×ˢ (univ ×ˢ Ioc (0 : ℝ) 1)) := by
      rw [← Measure.prod_restrict (μ := (volume : Measure (Vec d)))
        (ν := (volume : Measure (Vec d)).prod (volume : Measure ℝ)) univ (univ ×ˢ Ioc (0 : ℝ) 1),
        Measure.restrict_univ]
    rw [h1, h2]
  rw [e]
  change IntegrableOn _ _ _
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := K₁ ×ˢ (K₂ ×ˢ Icc (0 : ℝ) 1)) ?_ ?_ ?_
  · exact hc.continuousOn.integrableOn_compact (hK₁.prod (hK₂.prod isCompact_Icc))
  · exact MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_Ioc)
  · rintro ⟨z, y, t⟩ ⟨hT, hnot⟩
    by_contra hne
    obtain ⟨h1, h2⟩ := hs z y t hne
    exact hnot ⟨h1, h2, Ioc_subset_Icc_self hT.2.2⟩

/-- The inner segment integral after the integration by parts. -/
theorem integral_segment_ibp_inner {a : ℝ → ℝ} (ha : Continuous a) {φ : Vec d → ℝ} (i k : Fin d)
    (hφ : Continuous φ) (hψ : Continuous (fun x => classicalGradient φ x k)) (z y : Vec d) :
    (∫ s in Ioc (0 : ℝ) 1, a s * ((if i = k then -φ (z + s • (y - z)) else 0) +
        (y i - z i) * ((1 - s) * classicalGradient φ (z + s • (y - z)) k))) =
      -(if i = k then segInt a φ z y else 0) +
        (y i - z i) * segInt (fun s => (1 - s) * a s) (fun x => classicalGradient φ x k) z y := by
  have hw : Continuous (fun s : ℝ => z + s • (y - z)) := by fun_prop
  have h1 : Continuous (fun s : ℝ => a s * φ (z + s • (y - z))) := ha.mul (hφ.comp hw)
  have h2 : Continuous (fun s : ℝ => (1 - s) * a s * classicalGradient φ (z + s • (y - z)) k) :=
    ((continuous_const.sub continuous_id).mul ha).mul (hψ.comp hw)
  have e1 : (∫ s in Ioc (0 : ℝ) 1, a s * (if i = k then -φ (z + s • (y - z)) else 0)) =
      -(if i = k then segInt a φ z y else 0) := by
    split_ifs
    · simp only [mul_neg, integral_neg, segInt, intervalIntegral.integral_of_le zero_le_one]
    · simp
  have e2 : (∫ s in Ioc (0 : ℝ) 1, a s * ((y i - z i) * ((1 - s) *
      classicalGradient φ (z + s • (y - z)) k))) =
      (y i - z i) * segInt (fun s => (1 - s) * a s) (fun x => classicalGradient φ x k) z y := by
    rw [segInt, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    congr 1
    funext s
    ring
  have i1 : IntegrableOn (fun s => a s * (if i = k then -φ (z + s • (y - z)) else 0)) (Ioc 0 1) := by
    split_ifs
    · have : Continuous (fun s : ℝ => -(a s * φ (z + s • (y - z)))) := by fun_prop
      simpa only [mul_neg] using this.integrableOn_Ioc
    · simp
  have i2 : IntegrableOn (fun s => a s * ((y i - z i) * ((1 - s) *
      classicalGradient φ (z + s • (y - z)) k))) (Ioc 0 1) := by
    have : Continuous (fun s : ℝ => (y i - z i) * ((1 - s) * a s *
        classicalGradient φ (z + s • (y - z)) k)) := continuous_const.mul h2
    refine this.integrableOn_Ioc.congr_fun (fun s _ => by ring) measurableSet_Ioc
  simp_rw [mul_add]
  rw [integral_add i1 i2, e1, e2]

/-- The triple integral after the integration by parts, in terms of the weighted pairings. -/
theorem integral_triple_ibp {a : ℝ → ℝ} (ha : Continuous a)
    (ha1 : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) {θ g φ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (i k : Fin d) :
    (∫ z, ∫ y, ∫ s in Ioc (0 : ℝ) 1, g z * (θ y * (a s * ((if i = k then -φ (z + s • (y - z)) else 0) +
        (y i - z i) * ((1 - s) * classicalGradient φ (z + s • (y - z)) k))))) =
      -(if i = k then ∫ x, affineAverage (Ioc 0 1) a g θ x * φ x else 0) +
        ∫ x, weightedAffineCurrent (fun s => (1 - s) * a s) g θ x i * classicalGradient φ x k := by
  classical
  set a' : ℝ → ℝ := fun s => (1 - s) * a s with ha'def
  have ha'c : Continuous a' := (continuous_const.sub continuous_id).mul ha
  have ha'1 : ∀ s ∈ Ioc (0 : ℝ) 1, |a' s| ≤ 1 := fun s hs => by
    simp only [ha'def, abs_mul]
    have : |1 - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    calc |1 - s| * |a s| ≤ 1 * 1 := mul_le_mul this (ha1 s hs) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  set ψ : Vec d → ℝ := fun x => classicalGradient φ x k with hψdef
  have hψsm : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hψc : HasCompactSupport ψ := hφc.fderiv_apply ℝ (basisVec k)
  obtain ⟨Bφ, hBφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨Bψ, hBψ⟩ := hψsm.continuous.bounded_above_of_compact_support hψc
  have hBφ' : ∀ x, |φ x| ≤ Bφ := fun x => by simpa only [Real.norm_eq_abs] using hBφ x
  have hBψ' : ∀ x, |ψ x| ≤ Bψ := fun x => by simpa only [Real.norm_eq_abs] using hBψ x
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hθyi : Integrable (fun y => θ y * y i) :=
    (hθ.continuous.mul (continuous_apply i)).integrable_of_hasCompactSupport hθc.mul_right
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have hgzi : Integrable (fun z => g z * z i) :=
    (hg.continuous.mul (continuous_apply i)).integrable_of_hasCompactSupport hgc.mul_right
  have hs (z y : Vec d) : (∫ s in Ioc (0 : ℝ) 1, g z * (θ y * (a s * ((if i = k then -φ (z + s • (y - z)) else 0) +
        (y i - z i) * ((1 - s) * classicalGradient φ (z + s • (y - z)) k))))) =
      g z * (θ y * (-(if i = k then segInt a φ z y else 0) + (y i - z i) * segInt a' ψ z y)) := by
    rw [integral_const_mul, integral_const_mul]
    rw [integral_segment_ibp_inner ha i k hφ.continuous hψsm.continuous z y]
  simp_rw [hs]
  have hy (z : Vec d) : (∫ y, g z * (θ y * (-(if i = k then segInt a φ z y else 0) +
      (y i - z i) * segInt a' ψ z y))) =
      g z * (-(if i = k then ∫ y, θ y * segInt a φ z y else 0) +
        ∫ y, θ y * ((y i - z i) * segInt a' ψ z y)) := by
    rw [integral_const_mul]
    congr 1
    have e1 := integrable_inner_segInt ha ha1 hφ.continuous hBφ' hθi z
    have e2 : Integrable (fun y => θ y * ((y i - z i) * segInt a' ψ z y)) := by
      have f1 := integrable_inner_segInt ha'c ha'1 hψsm.continuous hBψ' hθyi z
      have f2 := integrable_inner_segInt ha'c ha'1 hψsm.continuous hBψ' hθi z
      refine (f1.sub (f2.const_mul (z i))).congr (ae_of_all _ fun y => ?_)
      simp only [Pi.sub_apply]
      ring
    have e3 : Integrable (fun y => -(if i = k then θ y * segInt a φ z y else 0)) := by
      split_ifs
      · exact e1.neg
      · simp
    have : ∀ y, θ y * (-(if i = k then segInt a φ z y else 0) + (y i - z i) * segInt a' ψ z y) =
        -(if i = k then θ y * segInt a φ z y else 0) + θ y * ((y i - z i) * segInt a' ψ z y) := by
      intro y; split_ifs <;> ring
    simp_rw [this]
    rw [integral_add e3 e2]
    congr 1
    split_ifs
    · exact integral_neg _
    · simp
  simp_rw [hy]
  have hθm : Measurable θ := hθ.continuous.measurable
  have hgm : Measurable g := hg.continuous.measurable
  have iP : Integrable (fun z => g z * ∫ y, θ y * segInt a φ z y) :=
    hgi.mul_bdd (stronglyMeasurable_integral_inner_segInt ha hφ.continuous hθm).aestronglyMeasurable
      (ae_of_all _ fun z => by
        simpa only [Real.norm_eq_abs] using
          abs_integral_inner_segInt_le ha ha1 hφ.continuous hBφ' hθi z)
  have iQ := integrable_pairing_integrand ha'c ha'1 hgi hθm hθi i hgzi hθyi hψsm.continuous hBψ'
  have iP' : Integrable (fun z => -(if i = k then g z * ∫ y, θ y * segInt a φ z y else 0)) := by
    split_ifs
    · exact iP.neg
    · simp
  have hz (z : Vec d) : g z * (-(if i = k then ∫ y, θ y * segInt a φ z y else 0) +
      ∫ y, θ y * ((y i - z i) * segInt a' ψ z y)) =
      -(if i = k then g z * ∫ y, θ y * segInt a φ z y else 0) +
        g z * ∫ y, θ y * ((y i - z i) * segInt a' ψ z y) := by
    split_ifs <;> ring
  simp_rw [hz]
  rw [integral_add iP' iQ]
  congr 1
  · split_ifs
    · rw [integral_neg, integral_affineAverage_mul_segInt ha hgm hgi hθm hθi hφ.continuous hBφ']
    · simp
  · exact (integral_weightedAffineCurrent_mul ha'c ha'1 hgm hgi hθm hθi i hgzi hθyi
      hψsm.continuous hBψ').symm

/-- **Weak form of the commutation of the inward current with a derivative.** For smooth compactly
supported `g`, `φ` and `θ`, and a continuous weight `a` with `|a| ≤ 1` on `(0,1]`,
`∫ C^a_i(∂_k g) φ = δ_{ik} ∫ A^a(g) φ - ∫ C^{(1-s)a}_i(g) ∂_k φ`. -/
theorem integral_weightedAffineCurrent_gradient_mul {a : ℝ → ℝ} (ha : Continuous a)
    (ha1 : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) {θ g φ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (i k : Fin d) :
    (∫ x, weightedAffineCurrent a (fun z => classicalGradient g z k) θ x i * φ x) =
      (if i = k then ∫ x, affineAverage (Ioc 0 1) a g θ x * φ x else 0) -
        ∫ x, weightedAffineCurrent (fun s => (1 - s) * a s) g θ x i * classicalGradient φ x k := by
  classical
  set f : Vec d → ℝ := fun z => classicalGradient g z k with hfdef
  have hfsm : ContDiff ℝ (⊤ : ℕ∞) f :=
    (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hfc : HasCompactSupport f := hgc.fderiv_apply ℝ (basisVec k)
  obtain ⟨Bφ, hBφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hBφ' : ∀ x, |φ x| ≤ Bφ := fun x => by simpa only [Real.norm_eq_abs] using hBφ x
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hθyi : Integrable (fun y => θ y * y i) :=
    (hθ.continuous.mul (continuous_apply i)).integrable_of_hasCompactSupport hθc.mul_right
  have hfi : Integrable f := hfsm.continuous.integrable_of_hasCompactSupport hfc
  have hfzi : Integrable (fun z => f z * z i) :=
    (hfsm.continuous.mul (continuous_apply i)).integrable_of_hasCompactSupport hfc.mul_right
  have hpair := integral_weightedAffineCurrent_mul ha ha1 hfsm.continuous.measurable hfi
    hθ.continuous.measurable hθi i hfzi hθyi hφ.continuous hBφ'
  rw [hpair]
  set H₁ : Vec d → Vec d → ℝ → ℝ := fun z y s =>
    f z * (θ y * ((y i - z i) * (a s * φ (z + s • (y - z))))) with hH₁
  set H₂ : Vec d → Vec d → ℝ → ℝ := fun z y s => g z * (θ y * (a s * ((if i = k then -φ (z + s • (y - z)) else 0) +
        (y i - z i) * ((1 - s) * classicalGradient φ (z + s • (y - z)) k)))) with hH₂
  have e1 : (∫ z, f z * ∫ y, θ y * ((y i - z i) * segInt a φ z y)) =
      ∫ z, ∫ y, ∫ s in Ioc (0 : ℝ) 1, H₁ z y s := by
    congr 1
    funext z
    rw [← integral_const_mul]
    congr 1
    funext y
    simp only [hH₁, segInt, intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  rw [e1]
  have hψc : Continuous (fun x => classicalGradient φ x k) :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const |>.continuous
  have hcf := hfsm.continuous
  have hcθ := hθ.continuous
  have hcg := hg.continuous
  have hcφ := hφ.continuous
  have hint1 : Integrable (fun q : Vec d × Vec d × ℝ => H₁ q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod (volume.restrict (Ioc (0 : ℝ) 1)))) := by
    refine integrable_zys ?_ hfc.isCompact hθc.isCompact ?_
    · simp only [hH₁]
      fun_prop
    · intro z y t h
      simp only [hH₁] at h
      refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
      · intro hz; apply h; rw [hz]; simp
      · intro hy; apply h; rw [hy]; simp
  have hint2 : Integrable (fun q : Vec d × Vec d × ℝ => H₂ q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod (volume.restrict (Ioc (0 : ℝ) 1)))) := by
    refine integrable_zys ?_ hgc.isCompact hθc.isCompact ?_
    · simp only [hH₂]
      by_cases hik : i = k
      · simp only [hik, ite_true]; fun_prop
      · simp only [hik, ite_false]; fun_prop
    · intro z y t h
      simp only [hH₂] at h
      refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
      · intro hz; apply h; rw [hz]; simp
      · intro hy; apply h; rw [hy]; simp
  rw [integral_integral_integral_swap hint1]
  have hin (y : Vec d) (t : ℝ) : (∫ z, H₁ z y t) = -∫ z, H₂ z y t := by
    have hib := integral_ibp_segment hg hgc hφ y t i k
    have h1 : (∫ z, H₁ z y t) = (θ y * a t) *
        ∫ z, classicalGradient g z k * ((y i - z i) * φ (z + t • (y - z))) := by
      rw [← integral_const_mul]
      congr 1
      funext z
      simp only [hH₁, hfdef]
      ring
    have h2 : (∫ z, H₂ z y t) = (θ y * a t) * ∫ z, g z * ((if i = k then -φ (z + t • (y - z)) else 0) +
        (y i - z i) * ((1 - t) * classicalGradient φ (z + t • (y - z)) k)) := by
      rw [← integral_const_mul]
      congr 1
      funext z
      simp only [hH₂]
      ring
    rw [h1, h2, hib]
    ring
  simp_rw [hin, integral_neg]
  rw [← integral_integral_integral_swap hint2]
  have h3 := integral_triple_ibp ha ha1 hθ hθc hg hgc hφ hφc i k
  have h4 : (∫ z, ∫ y, ∫ s in Ioc (0 : ℝ) 1, H₂ z y s) = _ := h3
  rw [h4]
  ring

end IsotropicDrift.Foundations.NeumannForms
