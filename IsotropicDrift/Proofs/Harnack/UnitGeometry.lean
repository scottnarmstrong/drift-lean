/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Harnack.Exterior
import IsotropicDrift.Proofs.Harnack.Sublevels
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import PDEFoundation.Measure.AffineVolume
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Unit-scale Harnack cutoff and exterior volume

Transport the conclusions of Section 9 from the original
coordinates. The admissibility of the hierarchy is used in those coordinates.
-/

public section

open PDE PDE.Ch4Infra Set MeasureTheory Filter
open scoped ENNReal Pointwise

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The quotient distance in units of the observation scale. -/
@[expose] noncomputable def harnackUnitCutoff (H : Set (Label d)) (s : ℝ) (x : Vec d) : ℝ :=
  harnackQuotient H (s • x) / s

private theorem smul_mem_eBall_zero_iff {s r : ℝ} (hs : 0 < s) (x : Vec d) :
    s • x ∈ eBall (0 : Vec d) (r * s) ↔ x ∈ eBall 0 r := by
  change vecEuclideanNorm (s • x - 0) < r * s ↔ vecEuclideanNorm (x - 0) < r
  rw [sub_zero, sub_zero, vecEuclideanNorm_smul, abs_of_pos hs, mul_comm r,
    mul_lt_mul_iff_right₀ hs]

private theorem scaled_exterior_half_volume {s : ℝ} (hs : 0 < s) (H : Set (Label d))
    (hVol : ENNReal.ofReal (1 / 2) * volume (eBall (0 : Vec d) (s / 2)) ≤
      volume (eBall (0 : Vec d) (s / 2) \ closure (ballUnion 2.10 H))) :
    ENNReal.ofReal (1 / 2) * volume (eBall (0 : Vec d) (1 / 2)) ≤
      volume (eBall (0 : Vec d) (1 / 2) ∩
        (eBall 0 2 ∩ (fun x : Vec d => s • x) ⁻¹' (closure (ballUnion 2.10 H))ᶜ)) := by
  let B := eBall (0 : Vec d) (1 / 2)
  let O := (closure (ballUnion 2.10 H))ᶜ
  have he : eBall (0 : Vec d) (s / 2) = s • B := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne']
    have hh := smul_mem_eBall_zero_iff (r := 1 / 2) hs (s⁻¹ • x)
    rwa [smul_inv_smul₀ hs.ne', show (1 / 2 : ℝ) * s = s / 2 by ring] at hh
  have hE : eBall (0 : Vec d) (s / 2) \ closure (ballUnion 2.10 H) =
      s • (B ∩ (eBall 0 2 ∩ (fun x : Vec d => s • x) ⁻¹' O)) := by
    ext x
    rw [he, mem_smul_set_iff_inv_smul_mem₀ hs.ne']
    change x ∈ s • B ∧ x ∈ O ↔
      s⁻¹ • x ∈ B ∧ s⁻¹ • x ∈ eBall 0 2 ∧ s • (s⁻¹ • x) ∈ O
    rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne', smul_inv_smul₀ hs.ne']
    exact ⟨fun h => ⟨h.1, (show vecEuclideanNorm (_ - 0) < 1 / 2 from h.1).trans
      (by norm_num), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [hE, he, volume_smul_set_of_nonneg hs.le, volume_smul_set_of_nonneg hs.le,
    mul_left_comm] at hVol
  exact (ENNReal.mul_le_mul_iff_right
    (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hs d))) ENNReal.ofReal_ne_top).mp hVol

/-- The unit-scale cutoff, four inclusions, and exterior half-volume of
Section 9, in the form used by the analytic core. -/
theorem harnack_unit_geometry (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ s : ℝ, 0 < s →
      (∀ β ∈ H, (eBall β.center (2.10 * β.radius) ∩ eBall 0 (2 * s)).Nonempty →
        β.radius ≤ s / 10 ^ 3) →
      let U := eBall (0 : Vec d) 2
      let E := U ∩ (fun x : Vec d => s • x) ⁻¹' (closure (ballUnion 2.10 H))ᶜ
      let ψ := harnackUnitCutoff H s
      EucLip 1 ψ ∧
      (∀ g : ℝ → ℝ, ∀ᵐ x ∂volume.restrict U, x ∉ E → classicalGradient (g ∘ ψ) x = 0) ∧
      (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 / 3 → eBall 0 σ ⊆ {x | ψ x < σ}) ∧
      (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 / 3 → {x | ψ x < σ} ⊆ {x | ψ x ≤ 2 / 3}) ∧
      {x | ψ x ≤ 2 / 3} ⊆ eBall 0 0.9 ∧
      {x | ψ x ≤ 1.42} ⊆ eBall 0 1.87 ∧
      ENNReal.ofReal (1 / 2) * volume (eBall (0 : Vec d) (1 / 2)) ≤
        volume (eBall 0 (1 / 2) ∩ E) := by
  apply ((harnack_quotient_sublevels hd).and (harnack_exterior_half_volume hd)).mono
  intro _ _ _ ⟨hsub, hvol⟩ n H hH s hs hsmall
  obtain ⟨hinner, hsublevel, hshort, hlog⟩ := hsub n H hH s hs hsmall
  have hl := (harnackQuotient_lipschitz_flat hH).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    change |harnackQuotient H (s • x) / s - harnackQuotient H (s • y) / s| ≤ _
    have h := hl (s • x) (s • y)
    rw [one_mul, ← smul_sub, vecEuclideanNorm_smul, abs_of_pos hs, mul_comm s] at h
    rw [← sub_div, abs_div, abs_of_pos hs, one_mul, div_le_iff₀ hs]
    exact h
  · intro g
    let φ : Vec d → ℝ := fun y => g (harnackQuotient H y / s)
    have hφ := classicalGradient_comp_harnackQuotient_eq_zero hH (fun a => g (a / s))
    have hsvol := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) hs.ne'
    have he := ae_mono (Measure.restrict_le_self (s := eBall (0 : Vec d) 2)) (hsvol.ae hφ)
    have ho := isOpen_eBall (0 : Vec d) 2
    filter_upwards [he, ae_restrict_mem ho.measurableSet] with x hx hxU hxE
    have hxcl : s • x ∈ closure (ballUnion 2.10 H) := by
      by_contra hc
      exact hxE ⟨hxU, hc⟩
    have hz : classicalGradient φ (s • x) = 0 := hx hxcl
    funext i
    change classicalGradient (fun y => φ (s • y)) x i = _
    rw [classicalGradient_apply, fderiv_comp_smul, smul_apply,
      ← classicalGradient_apply, hz, Pi.zero_apply, smul_zero]
  · intro σ hσ hσ' x hx
    exact (div_lt_iff₀ hs).mpr (hinner σ hσ hσ' ((smul_mem_eBall_zero_iff hs x).mpr hx))
  · intro σ hσ hσ' x hx
    exact (div_le_iff₀ hs).mpr (hsublevel σ hσ hσ' ((div_lt_iff₀ hs).mp hx))
  · intro x hx
    exact (smul_mem_eBall_zero_iff hs x).mp (hshort ((div_le_iff₀ hs).mp hx))
  · intro x hx
    exact (smul_mem_eBall_zero_iff hs x).mp (hlog ((div_le_iff₀ hs).mp hx))
  · apply scaled_exterior_half_volume hs H
    apply hvol n H hH 0 (s / 2) (by positivity)
    intro β hβ hmeet
    have hsize := hsmall β hβ
      (hmeet.mono (inter_subset_inter_right _ (fun _ hy =>
        (show vecEuclideanNorm (_ - (0 : Vec d)) < s / 2 from hy).trans (by linarith only [hs]))))
    have h := mul_le_mul_of_nonneg_left hsize (by norm_num : (0 : ℝ) ≤ 2.10)
    linarith only [h, hs]

end IsotropicDrift.Construction

end
