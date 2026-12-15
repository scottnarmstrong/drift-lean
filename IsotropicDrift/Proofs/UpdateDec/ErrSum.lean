/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDec.ErrGen
public import IsotropicDrift.Proofs.UpdateDec.Norms
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import IsotropicDrift.Proofs.UpdateBoundsA.Facts
import IsotropicDrift.Proofs.UpdateBoundsA.Bounds

/-!
# `hdec`: the sum of the errors over all generations

`p.update`, Step 7 (Section 11). With `S = 2 Σ_g sup_D ‖ℰ_{g,D}‖`:

* a.e. `‖Σᶠ_{D ∈ PG_g} ℰ_{g,D}‖ ≤ (decGen g).toReal`, as the balls of one generation are disjoint
  (`dec_finsum_norm_le`);
* `‖S‖_{L^{2d}(W)} ≤ 2 (n - 8) K ‖Δb‖_{L^{2d}(W^+)}` (`dec_S_eLpNorm`), by Minkowski over the
  generations and `dec_gen_lintegral` for each.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {dat : UpdateData d} {n : ℕ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d}

/-- The majorant `S = 2 Σ_{g < n-8} sup_D ‖ℰ_{g,D}‖` of `Σ_g 𝔥_{>g} Σ_D ℰ_{g,D}` (Section 11). -/
@[expose] noncomputable def decS (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (y : Vec d) : ℝ :=
  2 * ∑ g ∈ Finset.range (n - 8), (decGen p dat n Pm st ω g y).toReal

theorem decS_nonneg (y : Vec d) : 0 ≤ decS p dat n Pm st ω y :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

/-- **The sum of the errors of one generation is bounded by the supremum**: a.e. at most one error
of the generation is nonzero, as their balls are disjoint. -/
theorem dec_finsum_norm_le (hG : UpdResGeom p n st) {g : ℕ} 
    (hdisj : ∀ D ∈ passSet p n Pm st ω g, ∀ D' ∈ passSet p n Pm st ω g, D ≠ D' →
      Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
        (eBall D'.rootCenter (1.8 * D'.rootRadius)))
    (hEsupp : ∀ D ∈ passSet p n Pm st ω g, ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).E y = 0) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      vecEuclideanNorm (∑ᶠ D ∈ passSet p n Pm st ω g, (dat.nl g D).E y) ≤
        (decGen p dat n Pm st ω g y).toReal := by
  classical
  have : Countable ↥(passSet p n Pm st ω g) :=
    (hG.countable_holes.mono (passSet_subset_holes g)).to_subtype
  have hall : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ D : ↥(passSet p n Pm st ω g),
      y ∉ eBall D.1.rootCenter (1.65 * D.1.rootRadius) → (dat.nl g D.1).E y = 0 :=
    ae_all_iff.mpr fun D => hEsupp D.1 D.2
  filter_upwards [hall] with y hy
  have hR : ∀ D ∈ passSet p n Pm st ω g, 0 < D.rootRadius := fun D hD =>
    (hG.hole D (passSet_subset_holes g hD)).2.2.1
  by_cases hex : ∃ D₀ : ↥(passSet p n Pm st ω g),
      y ∈ eBall D₀.1.rootCenter (1.65 * D₀.1.rootRadius)
  · obtain ⟨D₀, hD₀⟩ := hex
    have hother : ∀ D : ↥(passSet p n Pm st ω g), D ≠ D₀ → (dat.nl g D.1).E y = 0 := by
      intro D hne
      refine hy D fun hyD => ?_
      have hne' : D.1 ≠ D₀.1 := fun h => hne (Subtype.ext h)
      exact Set.disjoint_left.mp (hdisj D.1 D.2 D₀.1 D₀.2 hne')
        (eBall_mul_mono (by norm_num) (by norm_num) hyD)
        (eBall_mul_mono (by norm_num) (by norm_num) hD₀)
    have hsum : ∑ᶠ D ∈ passSet p n Pm st ω g, (dat.nl g D).E y = (dat.nl g D₀.1).E y := by
      rw [← finsum_subtype_eq_finsum_cond (f := fun D => (dat.nl g D).E y)]
      rw [finsum_eq_single _ D₀ hother]
    have hsup : decGen p dat n Pm st ω g y =
        ENNReal.ofReal (vecEuclideanNorm ((dat.nl g D₀.1).E y)) := by
      refine le_antisymm (iSup_le fun D => ?_) (le_iSup (fun D : ↥(passSet p n Pm st ω g) =>
        ENNReal.ofReal (vecEuclideanNorm ((dat.nl g D.1).E y))) D₀)
      by_cases hD : D = D₀
      · rw [hD]
      · rw [hother D hD, vecEuclideanNorm_eq_zero_iff.mpr rfl, ENNReal.ofReal_zero]
        exact zero_le
    rw [hsum, hsup, ENNReal.toReal_ofReal (vecEuclideanNorm_nonneg _)]
  · push Not at hex
    have h0 : ∀ D : ↥(passSet p n Pm st ω g), (dat.nl g D.1).E y = 0 := fun D => hy D (hex D)
    have hsum : ∑ᶠ D ∈ passSet p n Pm st ω g, (dat.nl g D).E y = 0 := by
      refine finsum_mem_eq_zero_of_forall_eq_zero fun D hD => h0 ⟨D, hD⟩
    rw [hsum, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact ENNReal.toReal_nonneg

/-- Each generation: `‖(decGen g).toReal‖_{L^{2d}(W)} ≤ K ‖Δb‖_{L^{2d}(W^+)}`. -/
theorem dec_gen_eLpNorm (hd : 0 < d) (hG : UpdResGeom p n st)
    (hrad : ∀ D ∈ holes p st.labels, D.rootRadius ≤ p.S.r n / 4) {g : ℕ} {Kc : ℝ}
    (hEm : ∀ D ∈ passSet p n Pm st ω g,
      AEMeasurable (fun y => vecEuclideanNorm ((dat.nl g D).E y)) volume)
    (hEsupp : ∀ D ∈ passSet p n Pm st ω g, ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).E y = 0)
    (hEnorm : ∀ D ∈ passSet p n Pm st ω g,
      ∫⁻ y, ENNReal.ofReal (vecEuclideanNorm ((dat.nl g D).E y)) ^ ((2 * d : ℕ) : ℝ) ≤
        ENNReal.ofReal Kc ^ ((2 * d : ℕ) : ℝ) *
          ∫⁻ y in D.carrier, ENNReal.ofReal (vecEuclideanNorm (deltaB p n ω y)) ^ ((2 * d : ℕ) : ℝ))
    (x : Vec d) (T : ℝ)
    (hΔ : AEStronglyMeasurable (fun y => vecEuclideanNorm (deltaB p n ω y))
      (volume.restrict (cube x (T + 4 * p.S.r n)))) :
    eLpNorm (fun y => (decGen p dat n Pm st ω g y).toReal) ((2 * d : ℕ) : ℝ≥0∞)
        (volume.restrict (cube x T)) ≤
      ENNReal.ofReal Kc * eLpNorm (fun y => vecEuclideanNorm (deltaB p n ω y))
        ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict (cube x (T + 4 * p.S.r n))) := by
  have hq : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide) hd
  have hmeas : AEMeasurable (fun y => decGen p dat n Pm st ω g y) volume := by
    have : Countable ↥(passSet p n Pm st ω g) :=
      (hG.countable_holes.mono (passSet_subset_holes g)).to_subtype
    exact AEMeasurable.iSup fun D => (hEm D.1 D.2).ennreal_ofReal
  have hmeas' : AEStronglyMeasurable (fun y => (decGen p dat n Pm st ω g y).toReal)
      (volume.restrict (cube x T)) :=
    (hmeas.ennreal_toReal.aestronglyMeasurable).restrict
  refine dec_eLpNorm_le_of_lintegral hd hmeas' (fun y => ENNReal.toReal_nonneg) ?_
  have hl := dec_gen_lintegral hG hrad hd hEm hEsupp hEnorm x T
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← dec_lintegral_eq_pow hd hΔ
    (fun y => vecEuclideanNorm_nonneg _)]
  refine le_trans (lintegral_mono fun y => ?_) hl
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hq.le

/-- **The `L^{2d}` bound on the sum of the errors** (Section 11):
`‖S‖_{L^{2d}(W)} ≤ 2 (n-8) K ‖Δb‖_{L^{2d}(W^+)}`. -/
theorem dec_S_eLpNorm (hd : 0 < d) (hG : UpdResGeom p n st)
    (hrad : ∀ D ∈ holes p st.labels, D.rootRadius ≤ p.S.r n / 4) {Kc : ℝ}
    (hEm : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g,
      AEMeasurable (fun y => vecEuclideanNorm ((dat.nl g D).E y)) volume)
    (hEsupp : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g, ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).E y = 0)
    (hEnorm : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g,
      ∫⁻ y, ENNReal.ofReal (vecEuclideanNorm ((dat.nl g D).E y)) ^ ((2 * d : ℕ) : ℝ) ≤
        ENNReal.ofReal Kc ^ ((2 * d : ℕ) : ℝ) *
          ∫⁻ y in D.carrier, ENNReal.ofReal (vecEuclideanNorm (deltaB p n ω y)) ^ ((2 * d : ℕ) : ℝ))
    (x : Vec d) (T : ℝ)
    (hΔ : AEStronglyMeasurable (fun y => vecEuclideanNorm (deltaB p n ω y))
      (volume.restrict (cube x (T + 4 * p.S.r n)))) :
    eLpNorm (decS p dat n Pm st ω) ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict (cube x T)) ≤
      ENNReal.ofReal (2 * ((n - 8 : ℕ) : ℝ) * Kc) *
        eLpNorm (fun y => vecEuclideanNorm (deltaB p n ω y)) ((2 * d : ℕ) : ℝ≥0∞)
          (volume.restrict (cube x (T + 4 * p.S.r n))) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  set Eb := eLpNorm (fun y => vecEuclideanNorm (deltaB p n ω y)) ((2 * d : ℕ) : ℝ≥0∞)
    (volume.restrict (cube x (T + 4 * p.S.r n))) with hEb
  have hS : decS p dat n Pm st ω =
      (2 : ℝ) • ∑ g ∈ Finset.range (n - 8), fun y => (decGen p dat n Pm st ω g y).toReal := by
    funext y
    simp [decS, Finset.sum_apply]
  rw [hS, eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum := eLpNorm_sum_le (μ := volume.restrict (cube x T))
    (s := Finset.range (n - 8))
    (f := fun g y => (decGen p dat n Pm st ω g y).toReal) hp1
  have hterm : ∀ g ∈ Finset.range (n - 8),
      eLpNorm (fun y => (decGen p dat n Pm st ω g y).toReal) ((2 * d : ℕ) : ℝ≥0∞)
        (volume.restrict (cube x T)) ≤ ENNReal.ofReal Kc * Eb := fun g hg =>
    dec_gen_eLpNorm hd hG hrad (hEm g (Finset.mem_range.mp hg)) (hEsupp g (Finset.mem_range.mp hg))
      (hEnorm g (Finset.mem_range.mp hg)) x T hΔ
  calc ENNReal.ofReal 2 * eLpNorm (∑ g ∈ Finset.range (n - 8), fun y =>
        (decGen p dat n Pm st ω g y).toReal) ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict (cube x T))
      ≤ ENNReal.ofReal 2 * ∑ g ∈ Finset.range (n - 8), ENNReal.ofReal Kc * Eb := by
        gcongr
        exact hsum.trans (Finset.sum_le_sum hterm)
    _ = ENNReal.ofReal (2 * ((n - 8 : ℕ) : ℝ) * Kc) * Eb := by
        have hN : (0 : ℝ) ≤ 2 * ((n - 8 : ℕ) : ℝ) := by positivity
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul hN,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_natCast]
        ring

end IsotropicDrift.Construction

end
