/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.CurrentCutoff

/-!
# Mean-zero scalar splitting for the overlap correction
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem eLpNorm_one_le_of_compact {d : ℕ} {K : Set (Vec d)} (_hK : IsCompact K)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume) (hs : Function.support f ⊆ K)
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm f 1 volume ≤ eLpNorm f q volume * volume K ^ (1 - 1 / q.toReal) := by
  rw [← eLpNorm_restrict_eq_of_support_subset hf hs (p := (1 : ℝ≥0∞)),
    ← eLpNorm_restrict_eq_of_support_subset hf hs (p := q)]
  simpa only [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf.restrict

/-- Partition a mean-zero scalar source, transferring its lost mass by
one fixed probability density in the overlap. -/
theorem exists_meanZero_attachment_split {d : ℕ} {A B K : Set (Vec d)}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : (A ∩ B).Nonempty) (hK : IsCompact K) (hKU : K ⊆ A ∪ B)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    ∃ K₁ K₂ : Set (Vec d), IsCompact K₁ ∧ IsCompact K₂ ∧ K₁ ⊆ A ∧ K₂ ⊆ B ∧
      ∃ C₁ C₂ : ℝ≥0∞, C₁ < ⊤ ∧ C₂ < ⊤ ∧
      ∀ {f : Vec d → ℝ}, Measurable f → tsupport f ⊆ K → MemLp f q volume →
        (∫ x, f x) = 0 →
        ∃ f₁ f₂ : Vec d → ℝ, (∀ x, f₁ x + f₂ x = f x) ∧
          Measurable f₁ ∧ Measurable f₂ ∧ tsupport f₁ ⊆ K₁ ∧ tsupport f₂ ⊆ K₂ ∧
          (∫ x, f₁ x) = 0 ∧ (∫ x, f₂ x) = 0 ∧ MemLp f₁ q volume ∧ MemLp f₂ q volume ∧
          eLpNorm f₁ q volume ≤ C₁ * eLpNorm f q volume ∧
          eLpNorm f₂ q volume ≤ C₂ * eLpNorm f q volume := by
  obtain ⟨χ, hχ, hχc, hχA, hχB, _⟩ := exists_attachment_cutoff hK hA hB hKU
  obtain ⟨θ, hθ, hθc, hθAB, _, hθone⟩ := exists_smooth_probability_density (hA.inter hB) hAB
  let K₁ := (K ∩ tsupport χ) ∪ tsupport θ
  let K₂ := (K ∩ tsupport (fun x => 1 - χ x)) ∪ tsupport θ
  have hK₁ : IsCompact K₁ := (hK.inter_right isClosed_closure).union hθc.isCompact
  have hK₂ : IsCompact K₂ := (hK.inter_right isClosed_closure).union hθc.isCompact
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have hθp : MemLp θ q volume := hθ.continuous.memLp_of_hasCompactSupport hθc
  let V := volume K ^ (1 - 1 / q.toReal)
  have hV : V < ⊤ := by
    have hqt₁ : (1 : ℝ) ≤ q.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hqt hq
    exact ENNReal.rpow_lt_top_of_nonneg (by
      have := (div_le_one (zero_lt_one.trans_le hqt₁)).2 hqt₁
      linarith) hK.measure_lt_top.ne
  let M₁ := ENNReal.ofReal M
  let C := M₁ * V * eLpNorm θ q volume
  have hC : C < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV) hθp.eLpNorm_lt_top
  refine ⟨K₁, K₂, hK₁, hK₂, union_subset hχA (hθAB.trans inter_subset_left),
    union_subset hχB (hθAB.trans inter_subset_right), M₁ + C, 1 + M₁ + C, ?_, ?_, ?_⟩
  · exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hC⟩
  · exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩, hC⟩
  intro f hfm hfs hfp hfzero
  let P : Vec d → ℝ := fun x => χ x * f x
  let Q : Vec d → ℝ := fun x => (1 - χ x) * f x
  let m := ∫ x, P x
  let T : Vec d → ℝ := m • θ
  let N := eLpNorm f q volume
  have hN := hfp.eLpNorm_lt_top
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hPm : Measurable P := hχ.continuous.measurable.mul hfm
  have hQm : Measurable Q := (measurable_const.sub hχ.continuous.measurable).mul hfm
  have hTm : Measurable T := hθ.continuous.measurable.const_smul m
  have hPb : eLpNorm P q volume ≤ M₁ * N := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hPm.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖χ x * f x‖ ≤ M * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hQb : eLpNorm Q q volume ≤ (1 + M₁) * N := by
    rw [show 1 + M₁ = ENNReal.ofReal (1 + M) by rw [ENNReal.ofReal_add zero_le_one hM₀, ENNReal.ofReal_one]]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hQm.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖(1 - χ x) * f x‖ ≤ (1 + M) * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (by simpa only [norm_one] using add_le_add_right (hM x) 1)) (norm_nonneg _)
  have hPp : MemLp P q volume := hPb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN)
  have hPs : tsupport P ⊆ K ∩ tsupport χ :=
    subset_inter (tsupport_mul_subset_right.trans hfs) tsupport_mul_subset_left
  have hQs : tsupport Q ⊆ K ∩ tsupport (fun x => 1 - χ x) :=
    subset_inter (tsupport_mul_subset_right.trans hfs) tsupport_mul_subset_left
  have hPnorm := eLpNorm_one_le_of_compact hK hPm.aestronglyMeasurable
    ((subset_tsupport P).trans (hPs.trans inter_subset_left)) hq
  have hPi : Integrable P := memLp_one_iff_integrable.mp
    (hPnorm.trans_lt (ENNReal.mul_lt_top hPp.eLpNorm_lt_top hV))
  have hmNorm : ‖m‖ₑ ≤ M₁ * N * V :=
    ((enorm_integral_le_lintegral_enorm P).trans (by
      rw [← eLpNorm_one_eq_lintegral_enorm hPm.aestronglyMeasurable]
      exact hPnorm)).trans (mul_le_mul_left hPb _)
  have hTb : eLpNorm T q volume ≤ C * N := by
    dsimp only [T, C]
    rw [eLpNorm_const_smul]
    exact (mul_le_mul_left hmNorm _).trans_eq (by ac_rfl)
  have hfs' : Function.support f ⊆ K := (subset_tsupport _).trans hfs
  have hfI : Integrable f := memLp_one_iff_integrable.mp
    ((eLpNorm_one_le_of_compact hK hfm.aestronglyMeasurable hfs' hq).trans_lt
      (ENNReal.mul_lt_top hN hV))
  have hQP : Q = f - P := by
    funext x
    change (1 - χ x) * f x = f x - χ x * f x
    ring
  have hQi : Integrable Q := hQP.symm ▸ hfI.sub hPi
  have hTi : Integrable T := hθi.const_mul m
  have hTint : (∫ x, T x) = m := by
    simp only [T, Pi.smul_apply, smul_eq_mul, integral_const_mul, hθone, mul_one]
  have hTs : tsupport T ⊆ tsupport θ :=
    tsupport_smul_subset_right (f := fun _ => m) (g := θ)
  have hTns : tsupport (-T) ⊆ tsupport θ := by rwa [tsupport_neg]
  have h₁s : tsupport (P - T) ⊆ K₁ := by
    rw [sub_eq_add_neg]
    exact tsupport_add_subset_closed (hK.isClosed.inter isClosed_closure) isClosed_closure hPs hTns
  have h₂s : tsupport (Q + T) ⊆ K₂ :=
    tsupport_add_subset_closed (hK.isClosed.inter isClosed_closure) isClosed_closure hQs hTs
  have h₁b : eLpNorm (P - T) q volume ≤ (M₁ + C) * N := by
    rw [add_mul]
    exact (eLpNorm_sub_le hq).trans (add_le_add hPb hTb)
  have h₂b : eLpNorm (Q + T) q volume ≤ (1 + M₁ + C) * N := by
    rw [add_mul]
    exact (eLpNorm_add_le hq).trans (add_le_add hQb hTb)
  refine ⟨P - T, Q + T, ?_, hPm.sub hTm, hQm.add hTm, h₁s, h₂s, ?_, ?_,
    h₁b.trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hC⟩) hN),
    h₂b.trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩, hC⟩) hN),
    h₁b, h₂b⟩
  · intro x
    rw [hQP]
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  · change (∫ x, P x - T x) = 0
    rw [integral_sub hPi hTi, hTint, sub_self]
  · change (∫ x, Q x + T x) = 0
    rw [integral_add hQi hTi, hQP]
    change (∫ x, f x - P x) + (∫ x, T x) = 0
    rw [integral_sub hfI hPi, hTint, sub_add_cancel, hfzero]

end IsotropicDrift.Foundations.DeRham
