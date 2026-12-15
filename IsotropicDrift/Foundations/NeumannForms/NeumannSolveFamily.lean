/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.NeumannSolve
import IsotropicDrift.Foundations.NeumannForms.CenteredSobolevExponents
import IsotropicDrift.Foundations.Neumann.Round

/-!
# The mean-zero Neumann solve on balls and the four round shells

Section 8 (`p.clearing`, tools): for `s > 1`, `2 ≤ q < ∞`, `1/s - 1/q ≤ 1/d`, a mean-zero
`F ∈ L^s(S)` on a ball or one of the four round shells `S` of size `b` has a mean-zero Neumann solution
`w` of `-Δw = F`, and `‖𝒩F‖_{𝕃^q(S)} = ‖∇w‖_{𝕃^q(S)} ≤ C b ‖F‖_{𝕃^s(S)}` with `C = C(d, s, q)`.
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

/-- The two descriptions of a round shell agree. -/
private theorem roundAnnulus_eq (z : Vec d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsotropicDrift.Foundations.roundAnnulus z a b = Neumann.roundAnnulus z a b := by
  ext x
  rw [IsotropicDrift.Foundations.mem_roundAnnulus ha hb]
  exact Iff.rfl

theorem NeumannSolve.mono {U : Set (Vec d)} {s q K K' : ℝ} (h : NeumannSolve U s q K) (hK : K ≤ K') :
    NeumannSolve U s q K' := fun F hF hF0 => by
  obtain ⟨h1, h2⟩ := h F hF hF0
  refine ⟨h1, fun w hw => ?_⟩
  obtain ⟨hG, hb⟩ := h2 w hw
  exact ⟨hG, hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hK) _)⟩

/-- **The mean-zero Neumann solve.** -/
theorem exists_neumannSolve (hd : 2 ≤ d) {s q : ℝ} (hs : 1 < s) (hq : 2 ≤ q)
    (hsq : s⁻¹ - q⁻¹ ≤ (d : ℝ)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      NeumannSolve (euclideanBall z R) s q (C * R) ∧
        ∀ ab ∈ shellTemplates, NeumannSolve (Neumann.roundAnnulus z (R * ab.1) (R * ab.2)) s q (C * R) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < q / (q - 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hq2 : q / (q - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have ht0 : 0 < s / (s - 1) := div_pos (by linarith) (by linarith)
  have hrt : (q / (q - 1))⁻¹ - (d : ℝ)⁻¹ ≤ (s / (s - 1))⁻¹ := by
    have h1 : (q / (q - 1))⁻¹ = 1 - q⁻¹ := by field_simp
    have h2 : (s / (s - 1))⁻¹ = 1 - s⁻¹ := by field_simp
    rw [h1, h2]; linarith
  obtain ⟨CP, hCP, hP⟩ := exists_fluxBound_fixed hd q hq
  obtain ⟨Kb, hKb, hb⟩ := exists_centeredSobolev_euclideanBall_of_exponents hd hq1 hq2 ht0 hrt
  have hsh : ∀ ab : ℝ × ℝ, ab ∈ shellTemplates → ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      CenteredSobolev (IsotropicDrift.Foundations.roundAnnulus z (R * ab.1) (R * ab.2)) (ENNReal.ofReal (q / (q - 1)))
        (ENNReal.ofReal (s / (s - 1))) (ENNReal.ofReal R * K) := by
    intro ab hab
    have hlt : 0 < ab.1 ∧ ab.1 < ab.2 := by
      simp only [shellTemplates, Finset.mem_insert, Finset.mem_singleton] at hab
      rcases hab with rfl | rfl | rfl | rfl <;> norm_num
    exact exists_centeredSobolev_roundAnnulus_of_exponents hd hlt.1 hlt.2 hq1 hq2 ht0 hrt
  choose! K hK hKs using hsh
  let Kt : ℝ≥0∞ := Kb + ∑ ab ∈ shellTemplates, K ab
  have hKt : Kt ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hKb, ENNReal.sum_ne_top.mpr fun ab hab => hK ab hab⟩
  refine ⟨CP * Kt.toReal, mul_nonneg hCP ENNReal.toReal_nonneg, fun z R hR => ?_⟩
  have hconst (K' : ℝ≥0∞) : CP * (ENNReal.ofReal R * K').toReal = CP * K'.toReal * R := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le]; ring
  have hKtR : (ENNReal.ofReal R * Kb ≤ ENNReal.ofReal R * Kt) :=
    mul_le_mul_right (le_self_add) _
  refine ⟨?_, fun ab hab => ?_⟩
  · have hbpos := volume_euclideanBall_pos z hR
    have hbfin := (isOpenBoundedConvexDomain_euclideanBall z hR).volume_lt_top
    have h : NeumannSolve (euclideanBall z R) s q (CP * (ENNReal.ofReal R * Kt).toReal) :=
      NeumannSolve.of_centered hbpos hbfin hs hq
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKt) ((hb z hR).mono hKtR) hCP (hP z hR).1
      (fun G hG => by
        obtain ⟨u, hu, hw, -⟩ := exists_weakSolution_on_euclideanBall z hR (f := 0) MemLp.zero
          (by simp [MeanZeroOn]) hG
        exact ⟨u, hu, hw⟩)
    rw [hconst] at h
    exact h
  · have hlt : 0 < ab.1 ∧ ab.1 < ab.2 := by
      simp only [shellTemplates, Finset.mem_insert, Finset.mem_singleton] at hab
      rcases hab with rfl | rfl | rfl | rfl <;> norm_num
    have hKle : K ab ≤ Kt :=
      le_add_left (Finset.single_le_sum (f := K) (fun _ _ => zero_le) hab)
    have heq := roundAnnulus_eq z (mul_pos hR hlt.1).le (mul_pos hR (hlt.1.trans hlt.2))
    have hpos : 0 < volume (Neumann.roundAnnulus z (R * ab.1) (R * ab.2)) := by
      rw [← heq]
      exact IsotropicDrift.Foundations.volume_roundAnnulus_pos (by omega) z (mul_pos hR hlt.1).le
        (mul_lt_mul_of_pos_left hlt.2 hR)
    have hfin : volume (Neumann.roundAnnulus z (R * ab.1) (R * ab.2)) < ∞ := by
      rw [← heq]
      exact IsotropicDrift.Foundations.volume_roundAnnulus_lt_top z _
        (mul_pos hR (hlt.1.trans hlt.2)).le
    have h : NeumannSolve (Neumann.roundAnnulus z (R * ab.1) (R * ab.2)) s q
        (CP * (ENNReal.ofReal R * Kt).toReal) :=
      NeumannSolve.of_centered hpos hfin hs hq
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKt)
      (by
        have := (hKs ab hab z hR).mono (mul_le_mul_right hKle (ENNReal.ofReal R))
        rwa [roundAnnulus_eq z (mul_pos hR hlt.1).le (mul_pos hR (hlt.1.trans hlt.2))] at this) hCP ((hP z hR).2 ab hab)
      (fun G hG => by
        obtain ⟨C, -, hsol⟩ := exists_weakSolution_on_scaled_roundAnnulus hd hlt.1 hlt.2
        obtain ⟨u, hu, hw, -⟩ := hsol z R hR (f := 0) MemLp.zero (by simp [MeanZeroOn]) hG
        exact ⟨u, hu, hw⟩)
    rw [hconst] at h
    exact h

end IsotropicDrift.Foundations.NeumannForms
