/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.ScaledGradientProjection

/-!
# The Neumann flux projection on balls and round shells

Section 8 (`p.clearing`, tools): on a ball or on one of the four round shells of ratios
`1.60/1.10`, `2`, `9/7`, `3.58/3.30`, the weak Neumann projection `Y ↦ ∇w`,
`∫ ∇w · ∇φ = ∫ Y · ∇φ`, is bounded on `L^q` with one constant for all of them, for each of the exponents
`2`, `2d`, `4d`, `8d`, `6d/(2d-3)` (the exponents `≥ 2` used in Section 8). The exponent `(4d)'`
is in `FluxProjectionDual`.

Wrapper over `Neumann.ScaledGradientProjection`.
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

/-- `‖∇w‖_{L^p(U)} ≤ C ‖Y‖_{L^p(U)}` for the weak Neumann projection `∇w` of every
`Y ∈ L^p(U)`: `∫ ∇w · ∇φ = ∫ Y · ∇φ` for all `φ ∈ H¹(U)`. -/
def FluxBound (U : Set (Vec d)) (p C : ℝ) : Prop :=
  ∀ (w : H1Function U) {Y : Vec d → Vec d} (_ : IsWeakSolution w 0 Y)
    (hY : GradMemLpOn U (ENNReal.ofReal p) Y),
    ∃ hG : GradMemLpOn U (ENNReal.ofReal p) w.grad,
      ‖hG.toHilbertVectorLp‖ ≤ C * ‖hY.toHilbertVectorLp‖

theorem FluxBound.mono {U : Set (Vec d)} {p C C' : ℝ} (h : FluxBound U p C) (hC : C ≤ C')
    : FluxBound U p C' := fun w _ hw hY => by
  obtain ⟨hG, hb⟩ := h w hw hY
  exact ⟨hG, hb.trans (mul_le_mul_of_nonneg_right hC (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg))⟩

open scoped Classical in
/-- The exponents `≥ 2` at which Section 8 uses the flux projection. -/
noncomputable def fluxExponents (d : ℕ) : Finset ℝ :=
  {2, 2 * (d : ℝ), 4 * (d : ℝ), 8 * (d : ℝ), 6 * (d : ℝ) / (2 * (d : ℝ) - 3)}

open scoped Classical in
/-- Templates `(a, b)` of the four round shells `{a R < |x - z| < b R}`, of ratios
`b / a = 1.60/1.10, 2, 9/7, 3.58/3.30`. -/
noncomputable def shellTemplates : Finset (ℝ × ℝ) :=
  {(11 / 10, 16 / 10), (1, 2), (7, 9), (330 / 100, 358 / 100)}

theorem exists_fluxBound_fixed (hd : 2 ≤ d) (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      FluxBound (euclideanBall z R) p C ∧
        ∀ ab ∈ shellTemplates, FluxBound (roundAnnulus z (R * ab.1) (R * ab.2)) p C := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_gradient_projection_bound_on_euclideanBall hd hp
  have hsh : ∀ ab : ℝ × ℝ, ab ∈ shellTemplates → ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      FluxBound (roundAnnulus z (R * ab.1) (R * ab.2)) p C := by
    intro ab hab
    have hlt : 0 < ab.1 ∧ ab.1 < ab.2 := by
      simp only [shellTemplates, Finset.mem_insert, Finset.mem_singleton] at hab
      rcases hab with rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨C, hC, h⟩ := exists_gradient_projection_bound_on_scaled_roundAnnulus hd hlt.1 hlt.2 hp
    exact ⟨C, hC, fun z R hR u _ hu hF => h z hR u hu hF⟩
  choose! C hC hCb using hsh
  have hS : 0 ≤ ∑ ab ∈ shellTemplates, C ab := Finset.sum_nonneg fun ab hab => hC ab hab
  refine ⟨C₀ + ∑ ab ∈ shellTemplates, C ab, add_nonneg hC₀ hS, fun z R hR => ⟨?_, fun ab hab => ?_⟩⟩
  · exact FluxBound.mono (fun u _ hu hF => h₀ z hR u hu hF : FluxBound (euclideanBall z R) p C₀)
      (by linarith)
  · exact (hCb ab hab z hR).mono (by
      have := Finset.single_le_sum (f := C) (fun ab hab => hC ab hab) hab
      linarith)

theorem two_le_of_mem_fluxExponents (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ fluxExponents d) : 2 ≤ p := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [fluxExponents, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact le_rfl
  · linarith
  · linarith
  · linarith
  · rw [le_div_iff₀ (by linarith)]; linarith

/-- The flux projection is bounded on `L^p`, `p ∈ {2, 2d, 4d, 8d, 6d/(2d-3)}`, on every ball and on
each of the four round shells, with a single constant `C = C(d)`. -/
theorem exists_fluxBound (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ fluxExponents d, ∀ (z : Vec d) {R : ℝ}, 0 < R →
      FluxBound (euclideanBall z R) p C ∧
        ∀ ab ∈ shellTemplates, FluxBound (roundAnnulus z (R * ab.1) (R * ab.2)) p C := by
  have h : ∀ p ∈ fluxExponents d, ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      FluxBound (euclideanBall z R) p C ∧
        ∀ ab ∈ shellTemplates, FluxBound (roundAnnulus z (R * ab.1) (R * ab.2)) p C :=
    fun p hp => exists_fluxBound_fixed hd p (two_le_of_mem_fluxExponents hd hp)
  choose! C hC hCb using h
  have hS : 0 ≤ ∑ p ∈ fluxExponents d, C p := Finset.sum_nonneg fun p hp => hC p hp
  refine ⟨∑ p ∈ fluxExponents d, C p, hS, fun p hp z R hR => ?_⟩
  have hle : C p ≤ ∑ p ∈ fluxExponents d, C p :=
    Finset.single_le_sum (f := C) (fun p hp => hC p hp) hp
  obtain ⟨h1, h2⟩ := hCb p hp z hR
  exact ⟨h1.mono hle, fun ab hab => (h2 ab hab).mono hle⟩

end IsotropicDrift.Foundations.NeumannForms
