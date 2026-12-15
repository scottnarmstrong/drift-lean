/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.HarmonicSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The harmonic projection of `L²(B)`

Section 8 (`p.harmonic`, projection step): the orthogonal complement of the harmonic
functions in `L²(B)` is the closure of `ΔC_c^∞(B)`, and the distance of `H` to its projection
`g` onto the harmonic functions is the supremum of `∫ H Δφ` over `φ ∈ C_c^∞(B)` with
`‖Δφ‖₂ ≤ 1` (equation `e.harm.proj`).
-/

@[expose] public section

open MeasureTheory PDE

namespace IsotropicDrift.Foundations.NeumannForms

variable {d : ℕ}

theorem isClosed_harmonicL2 (x : Vec d) (r : ℝ) : IsClosed (harmonicL2 x r : Set (L2Ball x r)) :=
  Submodule.isClosed_orthogonal _

instance (x : Vec d) (r : ℝ) : (harmonicL2 x r).HasOrthogonalProjection :=
  haveI : CompleteSpace (harmonicL2 x r) := (isClosed_harmonicL2 x r).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Weyl's lemma, in the form used in `p.harmonic`: the orthogonal complement of the harmonic
functions in `L²(B)` is the closure of `ΔC_c^∞(B)`. -/
theorem harmonicL2_orthogonal (x : Vec d) (r : ℝ) :
    (harmonicL2 x r)ᗮ = (lapRange x r).topologicalClosure :=
  Submodule.orthogonal_orthogonal_eq_closure _

/-- The harmonic projection of an element of `L²(B)`. -/
noncomputable def harmonicProjection (x : Vec d) (r : ℝ) (f : L2Ball x r) : L2Ball x r :=
  (harmonicL2 x r).starProjection f

private theorem inner_lapLp_sub_projection {x : Vec d} {r : ℝ} (φ : testSpace x r)
    (f : L2Ball x r) :
    inner ℝ (lapLp x r φ) (f - harmonicProjection x r f) = inner ℝ (lapLp x r φ) f := by
  rw [inner_sub_right, sub_eq_self]
  exact (Submodule.mem_orthogonal _ _ |>.mp (Submodule.starProjection_apply_mem _ f)) _ ⟨φ, rfl⟩

/-- Equation `e.harm.proj`: `‖H − g‖₂ = sup { ∫ H Δφ : φ ∈ C_c^∞(B), ‖Δφ‖₂ ≤ 1 }`. -/
theorem isLUB_norm_sub_harmonicProjection (x : Vec d) (r : ℝ) (f : L2Ball x r) :
    IsLUB {t : ℝ | ∃ φ : testSpace x r, ‖lapLp x r φ‖ ≤ 1 ∧
        t = ∫ y in euclideanBall x r, f y * lap φ.1 y}
      ‖f - harmonicProjection x r f‖ := by
  set e := f - harmonicProjection x r f with he
  have hint (φ : testSpace x r) :
      ∫ y in euclideanBall x r, f y * lap φ.1 y = inner ℝ (lapLp x r φ) e := by
    rw [inner_lapLp_sub_projection, inner_lapLp]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hecl : e ∈ (lapRange x r).topologicalClosure := by
    rw [← harmonicL2_orthogonal]
    exact Submodule.sub_starProjection_mem_orthogonal f
  constructor
  · rintro t ⟨φ, hφ, rfl⟩
    rw [hint]
    exact (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg e, norm_nonneg (lapLp x r φ)])
  · intro b hb
    have hb' : ∀ φ : testSpace x r, ‖lapLp x r φ‖ ≤ 1 → inner ℝ (lapLp x r φ) e ≤ b := fun φ h =>
      hb ⟨φ, h, (hint φ).symm⟩
    have hb0 : 0 ≤ b := by simpa using hb' 0 (by simp)
    have hK : ∀ u ∈ lapRange x r, inner ℝ u e ≤ b * ‖u‖ := by
      rintro u ⟨φ, rfl⟩
      by_cases h0 : lapLp x r φ = 0
      · simp [h0]
      have hn : 0 < ‖lapLp x r φ‖ := norm_pos_iff.mpr h0
      have := hb' ((‖lapLp x r φ‖⁻¹) • φ) (by
        rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      rw [map_smul, inner_smul_left] at this
      simp only [conj_trivial] at this
      calc inner ℝ (lapLp x r φ) e = ‖lapLp x r φ‖ * (‖lapLp x r φ‖⁻¹ * inner ℝ (lapLp x r φ) e) := by
            field_simp
        _ ≤ ‖lapLp x r φ‖ * b := mul_le_mul_of_nonneg_left this hn.le
        _ = b * ‖lapLp x r φ‖ := mul_comm _ _
    have hclosed : IsClosed {w : L2Ball x r | inner ℝ w e ≤ b * ‖w‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have h3 : inner ℝ e e ≤ b * ‖e‖ := closure_minimal hK hclosed hecl
    have h2 : ‖e‖ * ‖e‖ ≤ b * ‖e‖ := by
      rwa [real_inner_self_eq_norm_mul_norm] at h3
    rcases (norm_nonneg e).eq_or_lt with h | h
    · rw [← h]; exact hb0
    · exact le_of_mul_le_mul_right h2 h

end IsotropicDrift.Foundations.NeumannForms
