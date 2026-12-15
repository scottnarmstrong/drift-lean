/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Spherical caps are connected (Section 9)

"… replace each subsegment inside `O_β` by a path in the spherical cap `∂O_β ∩ B̄_{1+ℓ/2}`, which
is connected."

A cap is the intersection of a Euclidean sphere with a closed half-space. In a finite-dimensional
real inner product space `E` of dimension `≥ 3`, `{z : ‖z‖ = w ∧ ⟪e, z⟫ ≤ τ}` is preconnected: for
a unit vector `e` it is the continuous image of `[-w, min τ w] × S(e^⊥)` under
`(a, u) ↦ a e + √(w² - a²) u`, and the unit sphere of `e^⊥` (dimension `≥ 2`) is connected.
-/

public section

open Set

namespace IsotropicDrift.Foundations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The full sphere is preconnected in dimension `≥ 2`. -/
theorem isPreconnected_sphere_of_finrank (h2 : 2 ≤ Module.finrank ℝ E) (x : E) (r : ℝ) :
    IsPreconnected (Metric.sphere x r) := by
  refine isPreconnected_sphere ?_ x r
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (by omega : 1 < Module.finrank ℝ E)

/-- Caps with unit normal. -/
theorem isPreconnected_cap_of_norm_eq_one (h3 : 3 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    {w : ℝ} (hw : 0 < w) (τ : ℝ) :
    IsPreconnected {z : E | ‖z‖ = w ∧ inner ℝ e z ≤ τ} := by
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  by_cases hτ1 : w ≤ τ
  · have : {z : E | ‖z‖ = w ∧ inner ℝ e z ≤ τ} = Metric.sphere (0 : E) w := by
      ext z
      simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      have := real_inner_le_norm e z
      rw [he, h] at this
      linarith
    rw [this]
    exact isPreconnected_sphere_of_finrank (by omega) 0 w
  by_cases hτ2 : τ < -w
  · have : {z : E | ‖z‖ = w ∧ inner ℝ e z ≤ τ} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h
      have := neg_le_of_abs_le (abs_real_inner_le_norm e z)
      rw [he, h] at this
      linarith
    rw [this]
    exact isPreconnected_empty
  push Not at hτ1 hτ2
  -- the orthogonal complement of `e`
  obtain ⟨F, hF⟩ : ∃ F : Submodule ℝ E, F = (ℝ ∙ e)ᗮ := ⟨_, rfl⟩
  have hFdim : 2 ≤ Module.finrank ℝ F := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton he0, ← hF] at this
    omega
  have : Nontrivial ↥F := Module.nontrivial_of_finrank_pos (R := ℝ) (M := ↥F) (by omega)
  have hsph : IsPreconnected (Metric.sphere (0 : F) 1) :=
    isPreconnected_sphere_of_finrank hFdim 0 1
  let Φ : ℝ × F → E := fun p => p.1 • e + Real.sqrt (w ^ 2 - p.1 ^ 2) • (p.2 : E)
  have hΦ : Continuous Φ := by
    have h1 : Continuous fun p : ℝ × F => Real.sqrt (w ^ 2 - p.1 ^ 2) :=
      Real.continuous_sqrt.comp (by fun_prop)
    exact (continuous_fst.smul continuous_const).add (h1.smul (continuous_subtype_val.comp
      continuous_snd))
  have hD : IsPreconnected (Icc (-w) τ ×ˢ Metric.sphere (0 : F) 1) :=
    isPreconnected_Icc.prod hsph
  have himg : Φ '' (Icc (-w) τ ×ˢ Metric.sphere (0 : F) 1) =
      {z : E | ‖z‖ = w ∧ inner ℝ e z ≤ τ} := by
    ext z
    constructor
    · rintro ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩
      simp only at ha hu
      rw [mem_sphere_zero_iff_norm] at hu
      have hue : inner ℝ e (u : E) = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hF ▸ u.2)
      have hu1 : ‖(u : E)‖ = 1 := by simpa using hu
      have haw : a ^ 2 ≤ w ^ 2 := by nlinarith [ha.1, ha.2]
      have hb : Real.sqrt (w ^ 2 - a ^ 2) ^ 2 = w ^ 2 - a ^ 2 :=
        Real.sq_sqrt (by linarith)
      refine ⟨?_, ?_⟩
      · have hsq : ‖Φ (a, u)‖ ^ 2 = w ^ 2 := by
          show ‖a • e + Real.sqrt (w ^ 2 - a ^ 2) • (u : E)‖ ^ 2 = w ^ 2
          rw [norm_add_sq_real, norm_smul, norm_smul, he, hu1, real_inner_smul_left,
            real_inner_smul_right, hue, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
            sq_abs, sq_abs, hb]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) hw.le).mp hsq
      · show inner ℝ e (a • e + Real.sqrt (w ^ 2 - a ^ 2) • (u : E)) ≤ τ
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he, hue]
        simpa using ha.2
    · rintro ⟨hz, hzτ⟩
      set a : ℝ := inner ℝ e z with ha
      have haw : |a| ≤ w := by
        have := abs_real_inner_le_norm e z
        rwa [he, hz, one_mul] at this
      have hz' : z - a • e ∈ F := by
        rw [hF, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, he]
        simp [ha]
      let z' : F := ⟨z - a • e, hz'⟩
      have hz'n : ‖(z' : E)‖ ^ 2 = w ^ 2 - a ^ 2 := by
        show ‖z - a • e‖ ^ 2 = w ^ 2 - a ^ 2
        rw [norm_sub_sq_real, norm_smul, he, hz, real_inner_smul_right, real_inner_comm e z, ← ha,
          Real.norm_eq_abs, mul_one, sq_abs]
        ring
      have hsq : Real.sqrt (w ^ 2 - a ^ 2) = ‖(z' : E)‖ := by
        rw [← hz'n, Real.sqrt_sq (norm_nonneg _)]
      have hab : a ∈ Icc (-w) τ := ⟨by linarith [(abs_le.mp haw).1], hzτ⟩
      by_cases hzero : (z' : E) = 0
      · obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (E := ↥F) (x := 0) (r := 1)).mpr zero_le_one
        refine ⟨(a, u₀), ⟨hab, hu₀⟩, ?_⟩
        show a • e + Real.sqrt (w ^ 2 - a ^ 2) • (u₀ : E) = z
        rw [hsq, hzero, norm_zero, zero_smul, add_zero]
        have : z - a • e = 0 := hzero
        exact (sub_eq_zero.mp this).symm
      · have hn : 0 < ‖(z' : E)‖ := norm_pos_iff.mpr hzero
        refine ⟨(a, ‖(z' : E)‖⁻¹ • z'), ⟨hab, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
          have : ‖(z' : E)‖ = ‖z'‖ := rfl
          rw [this]
          exact inv_mul_cancel₀ (by rw [← this]; exact hn.ne')
        · show a • e + Real.sqrt (w ^ 2 - a ^ 2) • ((‖(z' : E)‖⁻¹ • z' : F) : E) = z
          rw [hsq]
          simp only [Submodule.coe_smul, smul_smul]
          rw [mul_inv_cancel₀ hn.ne', one_smul]
          show a • e + (z - a • e) = z
          abel
  rw [← himg]
  exact hD.image _ hΦ.continuousOn

/-- **Spherical caps are connected** (Section 9): in dimension `≥ 3`, the intersection of a sphere
with a closed half-space is preconnected. -/
theorem isPreconnected_cap (h3 : 3 ≤ Module.finrank ℝ E) (e : E) {w : ℝ} (hw : 0 < w) (τ : ℝ) :
    IsPreconnected {z : E | ‖z‖ = w ∧ inner ℝ e z ≤ τ} := by
  by_cases he : e = 0
  · subst he
    by_cases hτ : 0 ≤ τ
    · have : {z : E | ‖z‖ = w ∧ inner ℝ (0 : E) z ≤ τ} = Metric.sphere (0 : E) w := by
        ext z
        simp [hτ]
      rw [this]
      exact isPreconnected_sphere_of_finrank (by omega) 0 w
    · have : {z : E | ‖z‖ = w ∧ inner ℝ (0 : E) z ≤ τ} = ∅ := by
        ext z
        simp [hτ]
      rw [this]
      exact isPreconnected_empty
  · have hn : 0 < ‖e‖ := norm_pos_iff.mpr he
    have h1 : ‖(‖e‖⁻¹ • e)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have : {z : E | ‖z‖ = w ∧ inner ℝ e z ≤ τ} =
        {z : E | ‖z‖ = w ∧ inner ℝ (‖e‖⁻¹ • e) z ≤ τ / ‖e‖} := by
      ext z
      simp only [Set.mem_ofPred_eq, real_inner_smul_left]
      refine and_congr_right fun _ => ?_
      rw [le_div_iff₀ hn]
      have : ‖e‖⁻¹ * inner ℝ e z * ‖e‖ = inner ℝ e z := by field_simp
      rw [this]
    rw [this]
    exact isPreconnected_cap_of_norm_eq_one h3 h1 hw _

end IsotropicDrift.Foundations
