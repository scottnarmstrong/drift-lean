/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.KitMonotone.Conclusions
import IsotropicDrift.Proofs.KitExists.KitExists
import IsotropicDrift.Proofs.KitMonotone.Merged
import IsotropicDrift.Proofs.Clearing.Poincare
import IsotropicDrift.Proofs.CloseHarmonic.Harmonic
import IsotropicDrift.Proofs.CloseHarmonic.Gradient
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Foundations.Params.RemainingRows
import IsotropicDrift.Foundations.Params.Sums
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Graph nodes `s.perforated#constants`, `s.holes#constants` and `e.gamma.star`

* Section 8: the constants of Section 8 depend on `d` only; the proofs of
  `p.clearing` and `t.gradient` fix dimensional thresholds `c_⋆, R_⋆, g_⋆, v_⋆ > 0`, all before
  `R_sep` and the base scale are chosen, and it is assumed from then on that `c_eff ≤ c_⋆`,
  `R_sep / (2 C_rad C_attach) - 1 ≥ R_⋆`, `g ≤ g_⋆` and `∑_{k≥9} r_{k-9}^{-dτ/8} ≤ v_⋆`.

  `graphNodeB_s_perforated_constants`: one set `κ` of constants depending on `d` only serves the
  operators of Section 8 (`KitSpec`), `p.clearing`(ii), `p.harmonic` and `t.gradient`, its
  `R_⋆` exceeds `10^{12}(d+1)^4` and `6 C_rad C_attach + 2`, and the standing assumptions
  (`KitConstants.Standing`) hold for all dimensional constants chosen in order and all large
  base scales.

* Section 7: `graphNodeB_s_holes_constants`, the order of choice of `R_sep`.
* Section 7: `graphNodeB_e_gamma_star`, the base scale conditions can be imposed.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction

variable {d : ℕ}

/-- `r_j^{-s}` is summable for `s > 0`. -/
theorem graphNodeB_summable_r_rpow {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) {s : ℝ} (hs : 0 < s) :
    Summable fun j : ℕ => S.r j ^ (-s) := by
  have hτ := K.tau_pos S.one_lt_alpha
  have hr (j : ℕ) : S.r j = Scales.radius (K.tau α) S.mBase (j + 2) := by
    simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent, Scales.radius]
  have hsum := (Scales.summable_radius_rpow_neg hτ S.one_le_mBase hs).1
  have hinj : Function.Injective (fun j : ℕ => j + 2) := fun _ _ h => Nat.add_right_cancel h
  simpa only [hr, Function.comp_def] using hsum.comp_injective hinj

/-- **`s.perforated#constants`** (Section 8).  One set `κ` of constants depending
on `d` only (the bound `C` and the thresholds `c_⋆, R_⋆, g_⋆, v_⋆`, all quantified before the
construction parameters) and one operator kit satisfy the statements of Section 8: the operators
(`KitSpec`), the Poincaré inequality of `p.clearing`(ii), `p.harmonic` and `t.gradient`.  Here
`R_⋆ ≥ 10^{12}(d+1)^4` and `R_⋆ ≥ 6 C_rad C_attach + 2`, and the standing assumptions of the
section hold in the sequential choice of the dimensional constants and of the base scale. -/
theorem graphNodeB_s_perforated_constants (hd : 3 ≤ d) :
    ∃ (κ : KitConstants d) (kit : Kit d),
      (∀ p : ConstructionParams d, KitSpec κ p kit) ∧
        PoincareSpec κ ∧ HarmonicSpec κ ∧ GradientSpec κ ∧
        10 ^ 12 * ((d : ℝ) + 1) ^ 4 ≤ κ.RStar ∧ 6 * cRad d * cAttach d + 2 ≤ κ.RStar ∧
        ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ),
          κ.Standing ⟨K, E, α, S, η, Lam⟩ := by
  obtain ⟨κ₀, kit, hkit⟩ := kit_exists hd
  obtain ⟨κP, hP⟩ := p_clearing_poincare hd
  obtain ⟨κH, hH⟩ := p_harmonic hd
  obtain ⟨κG, hG⟩ := t_gradient hd
  let κR : KitConstants d :=
    { κ₀ with
      RStar := max κ₀.RStar
        (max (10 ^ 12 * ((d : ℝ) + 1) ^ 4) (6 * cRad d * cAttach d + 2))
      RStar_pos := κ₀.RStar_pos.trans_le (le_max_left _ _) }
  obtain ⟨κ, h₀, hκ⟩ := KitConstants.exists_numUpper κ₀ ![κP, κH, κG, κR]
  have hR : κR.RStar ≤ κ.RStar := (hκ 3).RStar_le
  refine ⟨κ, kit, fun p => (hkit p).mono h₀, PoincareSpec.mono_num (κ := κP) hP (hκ 0),
    HarmonicSpec.mono_num (κ := κH) hH (hκ 1), GradientSpec.mono_num (κ := κG) hG (hκ 2),
    ((le_max_left _ _).trans (le_max_right _ _)).trans hR,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hR, ?_⟩
  exact harnack_kit_standing hd κ

/-- `C_attach ≥ C_rad` (Section 7). -/
theorem graphNodeB_cRad_le_cAttach (hd : 3 ≤ d) : cRad d ≤ cAttach d :=
  ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le

/-- **`s.holes#constants`** (Section 7).  `C_attach ≥ C_rad`; and after any threshold
`R_⋆` of Section 8, the separation constant `R_sep(d)` is chosen with
`R_sep ≥ 10^9 √d C_rad C_attach` and `R_sep / (2 C_rad C_attach) - 1 ≥ R_⋆`.  `R_⋆` is
quantified before the dimensional constants, which depend on `d` only. -/
theorem graphNodeB_s_holes_constants (hd : 3 ≤ d) (RStar : ℝ) :
    cRad d ≤ cAttach d ∧
      EventuallyDim d fun K _ =>
        10 ^ 9 * Real.sqrt d * cRad d * cAttach d ≤ K.rSep ∧
          RStar ≤ K.rSep / (2 * cRad d * cAttach d) - 1 := by
  refine ⟨graphNodeB_cRad_le_cAttach hd, Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => ?_⟩
  have hD : 0 < 2 * cRad d * cAttach d :=
    mul_pos (mul_pos two_pos (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  filter_upwards [eventually_ge_atTop (10 ^ 9 * Real.sqrt d * cRad d * cAttach d),
    eventually_ge_atTop ((RStar + 1) * (2 * cRad d * cAttach d))] with rSep h1 h2
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  intro K _ _ hK _ _ _ _ _ _
  rw [hK]
  refine ⟨h1, ?_⟩
  rw [le_sub_iff_add_le, le_div_iff₀ hD]
  exact h2

/-- **`e.gamma.star`** (Section 7).  After the thresholds `g_⋆, v_⋆ > 0`, for all
dimensional constants and every large base scale: `γ_⋆ = r_0^{-τ/4} ≤ 10^{-100} R_sep^{-2}`,
`g = 2 C_rad C_attach γ_⋆ ≤ g_⋆`, `∑_{k≥9} r_{k-9}^{-τ/16} ≤ 10^{-3}` and
`∑_{k≥9} r_{k-9}^{-dτ/8} ≤ v_⋆` (both series converge). -/
theorem graphNodeB_e_gamma_star (hd : 3 ≤ d) {gStar vStar : ℝ} (hg : 0 < gStar)
    (hv : 0 < vStar) :
    ForHierarchyScales d fun K α S =>
      gammaStar S = S.r 0 ^ (-(K.tau α) / 4) ∧
        gammaStar S ≤ (10 : ℝ) ^ (-100 : ℝ) * K.rSep ^ (-2 : ℝ) ∧
        gHole S = 2 * cRad d * cAttach d * gammaStar S ∧ gHole S ≤ gStar ∧
        (Summable fun j : ℕ => S.r j ^ (-(K.tau α / 16))) ∧
        (∑' j : ℕ, S.r j ^ (-(K.tau α / 16))) ≤ 1 / 10 ^ 3 ∧
        (Summable fun j : ℕ => S.r j ^ (-((d : ℝ) * K.tau α / 8))) ∧
        (∑' j : ℕ, S.r j ^ (-((d : ℝ) * K.tau α / 8))) ≤ vStar := by
  refine ForHierarchyScales.of_eventually_mBase _ fun K α hα => ?_
  obtain ⟨mbar, H⟩ := ScaleParameters.eventually_generation_thresholds (K := K) (α := α) hd hα
    hg hv
  refine ⟨mbar, fun S hS => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := H S hS 0
  have hτ := K.tau_pos hα
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hγ : gammaStar S = S.r 0 ^ (-(K.tau α) / 4) := rfl
  have he : -(K.tau α) / 4 = -(K.tau α / 4) := neg_div _ _
  refine ⟨hγ, ?_, rfl, ?_, graphNodeB_summable_r_rpow S (by positivity), h3,
    graphNodeB_summable_r_rpow S (by positivity), h4⟩
  · rw [hγ, he]
    exact h1
  · change 2 * cRad d * cAttach d * gammaStar S ≤ gStar
    rw [hγ, he]
    exact h2

end IsotropicDrift.GraphNodesB

end
