/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomTopo.BoxProps
public import IsotropicDrift.Foundations.GeomTopo.Gap
import Mathlib.Topology.Order.IntermediateValue

/-! # The clean shell (Section 14)

"The images of the cubes `1.5q` under `x ↦ |x - x_U|_∞` have total length at most `1.5 m r`. So
`[1.55R, 1.90R]` contains an open interval of width `w ≥ .33R/(1+m)` disjoint from them."

With the box hulls of `BoxMerge`: `IsBoxHulls.exists_clean_shell` gives an open interval
`(u, v) ⊆ [R₁, R₂]` of width `≥ (R₂ - R₁ - 1.5 r m) / (m + 1)` that misses the images of all the
boxes, hence of all marked cubes, under `x ↦ |x - x_U|_∞`. The open shell
`A_* = {x : u < |x - x_U|_∞ < v}` then misses every box (and so `H_U` and `Σ_0`), and every box lies
either in `{|x - x_U|_∞ ≤ u}` or in `{|x - x_U|_∞ ≥ v}` (`boxHull_dichotomy`), a connected
set missing the shell; this is the statement "every maximal fill that meets `V` lies in `V`".
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations

variable {ι : Type*} {d : ℕ} {r : ℝ} {c : ι → Vec d} {s : Finset ι} {Γ : Finset (Finset ι)}

/-- A preconnected set on which a continuous function avoids `(u, v)` lies on one side. -/
theorem shell_dichotomy {E : Type*} [TopologicalSpace E] {H : Set E} (hH : IsPreconnected H)
    {φ : E → ℝ} (hφ : ContinuousOn φ H) {u v : ℝ} (huv : u < v)
    (h : ∀ x ∈ H, φ x ∉ Ioo u v) : (∀ x ∈ H, φ x ≤ u) ∨ ∀ x ∈ H, v ≤ φ x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩ := hcon
  have h1' : v ≤ φ x1 := by
    by_contra hh; push Not at hh; exact h x1 hx1 ⟨h1, hh⟩
  have h2' : φ x2 ≤ u := by
    by_contra hh; push Not at hh; exact h x2 hx2 ⟨hh, h2⟩
  obtain ⟨x, hx, hxe⟩ := hH.intermediate_value hx2 hx1 hφ
    (show (u + v) / 2 ∈ Icc (φ x2) (φ x1) from ⟨by linarith, by linarith⟩)
  exact h x hx (by rw [hxe]; constructor <;> linarith)

private theorem lipschitzWith_norm_sub (xU : Vec d) : LipschitzWith 1 fun x : Vec d => ‖x - xU‖ :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le (x - xU) (y - xU)

namespace IsBoxHulls

variable (h : IsBoxHulls r c s Γ)
include h

/-- **Clean shell** (Section 14). If `R₂ - R₁ > 1.5 r m`, `[R₁, R₂]` contains an open interval
`(u, v)` of length at least `(R₂ - R₁ - 1.5 r m)/(m + 1)` that no box meets at sup-distance
`|x - x_U|_∞ ∈ (u, v)` from `x_U`. -/
theorem exists_clean_shell (hr : 0 < r) (xU : Vec d) {R₁ R₂ : ℝ}
    (hR : 0 < R₂ - R₁ - 3 * r / 2 * s.card) :
    ∃ u v : ℝ, R₁ ≤ u ∧ u < v ∧ v ≤ R₂ ∧
      (R₂ - R₁ - 3 * r / 2 * s.card) / ((s.card : ℝ) + 1) ≤ v - u ∧
      ∀ G ∈ Γ, ∀ x ∈ boxHull r c G, ‖x - xU‖ ∉ Ioo u v := by
  classical
  have hφ := lipschitzWith_norm_sub xU
  choose! t ht using fun G (hG : G ∈ Γ) => h.exists_image_subset_Icc hr hG hφ
  have hm : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have hRR : R₁ ≤ R₂ := by nlinarith [hR]
  obtain ⟨u, v, hu, huv, hv, hlen, hd⟩ := exists_gap (J := Finset ι) t
    (fun G => 3 * r / 2 * G.card) (fun G => by positivity) Γ.card Γ rfl R₁ R₂ hRR
  have hSum : ∑ G ∈ Γ, 3 * r / 2 * (G.card : ℝ) ≤ 3 * r / 2 * s.card := by
    rw [← Finset.mul_sum]
    have : ((∑ G ∈ Γ, G.card : ℕ) : ℝ) ≤ s.card := by exact_mod_cast h.sum_card_le
    push_cast at this
    nlinarith
  have hcard : (Γ.card : ℝ) ≤ s.card := by exact_mod_cast h.card_le_card
  have hlen' : (R₂ - R₁ - 3 * r / 2 * s.card) / ((s.card : ℝ) + 1) ≤ v - u := by
    refine le_trans ?_ hlen
    have hp : (0 : ℝ) < (Γ.card : ℝ) + 1 := by positivity
    calc (R₂ - R₁ - 3 * r / 2 * s.card) / ((s.card : ℝ) + 1)
        ≤ (R₂ - R₁ - 3 * r / 2 * s.card) / ((Γ.card : ℝ) + 1) :=
          div_le_div_of_nonneg_left hR.le hp (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hp.le
  refine ⟨u, v, hu, ?_, hv, hlen', ?_⟩
  · have hpos : 0 < (R₂ - R₁ - 3 * r / 2 * s.card) / ((s.card : ℝ) + 1) := by positivity
    linarith
  · intro G hG x hx hmem
    have himg : ‖x - xU‖ ∈ Icc (t G) (t G + 3 * r / 2 * G.card) := ht G hG ⟨x, hx, rfl⟩
    exact Set.disjoint_left.mp (hd G hG) hmem himg

end IsBoxHulls

/-- Every box lies on one side of the shell (Section 14, "every maximal fill that meets `V` lies in
`V`"): a box missing the shell `{u < |x - x_U|_∞ < v}` lies in `{|x - x_U|_∞ ≤ u}` or in
`{|x - x_U|_∞ ≥ v}`. -/
theorem boxHull_dichotomy {u v : ℝ} (huv : u < v) (xU : Vec d) {G : Finset ι}
    (hmiss : ∀ x ∈ boxHull r c G, ‖x - xU‖ ∉ Ioo u v) :
    (∀ x ∈ boxHull r c G, ‖x - xU‖ ≤ u) ∨ ∀ x ∈ boxHull r c G, v ≤ ‖x - xU‖ :=
  shell_dichotomy ((convex_Icc (boxLo r c G) (boxHi r c G)).isPreconnected)
    ((lipschitzWith_norm_sub xU).continuous.continuousOn) huv hmiss

end IsotropicDrift.Foundations
