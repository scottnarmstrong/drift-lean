/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MomentTopology.FillFamily
import IsotropicDrift.Foundations.GeomTopo.Gap
import IsotropicDrift.Foundations.MomentTopology.Exterior
import Mathlib.Analysis.Normed.Group.AddTorsor

/-! # The clean shell (Section 14)

"The images of the cubes `1.5q` under `x ↦ |x - x_U|_∞` have total length at most `1.5 m r ≤ .015 R`.
So `[1.55R, 1.90R]` contains an open interval of width `w ≥ .33R/(1+m) ≥ 30r` disjoint from them;
let `R_*` be its midpoint.  The open shell `A_* = {x : ||x - x_U|_∞ - R_*| < w/2}` misses `Σ₀`, and
also `H_U`, since it is connected and meets a hyperplane `{x_1 = c}` with `c ∉ π_1(Σ₀)`.  Put
`V = {x : |x - x_U|_∞ < R_*}`.  Then `2.6U ⊆ V`, `V̄ ⊆ 4U`, and every maximal fill that meets `V`
lies in `V`."

`exists_clean_shell` states all of this for the union `Σ₀` of the `m = |s|` closed sup-cubes of
radius `ρ` (`2ρ ≤ 1.5 r`) about the centers `c i`: `2.6U` is `closedBall x_U (1.3 R)` and `4U` is
`closedBall x_U (2R)`.  The gap lemma is `exists_gap` (GeomTopo/Gap).
-/

public section

open Set Metric

namespace IsotropicDrift.Foundations

variable {d : ℕ} {ι : Type*}

/-- The annulus `{x | u < dist x xU < v}` is preconnected (`d ≥ 2`, `0 ≤ u`). -/
theorem isPreconnected_shell (hd : 2 ≤ d) (xU : Fin d → ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    IsPreconnected {x : Fin d → ℝ | u < dist x xU ∧ dist x xU < v} := by
  have h := (isPreconnected_annulus hd hu huv).image (fun y : Fin d → ℝ => y + xU)
    (continuous_id.add continuous_const).continuousOn
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · intro hx
    exact ⟨x - xU, by simpa [dist_eq_norm] using hx, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [dist_eq_norm] using hy

/-- The distance from `xU` of points of a sup-cube lies in an interval of length `2ρ`. -/
private theorem dist_mem_Icc_of_mem_closedBall {x z : Fin d → ℝ} {ρ : ℝ} (xU : Fin d → ℝ)
    (hz : z ∈ closedBall x ρ) :
    dist z xU ∈ Icc (dist x xU - ρ) (dist x xU - ρ + 2 * ρ) := by
  rw [mem_closedBall] at hz
  have h1 := dist_triangle z x xU
  have h2 := dist_triangle x z xU
  rw [dist_comm x z] at h2
  constructor <;> linarith

/-- **The clean shell.** -/
theorem exists_clean_shell (hd : 2 ≤ d) {c : ι → Fin d → ℝ} {ρ r R : ℝ} {s : Finset ι}
    (hρ : 0 ≤ ρ) (hρr : 2 * ρ ≤ 3 / 2 * r) (hr : 0 < r) (hm : 100 * s.card * r ≤ R)
    (hR : 1000 * r ≤ R) (xU : Fin d → ℝ) :
    ∃ Rs w : ℝ, 33 / 100 * R / (1 + s.card) ≤ w ∧ 30 * r ≤ w ∧
      1.55 * R + w / 2 ≤ Rs ∧ Rs + w / 2 ≤ 1.9 * R ∧
      Disjoint {x : Fin d → ℝ | |dist x xU - Rs| < w / 2} (cubeUnion c ρ s) ∧
      (∀ x ∈ cubeUnion c ρ s,
        Disjoint {y : Fin d → ℝ | |dist y xU - Rs| < w / 2} (compFill c ρ s x)) ∧
      closedBall xU (13 / 10 * R) ⊆ ball xU Rs ∧ closure (ball xU Rs) ⊆ closedBall xU (2 * R) ∧
      (∀ x ∈ cubeUnion c ρ s, (compFill c ρ s x ∩ ball xU Rs).Nonempty →
        compFill c ρ s x ⊆ ball xU Rs) := by
  classical
  have hRpos : 0 < R := by nlinarith
  -- the gap in the radii
  obtain ⟨u, v, hαu, huv, hvβ, hgap, hfree⟩ := exists_gap
    (fun i => dist (c i) xU - ρ) (fun _ => 2 * ρ) (fun _ => by positivity) s.card s rfl
    (1.55 * R) (1.9 * R) (by linarith)
  have hsum : ∑ _j ∈ s, (2 * ρ) ≤ 0.015 * R := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (s.card : ℝ) * (2 * ρ) ≤ s.card * (3 / 2 * r) :=
      mul_le_mul_of_nonneg_left hρr (Nat.cast_nonneg _)
    nlinarith
  have hwlow : 33 / 100 * R / (1 + s.card) ≤ v - u := by
    refine le_trans ?_ hgap
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hwpos : 0 < v - u := lt_of_lt_of_le (by positivity) hwlow
  have hw30 : 30 * r ≤ v - u := by
    refine le_trans ?_ hwlow
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨(u + v) / 2, v - u, hwlow, hw30, by linarith, by linarith, ?_⟩
  have hAeq : ∀ y : Fin d → ℝ, |dist y xU - (u + v) / 2| < (v - u) / 2 ↔
      u < dist y xU ∧ dist y xU < v := by
    intro y
    rw [abs_lt]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have heq : {x : Fin d → ℝ | |dist x xU - (u + v) / 2| < (v - u) / 2} =
      {x : Fin d → ℝ | u < dist x xU ∧ dist x xU < v} := by
    ext y; exact hAeq y
  rw [heq]
  set A : Set (Fin d → ℝ) := {x : Fin d → ℝ | u < dist x xU ∧ dist x xU < v} with hA
  have hAU : Disjoint A (cubeUnion c ρ s) := by
    rw [Set.disjoint_left]
    intro x hx hxU
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
    have hmem := dist_mem_Icc_of_mem_closedBall xU hxi
    exact Set.disjoint_left.mp (hfree i hi) (show dist x xU ∈ Ioo u v from hx) hmem
  have hAconn : IsPreconnected A :=
    isPreconnected_shell hd xU (by linarith) (by linarith)
  have hmidA : ∀ y : Fin d → ℝ, dist y xU = (u + v) / 2 → y ∈ A := by
    intro y hy
    exact ⟨by rw [hy]; linarith, by rw [hy]; linarith⟩
  -- a hyperplane that meets the shell and misses `Σ₀`
  obtain ⟨c', hc'A, hc'B, hc'free⟩ : ∃ c' : ℝ, xU ⟨0, by omega⟩ - (u + v) / 2 < c' ∧
      c' < xU ⟨0, by omega⟩ + (u + v) / 2 ∧
      ∀ i ∈ s, c' ∉ Icc (c i ⟨0, by omega⟩ - ρ) (c i ⟨0, by omega⟩ - ρ + 2 * ρ) := by
    obtain ⟨u', v', hu', huv', hv', hgap', hfree'⟩ := exists_gap
      (fun i => c i ⟨0, by omega⟩ - ρ) (fun _ => 2 * ρ) (fun _ => by positivity) s.card s rfl
      (xU ⟨0, by omega⟩ - (u + v) / 2) (xU ⟨0, by omega⟩ + (u + v) / 2) (by linarith)
    have hpos : 0 < v' - u' := by
      refine lt_of_lt_of_le ?_ hgap'
      apply div_pos _ (by positivity)
      linarith
    refine ⟨(u' + v') / 2, by linarith, by linarith, fun i hi hmem => ?_⟩
    exact Set.disjoint_left.mp (hfree' i hi) (show (u' + v') / 2 ∈ Ioo u' v' from
      ⟨by linarith, by linarith⟩) hmem
  have hfill : ∀ x ∈ cubeUnion c ρ s, Disjoint A (compFill c ρ s x) := by
    intro x hx
    have hSc : IsClosed (connectedComponentIn (cubeUnion c ρ s) x) :=
      isClosed_connectedComponentIn_of_closed (isClosed_cubeUnion c ρ s) x
    have hTc : IsClosed (compFill c ρ s x) := isClosed_fill hSc
    have hfr : frontier (compFill c ρ s x) ⊆ cubeUnion c ρ s :=
      (frontier_compFill_subset x).trans (connectedComponentIn_subset _ _)
    have hcover : A ⊆ interior (compFill c ρ s x) ∪ (compFill c ρ s x)ᶜ := by
      intro y hy
      by_cases hyT : y ∈ compFill c ρ s x
      · left
        by_contra hint
        exact Set.disjoint_left.mp hAU hy (hfr (hTc.frontier_eq ▸ ⟨hyT, hint⟩))
      · exact Or.inr hyT
    rcases hAconn.subset_or_subset isOpen_interior hTc.isOpen_compl
      (Set.disjoint_left.mpr fun y h1 h2 => h2 (interior_subset h1)) hcover with h | h
    · exfalso
      let k0 : Fin d := ⟨0, by omega⟩
      let j : Fin d := ⟨1, by omega⟩
      have hjk : j ≠ k0 := by simp [j, k0, Fin.ext_iff]
      let p : Fin d → ℝ := Function.update (Function.update xU k0 c') j (xU j + (u + v) / 2)
      have hpk : p k0 = c' := by
        simp only [p]
        rw [Function.update_of_ne (Ne.symm hjk), Function.update_self]
      have hpj : p j = xU j + (u + v) / 2 := by simp [p]
      have hdist : dist p xU = (u + v) / 2 := by
        apply le_antisymm
        · rw [dist_pi_le_iff (by linarith)]
          intro i
          rw [Real.dist_eq]
          by_cases hij : i = j
          · subst hij; rw [hpj, abs_le]; constructor <;> linarith
          · by_cases hik : i = k0
            · subst hik; rw [hpk, abs_le]; constructor <;> linarith
            · simp only [p, Function.update_of_ne hij, Function.update_of_ne hik]
              simp; linarith
        · have := dist_le_pi_dist p xU j
          rw [Real.dist_eq, hpj, add_sub_cancel_left, abs_of_nonneg (by linarith)] at this
          exact this
      have hpA : p ∈ A := hmidA p hdist
      have hpT : p ∈ compFill c ρ s x := interior_subset (h hpA)
      have himg : c' ∈ (fun z : Fin d → ℝ => z k0) '' compFill c ρ s x := ⟨p, hpT, hpk⟩
      obtain ⟨z, hz, hzk⟩ := image_coord_compFill_subset hd k0 x himg
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
      have hd1 : |z k0 - c i k0| ≤ ρ := by
        have := dist_le_pi_dist z (c i) k0
        rw [Real.dist_eq] at this
        exact this.trans (mem_closedBall.mp hzi)
      rw [abs_le] at hd1
      exact hc'free i hi ⟨by simp only [hzk] at hd1; linarith [hd1.1],
        by simp only [hzk] at hd1; linarith [hd1.2]⟩
    · exact Set.disjoint_right.mpr (fun y hy hyA => h hyA hy)
  refine ⟨hAU, fun x hx => (hfill x hx), ?_, ?_, ?_⟩
  · intro y hy
    rw [mem_closedBall] at hy
    rw [mem_ball]
    linarith
  · refine closure_ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
    linarith
  · intro x hx hne
    have hT : IsPreconnected (compFill c ρ s x) := (compFill_isConnected hd hx).isPreconnected
    have hcov : compFill c ρ s x ⊆ ball xU ((u + v) / 2) ∪ {y | (u + v) / 2 < dist y xU} := by
      intro y hy
      rcases lt_trichotomy (dist y xU) ((u + v) / 2) with h | h | h
      · exact Or.inl (mem_ball.mpr h)
      · exact absurd hy (Set.disjoint_left.mp (hfill x hx) (hmidA y h))
      · exact Or.inr h
    rcases hT.subset_or_subset isOpen_ball (isOpen_lt continuous_const
      (continuous_id.dist continuous_const)) (Set.disjoint_left.mpr fun y h1 h2 => by
        rw [mem_ball] at h1; exact absurd h1 (not_lt.mpr h2.le)) hcov with h | h
    · exact h
    · obtain ⟨y, hy1, hy2⟩ := hne
      have := h hy1
      rw [mem_ball] at hy2
      exact absurd hy2 (not_lt.mpr (le_of_lt this))

end IsotropicDrift.Foundations
