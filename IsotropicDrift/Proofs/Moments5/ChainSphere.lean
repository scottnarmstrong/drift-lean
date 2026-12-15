/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments5.ChainSegment
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Chaining along the boundary of a cube (Section 14, outer boundary)

"Join the extrema of `log v` on `∂V` by a path in `∂V` of length at most `C R`, and center the
balls along it": `∂V` is the sup-norm sphere `{z : ‖z - c‖ = R}`. Any two of its points are joined
by at most three segments, each inside a face. Hence if `|g z - g w| ≤ K` for `z` on the sphere
and `|w - z| < ρ`, then `|g p - g q| ≤ 3 (⌊2R√d/ρ⌋ + 1) K` for `p, q` on the sphere.
-/

public section

open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The face of the cube `{‖z - c‖ ≤ R}` on which the `i`-th coordinate equals `a`. -/
private def cubeFace (c : Vec d) (R : ℝ) (i : Fin d) (a : ℝ) : Set (Vec d) :=
  {z | z i = a ∧ ∀ k, |z k - c k| ≤ R}

private theorem cubeFace_segment {c : Vec d} {R : ℝ} {i : Fin d} {a : ℝ} {p q : Vec d}
    (hp : p ∈ cubeFace c R i a) (hq : q ∈ cubeFace c R i a) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    p + t • (q - p) ∈ cubeFace c R i a := by
  refine ⟨?_, fun k => ?_⟩
  · simp [hp.1, hq.1]
  · have h1 := abs_le.mp (hp.2 k)
    have h2 := abs_le.mp (hq.2 k)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, ht0, ht1]

private theorem mem_sphere_of_face {c : Vec d} {R : ℝ} {i : Fin d} {a : ℝ} (hR : 0 ≤ R)
    (ha : |a - c i| = R) {z : Vec d} (hz : z ∈ cubeFace c R i a) : ‖z - c‖ = R := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hR).mpr fun k => ?_) ?_
  · simpa [Real.norm_eq_abs] using hz.2 k
  · have := norm_le_pi_norm (z - c) i
    rw [Real.norm_eq_abs] at this
    simp only [Pi.sub_apply, hz.1] at this
    linarith only [this, ha]

private theorem euclid_sub_le_of_face {c : Vec d} {R : ℝ} {i : Fin d} {a : ℝ} {p q : Vec d}
    (hp : p ∈ cubeFace c R i a) (hq : q ∈ cubeFace c R i a) :
    vecEuclideanNorm (q - p) ≤ Real.sqrt d * (2 * R) := by
  refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans ?_
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg ?_).mpr fun k => ?_)
    (Real.sqrt_nonneg _)
  · have := (abs_nonneg _).trans (hp.2 i); linarith only [this]
  · have h1 := abs_le.mp (hp.2 k)
    have h2 := abs_le.mp (hq.2 k)
    simp only [Real.norm_eq_abs, Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- Chaining along a segment inside a face. -/
private theorem chain_face (g : Vec d → ℝ) {c : Vec d} {R : ℝ} (hR : 0 ≤ R) {i : Fin d} {a : ℝ}
    (ha : |a - c i| = R) {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ z : Vec d, ‖z - c‖ = R → ∀ w : Vec d, vecEuclideanNorm (w - z) < ρ →
      |g z - g w| ≤ K) {p q : Vec d} (hp : p ∈ cubeFace c R i a) (hq : q ∈ cubeFace c R i a) :
    |g p - g q| ≤ ((⌊Real.sqrt d * (2 * R) / ρ⌋₊ : ℝ) + 1) * K := by
  have hK0 : 0 ≤ K := by
    have := hK p (mem_sphere_of_face hR ha hp) p (by rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; exact hρ)
    simpa using this
  refine (chain_segment g p q hρ fun t ht0 ht1 w hw =>
    hK _ (mem_sphere_of_face hR ha (cubeFace_segment hp hq ht0 ht1)) w hw).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hK0
  have := Nat.floor_le_floor (div_le_div_of_nonneg_right (euclid_sub_le_of_face hp hq) hρ.le)
  have h2 : (⌊vecEuclideanNorm (q - p) / ρ⌋₊ : ℝ) ≤ ⌊Real.sqrt d * (2 * R) / ρ⌋₊ := by
    exact_mod_cast this
  linarith only [h2]

private theorem exists_face {c : Vec d} {R : ℝ} (hd : 0 < d) {p : Vec d}
    (hp : ‖p - c‖ = R) : ∃ i, |p i - c i| = R ∧ p ∈ cubeFace c R i (p i) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => |p k - c k|)
    Finset.univ_nonempty
  have hle : ∀ k, |p k - c k| ≤ R := fun k => by
    have := norm_le_pi_norm (p - c) k
    rw [Real.norm_eq_abs] at this
    simpa [hp] using this
  have heq : |p i - c i| = R := by
    refine le_antisymm (hle i) ?_
    rw [← hp]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k => ?_
    simpa [Real.norm_eq_abs] using hi k (Finset.mem_univ k)
  exact ⟨i, heq, rfl, hle⟩

/-- **Chaining along the boundary of a cube.** If `|g z - g w| ≤ K` whenever `‖z - c‖ = R` and
`|w - z| < ρ`, then `|g p - g q| ≤ 3 (⌊2R√d/ρ⌋ + 1) K` for all `p, q` with `‖p - c‖ = ‖q - c‖ = R`
(sup norm). -/
theorem chain_cube_sphere (g : Vec d → ℝ) (hd : 2 ≤ d) {c : Vec d} {R : ℝ} (hR : 0 < R)
    {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ z : Vec d, ‖z - c‖ = R → ∀ w : Vec d, vecEuclideanNorm (w - z) < ρ →
      |g z - g w| ≤ K) {p q : Vec d} (hp : ‖p - c‖ = R) (hq : ‖q - c‖ = R) :
    |g p - g q| ≤ 3 * (((⌊Real.sqrt d * (2 * R) / ρ⌋₊ : ℝ) + 1) * K) := by
  have hK0 : 0 ≤ K := by
    have := hK p hp p (by rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; exact hρ)
    simpa using this
  set B : ℝ := ((⌊Real.sqrt d * (2 * R) / ρ⌋₊ : ℝ) + 1) * K with hB
  have hB0 : 0 ≤ B := by positivity
  have hface := fun {i : Fin d} {a : ℝ} (ha : |a - c i| = R) {x y : Vec d}
      (hx : x ∈ cubeFace c R i a) (hy : y ∈ cubeFace c R i a) =>
    chain_face g hR.le ha hρ hK hx hy
  obtain ⟨i, hi, hpi⟩ := exists_face (by omega) hp
  obtain ⟨j, hj, hqj⟩ := exists_face (by omega) hq
  by_cases hij : i = j
  · subst hij
    by_cases hpq : p i = q i
    · have := hface hi hpi (hpq ▸ hqj)
      linarith only [this, hB0]
    · -- opposite faces: pass through a third face
      obtain ⟨k, hk⟩ : ∃ k : Fin d, k ≠ i := by
        by_cases h0 : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
      let z₁ : Vec d := Function.update (Function.update c i (p i)) k (c k + R)
      let z₂ : Vec d := Function.update (Function.update c i (q i)) k (c k + R)
      have hkR : |(c k + R) - c k| = R := by rw [add_sub_cancel_left, abs_of_pos hR]
      have hz₁i : z₁ ∈ cubeFace c R i (p i) := by
        refine ⟨by simp [z₁, hk.symm], fun l => ?_⟩
        by_cases hlk : l = k
        · subst hlk; simp [z₁, abs_of_pos hR]
        · by_cases hli : l = i
          · subst hli; simp [z₁, hlk, hi.le]
          · simp [z₁, hlk, hli, hR.le]
      have hz₁k : z₁ ∈ cubeFace c R k (c k + R) := by
        refine ⟨by simp [z₁], fun l => ?_⟩
        by_cases hlk : l = k
        · subst hlk; simp [z₁, abs_of_pos hR]
        · by_cases hli : l = i
          · subst hli; simp [z₁, hlk, hi.le]
          · simp [z₁, hlk, hli, hR.le]
      have hz₂i : z₂ ∈ cubeFace c R i (q i) := by
        refine ⟨by simp [z₂, hk.symm], fun l => ?_⟩
        by_cases hlk : l = k
        · subst hlk; simp [z₂, abs_of_pos hR]
        · by_cases hli : l = i
          · subst hli; simp [z₂, hlk, hj.le]
          · simp [z₂, hlk, hli, hR.le]
      have hz₂k : z₂ ∈ cubeFace c R k (c k + R) := by
        refine ⟨by simp [z₂], fun l => ?_⟩
        by_cases hlk : l = k
        · subst hlk; simp [z₂, abs_of_pos hR]
        · by_cases hli : l = i
          · subst hli; simp [z₂, hlk, hj.le]
          · simp [z₂, hlk, hli, hR.le]
      have h1 := hface hi hpi hz₁i
      have h2 := hface hkR hz₁k hz₂k
      have h3 := hface hj hz₂i hqj
      calc |g p - g q| = |(g p - g z₁) + (g z₁ - g z₂) + (g z₂ - g q)| := by ring_nf
        _ ≤ |g p - g z₁| + |g z₁ - g z₂| + |g z₂ - g q| := by
          exact abs_add_three _ _ _
        _ ≤ 3 * B := by linarith only [h1, h2, h3]
  · let z : Vec d := Function.update (Function.update c i (p i)) j (q j)
    have hz₁ : z ∈ cubeFace c R i (p i) := by
      refine ⟨by simp [z, hij], fun l => ?_⟩
      by_cases hlj : l = j
      · subst hlj; simp [z, hj.le]
      · by_cases hli : l = i
        · subst hli; simp [z, hlj, hi.le]
        · simp [z, hlj, hli, hR.le]
    have hz₂ : z ∈ cubeFace c R j (q j) := by
      refine ⟨by simp [z], fun l => ?_⟩
      by_cases hlj : l = j
      · subst hlj; simp [z, hj.le]
      · by_cases hli : l = i
        · subst hli; simp [z, hlj, hi.le]
        · simp [z, hlj, hli, hR.le]
    have h1 := hface hi hpi hz₁
    have h2 := hface hj hz₂ hqj
    calc |g p - g q| = |(g p - g z) + (g z - g q)| := by ring_nf
      _ ≤ |g p - g z| + |g z - g q| := abs_add_le _ _
      _ ≤ 3 * B := by linarith only [h1, h2, hB0]

end IsotropicDrift.Construction

end
