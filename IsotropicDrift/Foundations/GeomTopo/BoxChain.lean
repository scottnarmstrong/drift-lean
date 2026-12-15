/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomTopo.Box
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Short chains along the boundary of a box

For `d ≥ 2`, any two points of `boxBoundary a b` are joined inside `boxBoundary a b` by a
`σ`-chain of at most `3 d ⌈ℓ/σ⌉₊` steps when every side of the box has length at most `ℓ`.

Route: from `p` move, inside the face of `p`, to a vertex (one coordinate at a time); move along
edges from vertex to vertex (flip one coordinate at a time; a second coordinate stays on a face as
`d ≥ 2`); and come back down to `q` in the reverse way. Each move changes one coordinate by at
most the side length and is a segment in the boundary.

This is the chain of balls "around a box boundary" with `N_ball ≤ C(d) m` of Section 14
(a group of `n` marked cubes has box sides `≤ 1.5 r n`, so `ℓ = 1.5 r n`, `σ = .12 r`).
-/

public section

open PDE Set Function

namespace IsotropicDrift.Foundations

variable {d : ℕ} {a b : Vec d}

/-- One coordinate move inside the boundary of the box, when another coordinate stays on a face. -/
theorem stepChain_update {σ ℓ t : ℝ} (hσ : 0 < σ) {z : Vec d} (hz : z ∈ Icc a b) {i k : Fin d}
    (hik : i ≠ k) (hi : z i = a i ∨ z i = b i) (ht : t ∈ Icc (a k) (b k))
    (hℓ : b k - a k ≤ ℓ) :
    StepChain σ (boxBoundary a b) ⌈ℓ / σ⌉₊ z (update z k t) := by
  have hzk := hz.1 k
  have hzk' := hz.2 k
  have hℓ0 : 0 ≤ ℓ := by linarith
  refine StepChain.of_segment hσ (L := ℓ) ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg hℓ0]
    intro j
    by_cases hj : j = k
    · subst hj
      simp only [Pi.sub_apply, update_self, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · simp [hj, hℓ0]
  · intro s hs0 hs1
    have key : z + s • (update z k t - z) = update z k (z k + s * (t - z k)) := by
      funext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    rw [key]
    have hm : z k + s * (t - z k) ∈ Icc (a k) (b k) := by
      constructor <;> nlinarith [ht.1, ht.2]
    refine ⟨⟨fun j => ?_, fun j => ?_⟩, i, ?_⟩
    · by_cases hj : j = k
      · subst hj; simpa using hm.1
      · simpa [hj] using hz.1 j
    · by_cases hj : j = k
      · subst hj; simpa using hm.2
      · simpa [hj] using hz.2 j
    · simpa [hik] using hi

/-- Moving the coordinates in `s` (all but a fixed face coordinate `i`) to the lower faces. -/
theorem stepChain_toVertex {σ ℓ : ℝ} (hσ : 0 < σ) (hℓ : ∀ k, b k - a k ≤ ℓ) {i : Fin d}
    (s : Finset (Fin d)) (his : i ∉ s) :
    ∀ z : Vec d, z ∈ Icc a b → (z i = a i ∨ z i = b i) →
      StepChain σ (boxBoundary a b) (s.card * ⌈ℓ / σ⌉₊) z (fun j => if j ∈ s then a j else z j) := by
  induction s using Finset.induction_on with
  | empty =>
    intro z hz hi
    have : (fun j => if j ∈ (∅ : Finset (Fin d)) then a j else z j) = z := by simp
    rw [this]
    have h0 := StepChain.refl (σ := σ) (S := boxBoundary a b) (x := z) ⟨hz, i, hi⟩
    simpa using h0
  | insert k s hks ih =>
    intro z hz hi
    have hik : i ≠ k := fun h => his (h ▸ Finset.mem_insert_self k s)
    have his' : i ∉ s := fun h => his (Finset.mem_insert_of_mem h)
    have hab : a k ≤ b k := (hz.1 k).trans (hz.2 k)
    have h1 := stepChain_update hσ hz hik hi (t := a k) ⟨le_rfl, hab⟩ (hℓ k)
    have hz' : update z k (a k) ∈ Icc a b := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · by_cases hj : j = k
        · subst hj; simp
        · simpa [hj] using hz.1 j
      · by_cases hj : j = k
        · subst hj; simpa using hab
        · simpa [hj] using hz.2 j
    have hi' : update z k (a k) i = a i ∨ update z k (a k) i = b i := by simpa [hik] using hi
    have h2 := ih his' _ hz' hi'
    have e : (fun j => if j ∈ s then a j else update z k (a k) j) =
        (fun j => if j ∈ insert k s then a j else z j) := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [hks]
      · simp [hj]
    rw [e] at h2
    have h3 := h1.trans h2
    have hc : ⌈ℓ / σ⌉₊ + s.card * ⌈ℓ / σ⌉₊ = (insert k s).card * ⌈ℓ / σ⌉₊ := by
      rw [Finset.card_insert_of_notMem hks]; ring
    rwa [hc] at h3

/-- Flipping the coordinates in `s` from a vertex to a vertex. -/
theorem stepChain_vertex {σ ℓ : ℝ} (hσ : 0 < σ) (hℓ : ∀ k, b k - a k ≤ ℓ) (hd : 2 ≤ d)
    (hab : ∀ j, a j ≤ b j) {y : Vec d} (hy : ∀ j, y j = a j ∨ y j = b j) (s : Finset (Fin d)) :
    ∀ z : Vec d, (∀ j, z j = a j ∨ z j = b j) →
      StepChain σ (boxBoundary a b) (s.card * ⌈ℓ / σ⌉₊) z (fun j => if j ∈ s then y j else z j) := by
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    have : (fun j => if j ∈ (∅ : Finset (Fin d)) then y j else z j) = z := by simp
    rw [this]
    have h0 := StepChain.refl (σ := σ) (S := boxBoundary a b) (x := z)
      ⟨⟨fun j => by rcases hz j with h | h <;> simp [h, hab j],
        fun j => by rcases hz j with h | h <;> simp [h, hab j]⟩, ⟨0, by omega⟩, hz _⟩
    simpa using h0
  | insert k s hks ih =>
    intro z hz
    have hzI : z ∈ Icc a b := ⟨fun j => by rcases hz j with h | h <;> simp [h, hab j],
      fun j => by rcases hz j with h | h <;> simp [h, hab j]⟩
    obtain ⟨i, hik⟩ : ∃ i : Fin d, i ≠ k := by
      by_cases hk : k.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    have hyk : y k ∈ Icc (a k) (b k) := by rcases hy k with h | h <;> simp [h, hab k]
    have h1 := stepChain_update hσ hzI hik (hz i) hyk (hℓ k)
    have hz' : ∀ j, update z k (y k) j = a j ∨ update z k (y k) j = b j := by
      intro j
      by_cases hj : j = k
      · subst hj; simpa using hy j
      · simpa [hj] using hz j
    have h2 := ih _ hz'
    have e : (fun j => if j ∈ s then y j else update z k (y k) j) =
        (fun j => if j ∈ insert k s then y j else z j) := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [hks]
      · simp [hj]
    rw [e] at h2
    have h3 := h1.trans h2
    have hc : ⌈ℓ / σ⌉₊ + s.card * ⌈ℓ / σ⌉₊ = (insert k s).card * ⌈ℓ / σ⌉₊ := by
      rw [Finset.card_insert_of_notMem hks]; ring
    rwa [hc] at h3

/-- **Chains along a box boundary** (Section 14). If every side of the box has length at most `ℓ`,
any two points of its boundary are joined in the boundary by a `σ`-chain of at most
`3 d ⌈ℓ/σ⌉₊` steps. -/
theorem exists_stepChain_boxBoundary {σ ℓ : ℝ} (hσ : 0 < σ) (hd : 2 ≤ d) (hab : ∀ j, a j ≤ b j)
    (hℓ : ∀ k, b k - a k ≤ ℓ) {p q : Vec d} (hp : p ∈ boxBoundary a b) (hq : q ∈ boxBoundary a b) :
    StepChain σ (boxBoundary a b) (3 * d * ⌈ℓ / σ⌉₊) p q := by
  classical
  obtain ⟨hpI, i, hi⟩ := hp
  obtain ⟨hqI, i', hi'⟩ := hq
  set N := ⌈ℓ / σ⌉₊
  have hdN : ∀ s : Finset (Fin d), s.card * N ≤ d * N := fun s =>
    Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ s)
  have hA := stepChain_toVertex hσ hℓ (Finset.univ.erase i) (by simp) p hpI hi
  have hC := stepChain_toVertex hσ hℓ (Finset.univ.erase i') (by simp) q hqI hi'
  set vp : Vec d := fun j => if j ∈ Finset.univ.erase i then a j else p j with hvp
  set vq : Vec d := fun j => if j ∈ Finset.univ.erase i' then a j else q j with hvq
  have hvpv : ∀ j, vp j = a j ∨ vp j = b j := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [hvp] using hi
    · simp [hvp, hj]
  have hvqv : ∀ j, vq j = a j ∨ vq j = b j := by
    intro j
    by_cases hj : j = i'
    · subst hj; simpa [hvq] using hi'
    · simp [hvq, hj]
  have hB := stepChain_vertex hσ hℓ hd hab hvqv Finset.univ vp hvpv
  have eB : (fun j => if j ∈ (Finset.univ : Finset (Fin d)) then vq j else vp j) = vq := by simp
  rw [eB, Finset.card_univ, Fintype.card_fin] at hB
  have hN0 : 0 ≤ σ := hσ.le
  have h1 := hA.mono hN0 (hdN _)
  have h3 := (hC.mono hN0 (hdN _)).symm
  have := (h1.trans hB).trans h3
  have e3 : d * N + d * N + d * N = 3 * d * N := by ring
  rwa [e3] at this

end IsotropicDrift.Foundations
