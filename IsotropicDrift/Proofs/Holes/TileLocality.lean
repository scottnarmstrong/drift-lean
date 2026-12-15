/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# Fixed obstacles on disjoint tiles
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι : Type*} {t : ℝ}

private theorem retained_fibre_at_generation
    {L : ι → Set (LBall d)} {T : ι → Set (PDE.Vec d)} {E : LBall d → Set (PDE.Vec d)}
    (hdisj : Pairwise (fun i j => Disjoint (T i) (T j))) (n : ℕ)
    (hgen : ∀ i c, c ∈ L i → c.label.generation ≤ n)
    (htest : ∀ i c, c ∈ L i → E c ⊆ T i)
    (hall : ∀ Q ∈ retained t (⋃ i, L i), ∃ i c, c ∈ L i ∧ Q.ball.label = c.label)
    (hloc : ∀ i, ∀ Q ∈ retained t (L i), ∃ c ∈ L i, Q.ball.label = c.label)
    (hreach : ∀ i c, c ∈ L i → ∀ Q ∈ retained t (⋃ i, L i),
      Q.ball.label = c.label → Q.ball.ball ⊆ T i)
    (hdecision : ∀ i c, c ∈ L i →
      ballsMeeting (E c) (higherRetained t (⋃ i, L i) c.label.generation) =
      ballsMeeting (E c) (higherRetained t (L i) c.label.generation) →
      {Q ∈ retained t (⋃ i, L i) | Q.ball.label = c.label} =
      {Q ∈ retained t (L i) | Q.ball.label = c.label}) :
    ∀ i c, c ∈ L i →
      {Q ∈ retained t (⋃ i, L i) | Q.ball.label = c.label} =
      {Q ∈ retained t (L i) | Q.ball.label = c.label} := by
  suffices ∀ k i c, c ∈ L i → n + 1 - k ≤ c.label.generation →
      {Q ∈ retained t (⋃ i, L i) | Q.ball.label = c.label} =
      {Q ∈ retained t (L i) | Q.ball.label = c.label} from
    fun i c hc => this (n + 1) i c hc (by simp only [Nat.sub_self, Nat.zero_le])
  intro k
  induction k with
  | zero =>
    intro i c hc h
    exact (Nat.not_succ_le_self n (h.trans (hgen i c hc))).elim
  | succ k ih =>
    intro i c hc h
    apply hdecision i c hc
    ext B
    constructor
    · rintro ⟨⟨⟨Q, hQ, rfl⟩, hlt⟩, ⟨x, hxQ, hxE⟩⟩
      obtain ⟨j, b, hb, hQb⟩ := hall Q hQ
      have hij : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) (hreach j b hb Q hQ hQb hxQ) (htest i c hc hxE)
      subst j
      have hg : n + 1 - k ≤ b.label.generation := by
        have he := congrArg Label.generation hQb
        change c.label.generation < Q.ball.label.generation at hlt
        omega
      have hmem : Q ∈ {Q ∈ retained t (L i) | Q.ball.label = b.label} :=
        ih i b hb hg ▸ ⟨hQ, hQb⟩
      exact ⟨⟨⟨Q, hmem.1, rfl⟩, hlt⟩, x, hxQ, hxE⟩
    · rintro ⟨⟨⟨Q, hQ, rfl⟩, hlt⟩, hmeet⟩
      obtain ⟨b, hb, hQb⟩ := hloc i Q hQ
      have hg : n + 1 - k ≤ b.label.generation := by
        have he := congrArg Label.generation hQb
        change c.label.generation < Q.ball.label.generation at hlt
        omega
      have hmem : Q ∈ {Q ∈ retained t (⋃ i, L i) | Q.ball.label = b.label} :=
        (ih i b hb hg).symm ▸ ⟨hQ, hQb⟩
      exact ⟨⟨⟨Q, hmem.1, rfl⟩, hlt⟩, hmeet⟩

/-- A retained family factors over disjoint tiles when all decision neighborhoods and retained
balls stay within their originating tile. -/
theorem fixedObstacle_iUnion_of_tile_locality
    {L : ι → Set (LBall d)} {T : ι → Set (PDE.Vec d)} {E : LBall d → Set (PDE.Vec d)}
    (hdisj : Pairwise (fun i j => Disjoint (T i) (T j))) (n : ℕ)
    (hgen : ∀ i c, c ∈ L i → c.label.generation ≤ n)
    (htest : ∀ i c, c ∈ L i → E c ⊆ T i)
    (hall : ∀ Q ∈ retained t (⋃ i, L i), ∃ i c, c ∈ L i ∧ Q.ball.label = c.label)
    (hloc : ∀ i, ∀ Q ∈ retained t (L i), ∃ c ∈ L i, Q.ball.label = c.label)
    (hreach : ∀ i c, c ∈ L i → ∀ Q ∈ retained t (⋃ i, L i),
      Q.ball.label = c.label → Q.ball.ball ⊆ T i)
    (hdecision : ∀ i c, c ∈ L i →
      ballsMeeting (E c) (higherRetained t (⋃ i, L i) c.label.generation) =
      ballsMeeting (E c) (higherRetained t (L i) c.label.generation) →
      {Q ∈ retained t (⋃ i, L i) | Q.ball.label = c.label} =
      {Q ∈ retained t (L i) | Q.ball.label = c.label}) :
    fixedObstacle t (⋃ i, L i) = ⋃ i, fixedObstacle t (L i) := by
  have hf := retained_fibre_at_generation hdisj n hgen htest hall hloc hreach hdecision
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hxQ⟩ := mem_ballsUnion_iff.mp hx
    obtain ⟨i, c, hc, he⟩ := hall Q hQ
    have hm : Q ∈ {Q ∈ retained t (L i) | Q.ball.label = c.label} :=
      hf i c hc ▸ ⟨hQ, he⟩
    exact mem_iUnion.mpr ⟨i, mem_ballsUnion_iff.mpr ⟨Q.ball, ⟨Q, hm.1, rfl⟩, hxQ⟩⟩
  · intro hx
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hxQ⟩ := mem_ballsUnion_iff.mp hx
    obtain ⟨c, hc, he⟩ := hloc i Q hQ
    have hm : Q ∈ {Q ∈ retained t (⋃ i, L i) | Q.ball.label = c.label} :=
      (hf i c hc).symm ▸ ⟨hQ, he⟩
    exact mem_ballsUnion_iff.mpr ⟨Q.ball, ⟨Q, hm.1, rfl⟩, hxQ⟩

end IsotropicDrift.Construction

end
