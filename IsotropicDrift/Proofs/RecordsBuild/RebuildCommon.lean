/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Proofs.Holes.ScaleBounds
import Mathlib.Tactic.Linarith

/-!
# Common retained balls of two lists (`p.records`, Rebuilding, Section 13)

By descending induction over the generation `j`: a ball retained at a generation at least `j` in
one construction and not contained in `X_j` is retained in the other. The decision of a member
`(z, s)` is determined by the retained higher balls meeting `B_{2·12^d s}(z)`, and the ball retained
for it lies in `B_{(2·12^d+3)s}(z)`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Common balls.** Two lists `L, L'` of admissible hierarchies of the same stage agree on the
generations `≤ g₀`; the balls of generation `> g₀` of either construction lie in `X (g₀ + 1)`; and a
member of generation `j ≤ g₀` whose search ball meets `X (j + 1)` has its retained ball inside
`X j`. Then every ball of either construction of generation at least `j ≤ g₀ + 1` not contained in
`X j` is retained in both. -/
theorem rebuild_common (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ S n _ A L t => ∀ (H' : Set (Label d)) (L' : Set (LBall d)),
      IsAdmissibleHierarchy S n H' → IsRescaledList H' A L' →
      ∀ (g₀ : ℕ) (X : ℕ → Set (PDE.Vec d)),
      (∀ c : LBall d, c.label.generation ≤ g₀ → (c ∈ L ↔ c ∈ L')) →
      (∀ j, j ≤ g₀ → X (j + 1) ⊆ X j) →
      (∀ B ∈ obstacleBalls t L ∪ obstacleBalls t L', g₀ < B.label.generation →
        B.ball ⊆ X (g₀ + 1)) →
      (∀ j, j ≤ g₀ → ∀ c ∈ L, c.label.generation = j →
        (eBall c.center (2 * 12 ^ d * c.radius) ∩ X (j + 1)).Nonempty →
          eBall c.center ((2 * 12 ^ d + 3) * c.radius) ⊆ X j) →
      ∀ j, j ≤ g₀ + 1 → ∀ B ∈ obstacleBalls t L ∪ obstacleBalls t L', j ≤ B.label.generation →
        ¬ B.ball ⊆ X j → B ∈ obstacleBalls t L ∧ B ∈ obstacleBalls t L' := by
  refine ForHierarchyScales.mono (ForHierarchyScales.and (fixed_decision_reach hd)
    (fixed_ball_reach hd)) ?_
  intro K α S ⟨hdec, hreach⟩ n H hH A hA1 hA2 L hL t ht ht' H' L' hH' hL' g₀ X hsame hmono hbase hstep
  let P : ℕ → Prop := fun j => ∀ B ∈ obstacleBalls t L ∪ obstacleBalls t L',
    j ≤ B.label.generation → ¬ B.ball ⊆ X j → B ∈ obstacleBalls t L ∧ B ∈ obstacleBalls t L'
  have hbaseP : P (g₀ + 1) := fun B hB hj hnot => absurd (hbase B hB (by omega)) hnot
  -- the generation step
  have step : ∀ j, j ≤ g₀ → P (j + 1) → P j := by
    intro j hj hP B hB hjB hnot
    have gen_case : ∀ (Hx : Set (Label d)) (Lx : Set (LBall d)), IsAdmissibleHierarchy S n Hx →
        IsRescaledList Hx A Lx → (∀ c ∈ Lx, c.label.generation ≤ g₀ → c ∈ L ∧ c ∈ L') →
        (∀ Q, Q ∈ retained t Lx → Q ∈ retained t L ∨ Q ∈ retained t L') →
        ∀ Q ∈ retained t Lx, Q.ball.label.generation = j → ¬ Q.ball.ball ⊆ X j →
          Q ∈ retained t L ∧ Q ∈ retained t L' := by
      intro Hx Lx hHx hLx hxL hcase Q hQ hQj hQnot
      obtain ⟨c, hcx, ho⟩ := (mem_retained_iff t Lx n (list_generation_le hHx hLx) Q).mp hQ
      have hcj : c.label.generation = j := ho.1 ▸ hQj
      obtain ⟨hcL, hcL'⟩ := hxL c hcx (by omega)
      have hW : ¬ (eBall c.center (2 * 12 ^ d * c.radius) ∩ X (j + 1)).Nonempty := by
        intro hne
        exact hQnot ((hreach n Hx hHx A hA1 hA2 Lx hLx t ht ht' c hcx Q hQ ho.1).trans
          (hstep j hj c hcL hcj hne))
      have hwin : ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius))
            (higherRetained t L c.label.generation) =
          ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius))
            (higherRetained t L' c.label.generation) := by
        rw [hcj]
        have one : ∀ (Ly Lz : Set (LBall d)) (B₁ : LBall d),
            B₁ ∈ ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius)) (higherRetained t Ly j) →
            B₁ ∈ obstacleBalls t Ly ∪ obstacleBalls t Lz →
            (B₁ ∈ obstacleBalls t L ∧ B₁ ∈ obstacleBalls t L') →
            B₁ ∈ ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius))
              (higherRetained t L j) ∧
            B₁ ∈ ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius))
              (higherRetained t L' j) := by
          intro Ly Lz B₁ hB₁ _ hboth
          exact ⟨⟨⟨hboth.1, hB₁.1.2⟩, hB₁.2⟩, ⟨⟨hboth.2, hB₁.1.2⟩, hB₁.2⟩⟩
        have common : ∀ (Ly : Set (LBall d)), (Ly = L ∨ Ly = L') →
            ∀ B₁ ∈ ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius))
              (higherRetained t Ly j), B₁ ∈ obstacleBalls t L ∧ B₁ ∈ obstacleBalls t L' := by
          intro Ly hLy B₁ hB₁
          obtain ⟨⟨hB₁o, hB₁g⟩, p, hpB, hpW⟩ := hB₁
          refine hP B₁ ?_ hB₁g fun hsub => hW ⟨p, hpW, hsub hpB⟩
          rcases hLy with rfl | rfl
          · exact Or.inl hB₁o
          · exact Or.inr hB₁o
        ext B₁
        constructor
        · intro hB₁
          exact (one L L' B₁ hB₁ (Or.inl hB₁.1.1) (common L (Or.inl rfl) B₁ hB₁)).2
        · intro hB₁
          exact (one L' L B₁ hB₁ (Or.inl hB₁.1.1) (common L' (Or.inr rfl) B₁ hB₁)).1
      have heq := hdec n H hH A hA1 hA2 L hL t ht ht' H' L' hH' hL' c hcL hcL' hwin
      have hiff : Q ∈ retained t L ↔ Q ∈ retained t L' := by
        have := Set.ext_iff.mp heq Q
        simpa only [Set.mem_ofPred_eq, ho.1, and_true] using this
      rcases hcase Q hQ with h | h
      · exact ⟨h, hiff.mp h⟩
      · exact ⟨hiff.mpr h, h⟩
    rcases Nat.lt_or_ge j B.label.generation with hlt | hge
    · refine hP B hB (by omega) fun hsub => hnot (hsub.trans (hmono j hj))
    · have hgen : B.label.generation = j := le_antisymm hge hjB
      rcases hB with ⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩
      · have := gen_case H L hH hL (fun c hc hg => ⟨hc, (hsame c hg).mp hc⟩)
          (fun Q hQ => Or.inl hQ) Q hQ hgen hnot
        exact ⟨⟨Q, this.1, rfl⟩, ⟨Q, this.2, rfl⟩⟩
      · have := gen_case H' L' hH' hL' (fun c hc hg => ⟨(hsame c hg).mpr hc, hc⟩)
          (fun Q hQ => Or.inr hQ) Q hQ hgen hnot
        exact ⟨⟨Q, this.1, rfl⟩, ⟨Q, this.2, rfl⟩⟩
  have all : ∀ k, ∀ j, j + k = g₀ + 1 → P j := by
    intro k
    induction k with
    | zero => intro j hj; rw [show j = g₀ + 1 by omega]; exact hbaseP
    | succ k ih => intro j hj; exact step j (by omega) (ih (j + 1) (by omega))
  intro j hj
  exact all (g₀ + 1 - j) j (by omega)

end IsotropicDrift.Construction

end
