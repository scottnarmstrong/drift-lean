/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.RecordsSeal.NoRejAbsorb

/-!
# `p.records`, step 3–4: a ball followed through the absorption rounds (Section 13)

A ball `b₀` of the first core merge meeting `z + 40T□₀` is followed through the rounds
`j = 0, …`: the ball containing it after round `j` contains the balls `B̄_{6 r̂_β}(x_β)` of the labels
`β` of the generation of every earlier round which meet `b₀`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- **Chain of the absorption rounds** (Section 13): by induction on the number `j` of rounds. -/
theorem recordsSeal_chain (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ}
    {u T Rw : ℝ} {N m : ℕ} (hn : 8 ≤ n) (hu : 0 ≤ u)
    (hA : ∀ q ∈ c.activeAfter n, c.IsRecord q) (hb : ∀ h, 0 < c.bRad h)
    (hIn : IsMergeInput u (c.coreInputs (c.activeAfter n) n))
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hLabel : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤ u)
    (hlab : LabelCountFive c.p.S (c.st n).labels)
    (hRw : 0 < Rw)
    (hc1 : ∀ j < m, Rw + 4 * ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u) +
      2 * ((c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n *
        ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u) +
        4 * ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u)) ≤ 58 * T)
    (hc2 : ∀ j < m, (c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n *
        ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u) +
        3 * ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u) <
      c.p.S.r (max 9 (n - 3) + j) / 2)
    (hNW : 5 * (N - 1) + 5 * (20 + N) ≤ c.p.capW1 n)
    (hcap : ∀ h, n ≤ h + 8 → h + 5 ≤ n + 1 → c.p.S.capN (h + 8) ≤ N)
    (hcapL : ∀ j < m, c.p.S.capN (max 9 (n - 3) + j + 3) ≤ N)
    (hcnt : ∀ h, h ≤ n → n ≤ h + 8 →
      {S | c.IsRawSites h S ∧
        (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty}.encard <
          c.p.S.capN (h + 8))
    {b₀ : CoreBall d} (hb₀ : b₀ ∈ c.coresAfter (c.activeAfter n) n 0)
    (hmeet : (b₀.carrier ∩ cube (latticePoint z) Rw).Nonempty) :
    ∀ j ≤ m, ∃ b ∈ c.coresAfter (c.activeAfter n) n j, b₀.carrier ⊆ b.carrier ∧
      b₀.ancestry ⊆ b.ancestry ∧
      ∀ j' < j, ∀ β ∈ (c.st n).labels, β.generation = max 9 (n - 3) + j' →
        ((RepairCtx.labelBall β).carrier ∩ b₀.carrier).Nonempty →
          (RepairCtx.labelBall β).carrier ⊆ b.carrier ∧ Sum.inr β ∈ b.ancestry := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨b₀, hb₀, Subset.rfl, Subset.rfl, fun j' hj' => absurd hj' (by omega)⟩
  | succ j ih =>
    intro hj
    obtain ⟨b, hbA, hsub, hanc, hlabs⟩ := ih (by omega)
    obtain ⟨y, hy0, hyc⟩ := hmeet
    obtain ⟨b', hb', hsub', hanc', hstep⟩ := recordsSeal_absorb_step c (T := T) (Rw := Rw)
      (N := N) (j := j) hn hu hA hb hIn hH hLabel hlab rfl hRw (hc1 j (by omega))
      (hc2 j (by omega)) hNW hcap (hcapL j (by omega)) hcnt hbA ⟨y, hsub hy0, hyc⟩
    refine ⟨b', hb', hsub.trans hsub', hanc.trans hanc', fun j' hj' β hβ hgen hmt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
    · obtain ⟨h1, h2⟩ := hlabs j' hlt β hβ hgen hmt
      exact ⟨h1.trans hsub', hanc' h2⟩
    · obtain ⟨y', hy'L, hy'b⟩ := hmt
      exact hstep β hβ hgen ⟨y', hy'L, hsub hy'b⟩

end IsotropicDrift.Construction.RecordsSeal

end
