/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission

/-!
# `p.records`, steps 3–4: the data of the core merges

The deterministic data at one history `c` used for the non-rejection of the merges of records and
absorption on `Y = z + 40T□₀` (Section 13): the merge inputs, the caps and the scale inequalities of
`(e.rep.caps)` and `(e.rep.sizes)` in the form the argument needs, and the counts of the
records and of the labels. All fields are proved in `RecordsSeal.Scales` from `merge_caps`,
`admission_mergeInputs`, `repair_sizes` and `(H2)`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- The data of the merges of records and of absorption near `z + 40T□₀`, with `u` the bound of
the radii of the first core merge and `N = N_{t+3}`. -/
structure MergeData (c : RepairCtx d) (n : ℕ) (z : Fin d → ℤ) (u T : ℝ) (N : ℕ) : Prop where
  hn : 8 ≤ n
  hu : 0 ≤ u
  hT : 0 < T
  hA : ∀ q ∈ c.activeAfter n, c.IsRecord q
  hb : ∀ h, 0 < c.bRad h
  hIn : IsMergeInput u (c.coreInputs (c.activeAfter n) n)
  hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels
  hLabel : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤ u
  hlab : LabelCountFive c.p.S (c.st n).labels
  hs0 : (c.p.capW0 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW0 n * u + 4 * u < T / 2
  hNW0 : 5 * (N - 1) ≤ c.p.capW0 n
  hNW : 5 * (N - 1) + 5 * (20 + N) ≤ c.p.capW1 n
  hcap : ∀ h, n ≤ h + 8 → h + 5 ≤ n + 1 → c.p.S.capN (h + 8) ≤ N
  hcapL : ∀ j < n + 1 - max 9 (n - 3), c.p.S.capN (max 9 (n - 3) + j + 3) ≤ N
  hcnt : ∀ h, h ≤ n → n ≤ h + 8 →
    {S | c.IsRawSites h S ∧
      (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty}.encard <
        c.p.S.capN (h + 8)
  hc1 : ∀ j < n + 1 - max 9 (n - 3), 40 * T +
    4 * ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u) +
    2 * ((c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n *
      ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u) +
      4 * ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u)) ≤ 58 * T
  hc2 : ∀ j < n + 1 - max 9 (n - 3), (c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n *
      ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u) +
      3 * ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u) <
    c.p.S.r (max 9 (n - 3) + j) / 2

end IsotropicDrift.Construction.RecordsSeal

end
