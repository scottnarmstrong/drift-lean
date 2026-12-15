/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle

/-!
# The order on the constants of Section 8, and upper bounds (Section 8)

`κ ≤ κ'` means that `κ'` has the same fixed bumps and weaker numerical constants: a larger bound
`C`, smaller thresholds `c_⋆`, `g_⋆`, `v_⋆`, a larger threshold `R_⋆` and larger lower bounds on
`m₋₂`. There is one clause for each data field of `KitConstants`.

`KitConstants.NumLE` is the part of the order that concerns the numbers only. Neither the standing
assumptions nor the specifications of the operators mention the bumps (`KitSpec` does, through the
two equations for `kit.mollifier` and `kit.partition`), so constants chosen with different bumps
can still be merged: `KitConstants.exists_numUpper` produces an upper bound, in the numerical
order, with the bumps of any prescribed member.
-/

@[expose] public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace KitConstants

/-- The numerical part of the order on `KitConstants`: every bound of `κ'` is at least as weak as
the corresponding bound of `κ`. The bumps are not compared. -/
structure NumLE (κ κ' : KitConstants d) : Prop where
  C_le : κ.C ≤ κ'.C
  cStar_le : κ'.cStar ≤ κ.cStar
  RStar_le : κ.RStar ≤ κ'.RStar
  gStar_le : κ'.gStar ≤ κ.gStar
  vStar_le : κ'.vStar ≤ κ.vStar
  mThr_le : ∀ (K : DimensionalConstants d) (α : ℝ), κ.mThr K α ≤ κ'.mThr K α

/-- The order on `KitConstants`: the same bumps, and the numerical order `NumLE`. -/
structure IsLE (κ κ' : KitConstants d) : Prop extends NumLE κ κ' where
  mollifier_eq : κ.mollifier = κ'.mollifier
  partition_eq : κ.partition = κ'.partition

/-- The numerical order is reflexive. -/
theorem NumLE.refl (κ : KitConstants d) : NumLE κ κ :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ _ => le_rfl⟩

/-- The numerical order is transitive. -/
theorem NumLE.trans {κ₁ κ₂ κ₃ : KitConstants d} (h : NumLE κ₁ κ₂) (h' : NumLE κ₂ κ₃) :
    NumLE κ₁ κ₃ :=
  ⟨h.C_le.trans h'.C_le, h'.cStar_le.trans h.cStar_le, h.RStar_le.trans h'.RStar_le,
    h'.gStar_le.trans h.gStar_le, h'.vStar_le.trans h.vStar_le,
    fun K α => (h.mThr_le K α).trans (h'.mThr_le K α)⟩

instance : Preorder (KitConstants d) where
  le := IsLE
  le_refl κ := ⟨NumLE.refl κ, rfl, rfl⟩
  le_trans _ _ _ h h' := ⟨h.toNumLE.trans h'.toNumLE, h.mollifier_eq.trans h'.mollifier_eq,
    h.partition_eq.trans h'.partition_eq⟩

/-- The clauses of the order on `KitConstants`. -/
theorem le_iff {κ κ' : KitConstants d} : κ ≤ κ' ↔ IsLE κ κ' := Iff.rfl

/-- The order on `KitConstants` implies the numerical order. -/
theorem numLE_of_le {κ κ' : KitConstants d} (h : κ ≤ κ') : NumLE κ κ' := (le_iff.1 h).toNumLE

/-- The merged constants of `κ₁` and `κ₂`, with the bumps of `κ₁`: the larger of the two bounds
and lower bounds, the smaller of the two smallness thresholds. -/
def merge (κ₁ κ₂ : KitConstants d) : KitConstants d where
  mollifier := κ₁.mollifier
  mollifier_spec := κ₁.mollifier_spec
  partition := κ₁.partition
  partition_spec := κ₁.partition_spec
  C := max κ₁.C κ₂.C
  one_le_C := κ₁.one_le_C.trans (le_max_left _ _)
  cStar := min κ₁.cStar κ₂.cStar
  cStar_pos := lt_min κ₁.cStar_pos κ₂.cStar_pos
  RStar := max κ₁.RStar κ₂.RStar
  RStar_pos := κ₁.RStar_pos.trans_le (le_max_left _ _)
  gStar := min κ₁.gStar κ₂.gStar
  gStar_pos := lt_min κ₁.gStar_pos κ₂.gStar_pos
  vStar := min κ₁.vStar κ₂.vStar
  vStar_pos := lt_min κ₁.vStar_pos κ₂.vStar_pos
  mThr K α := max (κ₁.mThr K α) (κ₂.mThr K α)

/-- The first argument is below the merged constants. -/
theorem le_merge_left (κ₁ κ₂ : KitConstants d) : κ₁ ≤ merge κ₁ κ₂ :=
  ⟨⟨le_max_left _ _, min_le_left _ _, le_max_left _ _, min_le_left _ _, min_le_left _ _,
    fun _ _ => le_max_left _ _⟩, rfl, rfl⟩

/-- The second argument is numerically below the merged constants. -/
theorem numLE_merge_right (κ₁ κ₂ : KitConstants d) : NumLE κ₂ (merge κ₁ κ₂) :=
  ⟨le_max_right _ _, min_le_right _ _, le_max_right _ _, min_le_right _ _, min_le_right _ _,
    fun _ _ => le_max_right _ _⟩

/-- The second argument is below the merged constants if it has the bumps of the first. -/
theorem le_merge_right {κ₁ κ₂ : KitConstants d} (hΦ : κ₂.mollifier = κ₁.mollifier)
    (hπ : κ₂.partition = κ₁.partition) : κ₂ ≤ merge κ₁ κ₂ :=
  ⟨numLE_merge_right κ₁ κ₂, hΦ, hπ⟩

/-- A finite family of constants, with arbitrary bumps, has a numerical upper bound above `κ₀`
which keeps the bumps of `κ₀`. -/
theorem exists_numUpper {ι : Type*} [Finite ι] (κ₀ : KitConstants d) (κ : ι → KitConstants d) :
    ∃ κ' : KitConstants d, κ₀ ≤ κ' ∧ ∀ i, NumLE (κ i) κ' := by
  have key : ∀ s : Set ι, s.Finite → ∃ κ' : KitConstants d, κ₀ ≤ κ' ∧ ∀ i ∈ s, NumLE (κ i) κ' := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨κ₀, le_rfl, fun i hi => hi.elim⟩
    | @insert a s _ _ ih =>
      obtain ⟨κ', h₀, h⟩ := ih
      refine ⟨merge κ' (κ a), h₀.trans (le_merge_left _ _), fun i hi => ?_⟩
      rcases Set.mem_insert_iff.1 hi with rfl | hi
      · exact numLE_merge_right _ _
      · exact (h i hi).trans (numLE_of_le (le_merge_left _ _))
  obtain ⟨κ', h₀, h⟩ := key Set.univ Set.finite_univ
  exact ⟨κ', h₀, fun i => h i (Set.mem_univ i)⟩

/-- A finite family of constants with the bumps of `κ₀` has an upper bound above `κ₀`. -/
theorem exists_upper_of_base {ι : Type*} [Finite ι] (κ₀ : KitConstants d)
    (κ : ι → KitConstants d) (hΦ : ∀ i, (κ i).mollifier = κ₀.mollifier)
    (hπ : ∀ i, (κ i).partition = κ₀.partition) :
    ∃ κ' : KitConstants d, κ₀ ≤ κ' ∧ ∀ i, κ i ≤ κ' := by
  obtain ⟨κ', h₀, h⟩ := exists_numUpper κ₀ κ
  exact ⟨κ', h₀, fun i => ⟨h i, (hΦ i).trans (le_iff.1 h₀).mollifier_eq,
    (hπ i).trans (le_iff.1 h₀).partition_eq⟩⟩

/-- A nonempty finite family of constants with the same bumps has an upper bound. -/
theorem exists_upper {ι : Type*} [Finite ι] [Nonempty ι] (κ : ι → KitConstants d)
    (hΦ : ∀ i j, (κ i).mollifier = (κ j).mollifier)
    (hπ : ∀ i j, (κ i).partition = (κ j).partition) :
    ∃ κ' : KitConstants d, ∀ i, κ i ≤ κ' := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨κ', _, h⟩ :=
    exists_upper_of_base (κ i₀) κ (fun i => hΦ i i₀) (fun i => hπ i i₀)
  exact ⟨κ', h⟩

/-- Two properties of the constants that persist under the numerical order and are each satisfied
by some constants are satisfied simultaneously. This merges separately chosen constants, even if
they were chosen with different bumps. -/
theorem exists_and {P Q : KitConstants d → Prop}
    (hP : ∀ κ κ', NumLE κ κ' → P κ → P κ') (hQ : ∀ κ κ', NumLE κ κ' → Q κ → Q κ')
    (h : ∃ κ, P κ) (h' : ∃ κ, Q κ) : ∃ κ, P κ ∧ Q κ := by
  obtain ⟨κ₁, h₁⟩ := h
  obtain ⟨κ₂, h₂⟩ := h'
  exact ⟨merge κ₁ κ₂, hP _ _ (numLE_of_le (le_merge_left _ _)) h₁,
    hQ _ _ (numLE_merge_right _ _) h₂⟩

/-- The standing assumptions of Section 8 pass to numerically smaller constants. -/
theorem Standing.anti_num {κ κ' : KitConstants d} {p : ConstructionParams d}
    (hs : κ'.Standing p) (h : NumLE κ κ') : κ.Standing p := by
  obtain ⟨hd, hc, hR, hg, hsum, hv, hm⟩ := hs
  exact ⟨hd, hc.trans h.cStar_le, h.RStar_le.trans hR, hg.trans h.gStar_le, hsum,
    hv.trans h.vStar_le, (h.mThr_le _ _).trans hm⟩

/-- The standing assumptions of Section 8 are antitone in the constants (Section 8). -/
theorem Standing.anti {κ κ' : KitConstants d} {p : ConstructionParams d} (h : κ ≤ κ')
    (hs : κ'.Standing p) : κ.Standing p :=
  hs.anti_num (numLE_of_le h)

end KitConstants

end IsotropicDrift.Construction

end
