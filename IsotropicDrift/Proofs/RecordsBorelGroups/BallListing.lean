/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.RandomSets
public import IsotropicDrift.Construction.Merge
public import PDEFoundation.Ambient.EuclideanNorm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Random families of weighted balls (Section 13, "hence Borel")

The cores, candidates and groups of the repair are random locally finite families of weighted
balls with an ancestry.  A *ball listing* gives the centre, radius and weight of the `j`-th ball
as measurable functions and its ancestry as a random set of indices of a base listing `β` of the
possible ancestors.  The listing is injective, so that the next level of the construction can use
it as its base listing.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {ι : Type*}

/-- The data of a random countable family of weighted balls. -/
structure RbgBalls (Ω : Type*) [MeasurableSpace Ω] (d : ℕ) where
  /-- The indices of the balls present. -/
  S : Ω → Set ℕ
  /-- Centres. -/
  c : ℕ → Ω → PDE.Vec d
  /-- Radii. -/
  r : ℕ → Ω → ℝ
  /-- Weights. -/
  w : ℕ → Ω → ℕ
  /-- Ancestries, as sets of base indices. -/
  M : ℕ → Ω → Set ℕ
  hS : ∀ j, Measurable fun ω => j ∈ S ω
  hc : ∀ j, Measurable (c j)
  hr : ∀ j, Measurable (r j)
  hw : ∀ j, Measurable (w j)
  hM : ∀ j i, Measurable fun ω => i ∈ M j ω

namespace RbgBalls

variable (L : RbgBalls Ω d) (β : ℕ → Ω → ι)

/-- The `j`-th ball, with the ancestors given by the base listing `β`. -/
@[expose] def ball (j : ℕ) (ω : Ω) : MBall d ι :=
  ⟨L.c j ω, L.r j ω, L.w j ω, (fun i => β i ω) '' L.M j ω⟩

/-- The family of balls present. -/
@[expose] def family (ω : Ω) : Set (MBall d ι) := (fun j => L.ball β j ω) '' L.S ω

/-- The invariants of the families of the repair: the ancestry is a finite nonempty set of base
indices of `T`, the radius is positive and the weight at least one. -/
@[expose] def Good (T : Ω → Set ℕ) : Prop :=
  ∀ ω, ∀ j ∈ L.S ω, L.M j ω ⊆ T ω ∧ (L.M j ω).Finite ∧ (L.M j ω).Nonempty ∧
    0 < L.r j ω ∧ 1 ≤ L.w j ω

/-- Equality of the data of two balls. -/
@[expose] def Same (j k : ℕ) (ω : Ω) : Prop :=
  L.c j ω = L.c k ω ∧ L.r j ω = L.r k ω ∧ L.w j ω = L.w k ω ∧
    ∀ i, i ∈ L.M j ω ↔ i ∈ L.M k ω

theorem measurable_same (j k : ℕ) : Measurable fun ω => L.Same j k ω :=
  ((L.hc j).eq (L.hc k)).and (((L.hr j).eq (L.hr k)).and (((L.hw j).eq (L.hw k)).and
    (Measurable.forall fun i => (L.hM j i).iff (L.hM k i))))

theorem ball_eq_iff {T : Ω → Set ℕ} {β : ℕ → Ω → ι} (hβ : ∀ ω, InjOn (fun i => β i ω) (T ω))
    (hL : L.Good T) {ω : Ω} {j k : ℕ} (hj : j ∈ L.S ω) (hk : k ∈ L.S ω) :
    L.ball β j ω = L.ball β k ω ↔ L.Same j k ω := by
  have himg : (fun i => β i ω) '' L.M j ω = (fun i => β i ω) '' L.M k ω ↔
      L.M j ω = L.M k ω :=
    (hβ ω).image_eq_image_iff (hL ω j hj).1 (hL ω k hk).1
  unfold ball Same
  rw [MBall.mk.injEq, himg, Set.ext_iff]

end RbgBalls

/-- `F` is listed over the base listing `β` with base indices `T`. -/
@[expose] def RbgBallsListed (β : ℕ → Ω → ι) (T : Ω → Set ℕ) (F : Ω → Set (MBall d ι)) :
    Prop :=
  ∃ L : RbgBalls Ω d, L.Good T ∧ (∀ ω, InjOn (fun j => L.ball β j ω) (L.S ω)) ∧
    ∀ ω, L.family β ω = F ω

variable {β : ℕ → Ω → ι} {T : Ω → Set ℕ} {F G : Ω → Set (MBall d ι)}

/-- Removing the repetitions of a good family of balls. -/
theorem rbg_ballsListed_of_good (hβ : ∀ ω, InjOn (fun i => β i ω) (T ω)) (L : RbgBalls Ω d)
    (hL : L.Good T) (hF : ∀ ω, L.family β ω = F ω) : RbgBallsListed β T F := by
  let S' : Ω → Set ℕ := fun ω => {j | j ∈ L.S ω ∧ ∀ k, k < j → k ∈ L.S ω → ¬ L.Same k j ω}
  have hS' : ∀ ω, S' ω = rbgFirst (fun j => L.ball β j ω) (L.S ω) := by
    intro ω
    ext j
    refine and_congr_right fun hj => forall₂_congr fun k _ => imp_congr_right fun hk => ?_
    exact not_congr (L.ball_eq_iff hβ hL hk hj).symm
  let L' : RbgBalls Ω d :=
    { L with
      S := S'
      hS := fun j => (L.hS j).and (Measurable.forall fun k => measurable_const.imp
        ((L.hS k).imp (L.measurable_same k j).not)) }
  refine ⟨L', fun ω j hj => hL ω j hj.1, fun ω => ?_, fun ω => ?_⟩
  · change InjOn (fun j => L.ball β j ω) (S' ω)
    rw [hS' ω]
    exact rbgFirst_injOn _ _
  · change (fun j => L.ball β j ω) '' S' ω = F ω
    rw [hS' ω, rbgFirst_image]
    exact hF ω

/-- A quantifier over a listed family is an event if the predicate is an event on every listed
ball. -/
theorem rbg_measurable_exists_ball (hF : RbgBallsListed β T F) (P : Ω → MBall d ι → Prop)
    (hP : ∀ L : RbgBalls Ω d, L.Good T → ∀ j, Measurable fun ω => P ω (L.ball β j ω)) :
    Measurable fun ω => ∃ b ∈ F ω, P ω b := by
  obtain ⟨L, hL, -, hfam⟩ := hF
  have he : (fun ω => ∃ b ∈ F ω, P ω b) =
      fun ω => ∃ j, j ∈ L.S ω ∧ P ω (L.ball β j ω) := by
    funext ω
    rw [← hfam ω]
    exact propext ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ => ⟨j, hj, h⟩,
      fun ⟨j, hj, h⟩ => ⟨_, ⟨j, hj, rfl⟩, h⟩⟩
  rw [he]
  exact Measurable.exists fun j => (L.hS j).and (hP L hL j)

/-- The empty family. -/
theorem rbg_ballsListed_empty : RbgBallsListed β T fun _ => (∅ : Set (MBall d ι)) := by
  refine ⟨⟨fun _ => ∅, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => ∅,
    fun _ => measurable_const, fun _ => measurable_const, fun _ => measurable_const,
    fun _ => measurable_const, fun _ _ => measurable_const⟩,
    fun _ _ h => absurd h (notMem_empty _), fun _ => injOn_empty _, fun _ => ?_⟩
  exact image_empty _

/-- The union of two listed families. -/
theorem rbg_ballsListed_union (hβ : ∀ ω, InjOn (fun i => β i ω) (T ω))
    (hF : RbgBallsListed β T F) (hG : RbgBallsListed β T G) :
    RbgBallsListed β T fun ω => F ω ∪ G ω := by
  obtain ⟨L, hL, -, hfam⟩ := hF
  obtain ⟨L', hL', -, hfam'⟩ := hG
  let N : RbgBalls Ω d :=
    { S := fun ω => {n | (n % 2 = 0 ∧ n / 2 ∈ L.S ω) ∨ (¬ n % 2 = 0 ∧ n / 2 ∈ L'.S ω)}
      c := fun n => if n % 2 = 0 then L.c (n / 2) else L'.c (n / 2)
      r := fun n => if n % 2 = 0 then L.r (n / 2) else L'.r (n / 2)
      w := fun n => if n % 2 = 0 then L.w (n / 2) else L'.w (n / 2)
      M := fun n => if n % 2 = 0 then L.M (n / 2) else L'.M (n / 2)
      hS := fun n => (measurable_const.and (L.hS _)).or (measurable_const.and (L'.hS _))
      hc := fun n => by split_ifs <;> [exact L.hc _; exact L'.hc _]
      hr := fun n => by split_ifs <;> [exact L.hr _; exact L'.hr _]
      hw := fun n => by split_ifs <;> [exact L.hw _; exact L'.hw _]
      hM := fun n i => by split_ifs <;> [exact L.hM _ _; exact L'.hM _ _] }
  have h0 : ∀ ω n, n % 2 = 0 → N.ball β n ω = L.ball β (n / 2) ω := fun ω n h => by
    simp only [RbgBalls.ball, N, ite_eq_left h]
  have h1 : ∀ ω n, ¬ n % 2 = 0 → N.ball β n ω = L'.ball β (n / 2) ω := fun ω n h => by
    simp only [RbgBalls.ball, N, ite_eq_right h]
  refine rbg_ballsListed_of_good hβ N (fun ω n hn => ?_) fun ω => ?_
  · rcases hn with ⟨h, hn⟩ | ⟨h, hn⟩
    · simp only [N, ite_eq_left h]
      exact hL ω _ hn
    · simp only [N, ite_eq_right h]
      exact hL' ω _ hn
  · rw [← hfam ω, ← hfam' ω]
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨n, ⟨h, hn⟩ | ⟨h, hn⟩, rfl⟩
      · exact Or.inl ⟨_, hn, (h0 ω n h).symm⟩
      · exact Or.inr ⟨_, hn, (h1 ω n h).symm⟩
    · rintro _ ⟨k, hk, rfl⟩
      have h : (2 * k) % 2 = 0 := by omega
      have h2 : 2 * k / 2 = k := by omega
      exact ⟨2 * k, Or.inl ⟨h, by rwa [h2]⟩, by
        change N.ball β (2 * k) ω = L.ball β k ω
        rw [h0 ω _ h, h2]⟩
    · rintro _ ⟨k, hk, rfl⟩
      have h : ¬ (2 * k + 1) % 2 = 0 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      exact ⟨2 * k + 1, Or.inr ⟨h, by rwa [h2]⟩, by
        change N.ball β (2 * k + 1) ω = L'.ball β k ω
        rw [h1 ω _ h, h2]⟩

/-- Resetting all weights to one. -/
theorem rbg_ballsListed_weightOne (hβ : ∀ ω, InjOn (fun i => β i ω) (T ω))
    (hF : RbgBallsListed β T F) :
    RbgBallsListed β T fun ω =>
      (fun b : MBall d ι => ({ b with weight := 1 } : MBall d ι)) '' F ω := by
  obtain ⟨L, hL, -, hfam⟩ := hF
  let N : RbgBalls Ω d := { L with w := fun _ _ => 1, hw := fun _ => measurable_const }
  refine rbg_ballsListed_of_good hβ N (fun ω j hj => ?_) fun ω => ?_
  · obtain ⟨h1, h2, h3, h4, -⟩ := hL ω j hj
    exact ⟨h1, h2, h3, h4, le_rfl⟩
  · rw [← hfam ω, RbgBalls.family, RbgBalls.family, image_image]
    rfl

/-- The balls of a listed family satisfying a predicate which is an event on listed balls. -/
theorem rbg_ballsListed_filter (hF : RbgBallsListed β T F) (P : Ω → MBall d ι → Prop)
    (hP : ∀ L : RbgBalls Ω d, L.Good T → ∀ j, Measurable fun ω => P ω (L.ball β j ω)) :
    RbgBallsListed β T fun ω => {b | b ∈ F ω ∧ P ω b} := by
  obtain ⟨L, hL, hinj, hfam⟩ := hF
  let N : RbgBalls Ω d :=
    { L with
      S := fun ω => {j | j ∈ L.S ω ∧ P ω (L.ball β j ω)}
      hS := fun j => (L.hS j).and (hP L hL j) }
  refine ⟨N, fun ω j hj => hL ω j hj.1, fun ω => (hinj ω).mono fun j hj => hj.1,
    fun ω => ?_⟩
  change (fun j => L.ball β j ω) '' {j | j ∈ L.S ω ∧ P ω (L.ball β j ω)} =
    {b | b ∈ F ω ∧ P ω b}
  ext b
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hfam ω ▸ ⟨j, hj.1, rfl⟩, hj.2⟩
  · rintro ⟨hb, h⟩
    rw [← hfam ω] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    exact ⟨j, ⟨hj, h⟩, rfl⟩

end IsotropicDrift.Proofs.RecordsBorelGroups

end
