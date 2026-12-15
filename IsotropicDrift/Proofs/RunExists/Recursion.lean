/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.RunExists.Agree
import IsotropicDrift.Construction.Representative

/-!
# The recursion constructing a run (Section 6)

Runs through stages `0, 1, 2, …` are chosen successively, each agreeing with the previous one
on its prefix, together with `𝒮(i)` up to their stage. The diagonal run satisfies every finite
prefix relation, hence the run relation.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A run exists when the initial reference scalar exists, `𝒮(0)` holds on every run through
stage `0`, `𝒮(n+1)` follows from `𝒮(0), …, 𝒮(n)`, and every run through stage `n` with
`𝒮(i)`, `i ≤ n`, extends to stage `n + 1`. -/
theorem existsrun_of_extend {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    (hsigma0 : ∃ σ : ℝ,
      IsMeanReferenceScalar P (triadicCube d (p.S.m 0)) (fun ω => (X ω).a) σ)
    (hzero : ∀ run : Run d, IsRunUpTo p kit P X run 0 → InductionHypothesis p kit P X run 0)
    (hsucc : ∀ (run : Run d) (n : ℕ), IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      InductionHypothesis p kit P X run (n + 1))
    (hextend : ∀ (r : Run d) (n : ℕ), IsRunUpTo p kit P X r n →
      (∀ i ≤ n, InductionHypothesis p kit P X r i) →
      ∃ r' : Run d, ExistsRunAgree n r r' ∧ IsRunUpTo p kit P X r' (n + 1)) :
    ∃ run : Run d, IsRun p kit P X run := by
  classical
  let Good (N : ℕ) (r : Run d) : Prop :=
    IsRunUpTo p kit P X r N ∧ ∀ i ≤ N, InductionHypothesis p kit P X r i
  have hbase : ∃ r : Run d, Good 0 r := by
    obtain ⟨σ, hσ⟩ := hsigma0
    let r : Run d := ⟨fun _ => σ, fun _ _ => State.initial, fun _ _ => FieldPair.one,
      fun _ _ _ _ => 0⟩
    have hr : IsRunUpTo p kit P X r 0 :=
      { state_zero := fun _ => rfl
        sigma_zero := hσ
        sigma_succ := fun n hn => absurd hn (Nat.not_lt_zero n)
        step := fun n hn => absurd hn (Nat.not_lt_zero n)
        off := fun n hn => absurd hn (Nat.not_lt_zero n)
        state_representative := fun _ _ _ => FieldPair.one_isRepresentative
        upd_representative := fun n hn => absurd hn (Nat.not_lt_zero n) }
    refine ⟨r, hr, fun i hi => ?_⟩
    obtain rfl := Nat.le_zero.mp hi
    exact hzero r hr
  have hnext (N : ℕ) (x : {r : Run d // Good N r}) :
      ∃ y : {r : Run d // Good (N + 1) r}, ExistsRunAgree N x.1 y.1 := by
    obtain ⟨r', hag, hr'⟩ := hextend x.1 N x.2.1 x.2.2
    have hI : ∀ i ≤ N, InductionHypothesis p kit P X r' i :=
      fun i hi => hag.inductionHypothesis hi (x.2.2 i hi)
    refine ⟨⟨r', hr', fun i hi => ?_⟩, hag⟩
    rcases Nat.le_succ_iff.mp hi with hi | rfl
    · exact hI i hi
    · exact hsucc r' N hr' hI
  choose next hag using hnext
  obtain ⟨r₀, h₀⟩ := hbase
  let R (N : ℕ) : {r : Run d // Good N r} :=
    Nat.rec (motive := fun N => {r : Run d // Good N r}) ⟨r₀, h₀⟩ next N
  have hR (j N : ℕ) (h : j ≤ N) : ExistsRunAgree j (R j).1 (R N).1 := by
    induction N, h using Nat.le_induction with
    | base => exact ExistsRunAgree.refl _ _
    | succ N h ih => exact ih.trans ((hag N (R N)).mono h)
  let run : Run d :=
    ⟨fun n => (R n).1.sigma n, fun n => (R n).1.state n, fun n => (R (n + 1)).1.upd n,
      fun n => (R (n + 1)).1.subResid n⟩
  have hrun (N : ℕ) : ExistsRunAgree N (R N).1 run :=
    { sigma := fun j hj => ((hR j N hj).sigma j le_rfl).symm
      state := fun j hj => ((hR j N hj).state j le_rfl).symm
      upd := fun j hj => ((hR (j + 1) N hj).upd j (Nat.lt_succ_self j)).symm
      subResid := fun j hj => ((hR (j + 1) N hj).subResid j (Nat.lt_succ_self j)).symm }
  exact ⟨run, isRun_iff_forall_upTo.mpr fun N => (hrun N).isRunUpTo (R N).2.1⟩

end IsotropicDrift.Construction

end
