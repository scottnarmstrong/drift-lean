/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Atoms
import IsotropicDrift.Proofs.UpdateSubstepLocal.Induction

/-!
# `AgreeBelow` from agreement of the realizations on a run up to stage `n`

`subLoc_agreeBelow_of_realAgree` with `IsRunUpTo p kit P X run n` in place of
`IsRunUpTo p kit P X run (n + 1)`. Duplicates it.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **`AgreeBelow` from agreement of the realizations** (H1): two realizations which agree a.e.
on `V^{(30 r_n)}` through level `m_n` have histories which agree on the open bounded set `V`
below the update of step `n`. -/
theorem aclose_agreeBelow_of_realAgree {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P X run n)
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω ω' : RealSpace d p.Lam}
    {V : Set (Vec d)} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hm : ∀ k ≤ n, p.S.m k ≤ p.S.m n) (hr : ∀ k ≤ n, p.S.r k ≤ p.S.r n)
    (hr0 : ∀ k, 0 < p.S.r k)
    (h : SubLocRealAgree (p.S.m n) (thicken (30 * p.S.r n) V) ω.1 ω'.1) :
    (RepairCtx.ofRun p (good p kit run) run ω.1).AgreeBelow
      (RepairCtx.ofRun p (good p kit run) run ω'.1) V n := by
  have hVsub : V ⊆ thicken (30 * p.S.r n) V := subLoc_subset_thicken _ _
  refine ⟨fun k hk => ?_, ae_restrict_of_ae_restrict_of_subset hVsub h.1,
    fun m hm' => ae_restrict_of_ae_restrict_of_subset hVsub (h.2 m hm')⟩
  have hrk := hr k hk
  have hrk0 := hr0 k
  have hI := hInd k hk
  have h12 : SubLocRealAgree (p.S.m k) (thicken (12 * p.S.r k) V) ω.1 ω'.1 :=
    h.mono (subLoc_thicken_mono (by linarith only [hrk, hrk0]) Subset.rfl) (hm k hk)
  obtain ⟨hs1, hs2, hs3⟩ := subLoc_state_agree hI.h1_state.1 hV hVb h12
    (hRun.state_representative k hk ω.1)
    (hRun.state_representative k hk ω'.1)
  refine ⟨hs1, hs2, hs3, fun y hy => ?_⟩
  refine subLoc_events_agree hI.h1_events.1 (h.mono ?_ (hm k hk))
  exact (subLoc_cube_subset_thicken (by positivity) hy).trans
    (subLoc_thicken_mono (by linarith only [hrk, hrk0]) Subset.rfl)

end IsotropicDrift.Construction

end
