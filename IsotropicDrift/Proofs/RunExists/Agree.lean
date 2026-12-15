/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.RunObligations.Prefix

/-!
# Runs which agree on a prefix (Section 6)

Two run assignments agree through stage `N` when they have the same reference scalars and
states through `N` and the same updates and substep residuals before `N`. The finite-prefix
run relation and `𝒮(i)`, `i ≤ N`, depend only on these coordinates.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Agreement of the coordinates of two runs which are read through stage `N`. -/
structure ExistsRunAgree (N : ℕ) (r r' : Run d) : Prop where
  sigma : ∀ j ≤ N, r.sigma j = r'.sigma j
  state : ∀ j ≤ N, r.state j = r'.state j
  upd : ∀ j < N, r.upd j = r'.upd j
  subResid : ∀ j < N, r.subResid j = r'.subResid j

namespace ExistsRunAgree

variable {N M : ℕ} {r r' r'' : Run d}

theorem refl (N : ℕ) (r : Run d) : ExistsRunAgree N r r :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem mono (h : ExistsRunAgree N r r') (hM : M ≤ N) : ExistsRunAgree M r r' :=
  ⟨fun j hj => h.sigma j (hj.trans hM), fun j hj => h.state j (hj.trans hM),
    fun j hj => h.upd j (hj.trans_le hM), fun j hj => h.subResid j (hj.trans_le hM)⟩

theorem trans (h : ExistsRunAgree N r r') (h' : ExistsRunAgree N r' r'') :
    ExistsRunAgree N r r'' :=
  ⟨fun j hj => (h.sigma j hj).trans (h'.sigma j hj),
    fun j hj => (h.state j hj).trans (h'.state j hj),
    fun j hj => (h.upd j hj).trans (h'.upd j hj),
    fun j hj => (h.subResid j hj).trans (h'.subResid j hj)⟩

/-- The good events through `N` depend only on the prefix. -/
theorem good_eq (h : ExistsRunAgree N r r') (p : ConstructionParams d) (kit : Kit d) :
    ∀ j ≤ N, good p kit r j = good p kit r' j :=
  good_congr_prefix p kit h.sigma h.state h.upd h.subResid

/-- `𝒮(i)`, `i ≤ N`, depends only on the prefix. -/
theorem inductionHypothesis (h : ExistsRunAgree N r r') {p : ConstructionParams d}
    {kit : Kit d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    {i : ℕ} (hi : i ≤ N) (hI : InductionHypothesis p kit P X r i) :
    InductionHypothesis p kit P X r' i := by
  have hs := h.state i hi
  have hσ := h.sigma i hi
  have hG := h.good_eq p kit i hi
  obtain ⟨h1s, h1e, h2, h3σ, h3, h4, h5, h6⟩ := hI
  rw [hs] at h1s h2 h3 h4 h6
  rw [hG] at h1e h4 h5
  rw [hσ] at h3σ h4
  exact ⟨h1s, h1e, h2, h3σ, h3, h4, h5, h6⟩

/-- The run relation through `N` depends only on the prefix. -/
theorem isRunUpTo (h : ExistsRunAgree N r r') {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    (hr : IsRunUpTo p kit P X r N) : IsRunUpTo p kit P X r' N where
  state_zero ω := by rw [← h.state 0 (Nat.zero_le N)]; exact hr.state_zero ω
  sigma_zero := by rw [← h.sigma 0 (Nat.zero_le N)]; exact hr.sigma_zero
  sigma_succ n hn := by
    unfold IsStepReferenceScalar
    rw [← h.state n hn.le, ← h.sigma n hn.le, ← h.sigma (n + 1) hn]
    exact hr.sigma_succ n hn
  step n hn ω hω :=
    (stepRel_congr_prefix p kit hn h.sigma h.state h.upd h.subResid ω).mp (hr.step n hn ω hω)
  off n hn ω hω := by
    rw [← h.state (n + 1) hn, ← h.upd n hn, ← h.subResid n hn]
    exact hr.off n hn ω hω
  state_representative n hn ω := by rw [← h.state n hn]; exact hr.state_representative n hn ω
  upd_representative n hn ω := by rw [← h.upd n hn]; exact hr.upd_representative n hn ω

end ExistsRunAgree

end IsotropicDrift.Construction

end
