/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.LocalRules
import IsotropicDrift.Proofs.LocalComp.Composition
import IsotropicDrift.Proofs.ContractionStep.FailureLocal

/-!
# The inputs of `p.records` are measurable on the enlarged window (Section 5)

Ported from the proof of `isLocalState_comp` (`Proofs/LocalComp/Composition.lean`, whose helpers are
private): the σ-algebra `recordsInputSigma` on the window `U^{(3T)}` is contained in
`F_{m_{n+1}}(U^{(12T)})` when the stages `k ≤ n` are local with reach `12 r_k` and the events with
reach `30 r_k`, the update is local with reach `9T`, and `30 r_k ≤ 9T`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem thicken_subset_thicken_of_le {R S : ℝ} (h : R ≤ S) (U : Set (PDE.Vec d)) :
    thicken R U ⊆ thicken S U := by
  rintro x (hx | ⟨y, hy, hxy⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨y, hy, hxy.trans_le h⟩

theorem thicken_thicken_subset_add {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (U : Set (PDE.Vec d)) : thicken R (thicken S U) ⊆ thicken (R + S) U := by
  rintro x (hx | ⟨y, hy, hxy⟩)
  · exact thicken_subset_thicken_of_le (le_add_of_nonneg_left hR) U hx
  · rcases hy with hy | ⟨z, hz, hyz⟩
    · exact Or.inr ⟨y, hy, hxy.trans_le (le_add_of_nonneg_right hS)⟩
    · exact Or.inr ⟨z, hz, (dist_triangle x y z).trans_lt (add_lt_add hxy hyz)⟩

theorem cube_subset_thicken_of_mem {R : ℝ} (hR : 0 ≤ R)
    {V : Set (PDE.Vec d)} {y : PDE.Vec d} (hy : y ∈ V) :
    cube y (2 * R) ⊆ thicken R V := by
  intro x hx
  obtain rfl | hpos := hR.eq_or_lt
  · have hxy : x = y := by
      funext i
      have hi : y i - (2 * (0 : ℝ)) / 2 < x i ∧ x i < y i + (2 * (0 : ℝ)) / 2 :=
        hx i (mem_univ i)
      exfalso
      linarith only [hi.1, hi.2]
    exact Or.inl (hxy.symm ▸ hy)
  · refine Or.inr ⟨y, hy, (dist_pi_lt_iff hpos).mpr fun i => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hi : y i - (2 * R) / 2 < x i ∧ x i < y i + (2 * R) / 2 := hx i (mem_univ i)
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩

theorem isOpen_thicken' {R : ℝ} {U : Set (PDE.Vec d)} (hU : IsOpen U) :
    IsOpen (thicken R U) := by
  have : thicken R U = U ∪ Metric.thickening R U := by
    ext x
    exact or_congr Iff.rfl Metric.mem_thickening_iff.symm
  rw [this]
  exact hU.union Metric.isOpen_thickening

theorem isBounded_thicken' {R : ℝ} {U : Set (PDE.Vec d)}
    (hU : Bornology.IsBounded U) : Bornology.IsBounded (thicken R U) := by
  have : thicken R U = U ∪ Metric.thickening R U := by
    ext x
    exact or_congr Iff.rfl Metric.mem_thickening_iff.symm
  rw [this]
  exact hU.union hU.thickening

/-- Measurability into `stateSigma U` is measurability of the three families of observables. -/
theorem measurable_stateSigma_iff' {α : Type*} {M : MeasurableSpace α}
    {U : Set (PDE.Vec d)} {f : α → State d} :
    Measurable[M, stateSigma U] f ↔
      Measurable[M] (fun a => localIntegrals U (f a).fields.values) ∧
      (∀ A : Set (Label d), MeasurableSet A →
        Measurable[M] (fun a => (labelsMeeting U (f a).labels ∩ A).encard)) ∧
      (∀ A : Set (PendingEntry d), MeasurableSet A →
        Measurable[M] (fun a => (pendingMeeting U (f a).pending ∩ A).encard)) := by
  unfold stateSigma fieldPairSigma
  simp only [measurable_iff_comap_le, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, sup_le_iff, iSup_le_iff, Function.comp_def, and_assoc]
  rfl

/-- The records input σ-algebra on `U^{(3T)}` lies in `F_{m_{n+1}}(U^{(12T)})`
(Section 5, Section 6). -/
theorem recordsInputSigma_le {p : ConstructionParams d} {run : Run d}
    {E : ℕ → (Fin d → ℤ) → Realization d → Prop} {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (hm : ∀ k ≤ n, p.S.m k ≤ p.S.m (n + 1)) (hr : ∀ k ≤ n, 30 * p.S.r k ≤ 9 * T)
    (hst : ∀ k ≤ n, IsLocalState p.Lam (p.S.m k) (12 * p.S.r k) (run.state k))
    (hev : ∀ k ≤ n, IsLocalEvents p.Lam (p.S.m k) (30 * p.S.r k) (E k))
    (hup : IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * T) (run.upd n))
    {U : Set (PDE.Vec d)}
    (hV : IsOpen (thicken (3 * T) U)) (hVb : Bornology.IsBounded (thicken (3 * T) U)) :
    recordsInputSigma p run E n (thicken (3 * T) U) ≤
      realSigmaOn p.Lam (p.S.m (n + 1)) (thicken (12 * T) U) := by
  have hr0 : ∀ k, 0 ≤ p.S.r k := fun k => by unfold ScaleParameters.r; positivity
  unfold recordsInputSigma
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · refine iSup_le fun k => ?_
    have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.2
    have h1 := ((hst k hk).mono (hm k hk) le_rfl) (thicken (3 * T) U) hV hVb
    have h2 := (measurable_stateSigma_iff'.mpr h1).mono
      (realSigmaOn_mono_region (Lam := p.Lam) (m := p.S.m (n + 1))
        ((thicken_thicken_subset_add (by have := hr0 k; positivity) (by positivity) U).trans
          (thicken_subset_thicken_of_le (S := 12 * T)
            (by linarith only [hr k hk, hr0 k]) U)))
      le_rfl
    exact measurable_iff_comap_le.mp h2
  · refine MeasurableSpace.generateFrom_le ?_
    rintro A ⟨k, z, hz, rfl⟩
    have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.2
    have h1 := (hev k hk).mono (hm k hk) le_rfl z
    exact realSigmaOn_mono_region
      ((cube_subset_thicken_of_mem (by have := hr0 k; positivity) hz).trans
        ((thicken_thicken_subset_add (by have := hr0 k; positivity) (by positivity) U).trans
          (thicken_subset_thicken_of_le (S := 12 * T)
            (by linarith only [hr k hk, hr0 k]) U))) _ h1
  · exact measurable_iff_comap_le.mp
      ((hup _ hV hVb).mono (realSigmaOn_mono_region
        ((thicken_thicken_subset_add (by positivity) (by positivity) U).trans
          (thicken_subset_thicken_of_le (S := 12 * T) (by linarith only) U))) le_rfl)
  · exact realSigmaOn_mono_region
      (thicken_subset_thicken_of_le (R := 3 * T) (S := 12 * T) (by linarith only [hT]) U)

end IsotropicDrift.Construction

end
