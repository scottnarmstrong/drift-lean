/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.FixedObstacle.BallBorel
import IsotropicDrift.Proofs.FixedObstacle.BorelStages
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Enumeration
import IsotropicDrift.Proofs.FixedObstacle.Steps
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Counting retained balls from a finite input window
-/

public section

open Set MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem measurable_finite_window_count
    {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (hd : 3 ≤ d) (n : ℕ) (A t : ℝ) (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 < gHole S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1)
    {C E : Set (LBall d)} (hC : MeasurableSet C) (hE : MeasurableSet E)
    (hfin : ∀ (L : Set (LBall d)) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → IsRescaledList H A L → (L ∩ C).Finite) :
    @Measurable
      {L : Set (LBall d) // ∃ H, IsAdmissibleHierarchy S n H ∧ IsRescaledList H A L}
      ℕ∞ (MeasurableSpace.comap Subtype.val (configSigma (LBall d))) _
      (fun L => (obstacleBalls t (L.1 ∩ C) ∩ E).encard) := by
  classical
  let X := {L : Set (LBall d) // ∃ H, IsAdmissibleHierarchy S n H ∧ IsRescaledList H A L}
  let : MeasurableSpace X := MeasurableSpace.comap Subtype.val (configSigma (LBall d))
  let B₀ : LBall d := ⟨⟨0, 0, 0⟩, 0, 0⟩
  let val : Unit ⊕ LBall d → LBall d := Sum.elim (fun _ => B₀) id
  have hval : Measurable val := measurable_const.sumElim measurable_id
  obtain ⟨f, hf, hspec⟩ := exists_measurable_finite_enumeration B₀ hC
  let g (i : ℕ) (x : X) := f i x.val
  have hg' (i : ℕ) : Measurable (g i) := (hf i).comp (comap_measurable Subtype.val)
  have hfinite (x : X) : (x.val ∩ C).Finite := by
    obtain ⟨H, hH, hL⟩ := x.property
    exact hfin x.val H hH hL
  have hspec' (x : X) := hspec x.val (hfinite x)
  let active (x : X) : Finset ℕ := (hspec' x).2.2.toFinset
  have hact_iff (x : X) (i : ℕ) : i ∈ active x ↔ g i x ≠ .inl () :=
    (hspec' x).2.2.mem_toFinset
  have hactive (s : Finset ℕ) : MeasurableSet {x | active x = s} := by
    have ha (i : ℕ) : MeasurableSet {x : X | g i x ≠ .inl () ↔ i ∈ s} := by
      have hme : MeasurableSet {x : X | g i x = .inl ()} :=
        measurableSet_sum_eq_fun B₀ (hg' i) measurable_const
      by_cases hi : i ∈ s
      · simp only [hi, iff_true]
        exact hme.compl
      · simp only [hi, iff_false, ne_eq, not_not]
        exact hme
    convert MeasurableSet.iInter ha using 1
    ext x
    simp only [mem_iInter, mem_ofPred_eq, Finset.ext_iff, hact_iff]
  choose out hout houtspec using fun s : Finset ℕ =>
    exists_measurable_finite_obstacle (ι := ↥s) S hd n A t hA ht ht' hsep hm hg hgs
  let input (s : Finset ℕ) (x : X) (i : s) := val (g i.val x)
  let tests (s : Finset ℕ) (x : X) : Set s :=
    {i | out s (input s x) i ∈ Sum.inr '' E}
  have hcounter (s : Finset ℕ) : Measurable (fun x => (tests s x).encard) := by
    apply measurable_encard.comp
    apply Measurable.of_eval
    intro i
    apply measurableSet_setOfPred.mp
    apply (MeasurableSet.inr_image hE).preimage (show Measurable (fun x => out s (input s x) i) from
      (measurable_pi_apply i).comp ((hout s).comp (Measurable.of_eval fun j : s => hval.comp (hg' j.val))))
  have hcount := measurable_by_countable_cases active hactive hcounter
  convert hcount using 1
  funext x
  let s := active x
  let a := input s x
  have ha (i : s) : g i.val x = .inr (a i) := by
    have h := (hact_iff x i.val).mp i.property
    cases hh : g i.val x with
    | inl u => exact (h (by cases u; exact hh)).elim
    | inr B => simp only [a, input, hh, val, Sum.elim_inr, id_eq]
  have hir : Function.Injective a := by
    intro i j h
    exact Subtype.ext ((hspec' x).2.1 i j _ (ha i) (h.symm ▸ ha j))
  have hset : range a = x.val ∩ C := by
    rw [← (hspec' x).1]
    ext B
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, ha i⟩
    · rintro ⟨i, hi⟩
      change g i x = .inr B at hi
      have his : i ∈ s := (hact_iff x i).mpr (hi.symm ▸ Sum.inr_ne_inl)
      exact ⟨⟨i, his⟩, Sum.inr.inj ((ha ⟨i, his⟩).symm.trans hi)⟩
  obtain ⟨H, hH, hL⟩ := x.property
  have hLa : IsRescaledList H A (range a) := by
    rw [hset]
    exact ⟨hL.1.mono inter_subset_left, fun _ h => hL.2 _ h.1⟩
  let b (i : s) := val (out s a i)
  have hb (i : s) (hi : i ∈ tests s x) : out s a i = .inr (b i) ∧ b i ∈ E := by
    obtain ⟨B, hB, he⟩ := hi
    change Sum.inr B = out s a i at he
    have hEq : b i = B := by simp only [b, ← he, val, Sum.elim_inr, id_eq]
    exact ⟨he.symm.trans (congrArg Sum.inr hEq.symm), hEq.symm ▸ hB⟩
  have hE' : b '' tests s x = obstacleBalls t (range a) ∩ E := by
    ext B
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨((houtspec s a H hir hH hLa i (b i)).mp (hb i hi).1).1, (hb i hi).2⟩
    · rintro ⟨⟨Q, hQ, rfl⟩, hQE⟩
      obtain ⟨_, ⟨i, rfl⟩, hQ'⟩ :=
        (mem_retained_iff t (range a) n (list_generation_le hH hLa) Q).mp hQ
      have hout' := (houtspec s a H hir hH hLa i Q.ball).mpr ⟨⟨Q, hQ, rfl⟩, hQ'.1⟩
      exact ⟨i, ⟨Q.ball, hQE, hout'.symm⟩, by simp only [b, hout', val, Sum.elim_inr, id_eq]⟩
  have hbi : Set.InjOn b (tests s x) := by
    intro i hi j hj he
    have hl₁ := ((houtspec s a H hir hH hLa i (b i)).mp (hb i hi).1).2
    have hl₂ := ((houtspec s a H hir hH hLa j (b j)).mp (hb j hj).1).2
    exact hir (hLa.1 (mem_range_self i) (mem_range_self j) (hl₁.symm.trans
      ((congrArg LBall.label he).trans hl₂)))
  change (obstacleBalls t (x.val ∩ C) ∩ E).encard = (tests s x).encard
  rw [← hset, ← hE', hbi.encard_image]

end IsotropicDrift.Construction
