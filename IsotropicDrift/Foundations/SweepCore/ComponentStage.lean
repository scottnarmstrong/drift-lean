/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.HigherGeometry
public import IsotropicDrift.Foundations.DeRham.WeakDivergence
public import IsotropicDrift.Foundations.SweepCore.GenerationCorrection
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# A generation step on an actual sweep component

At Section 8 the label family is precisely the balls at the current
generation in the component. Its original balls account for the
difference between the two consecutive exposed regions.
-/

public section

open MeasureTheory Set
open scoped ENNReal Function

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

/-- The selected labels at one stage, restricted to a set containing
their solve balls. For a global step take the set to be all of space. -/
@[expose] def sweepStageLabels (n j : ℕ) (Us : Set (Label d)) (VA W : Set (Vec d)) : Set
    (Label d) :=
  {β ∈ Us | β.generation = j ∧ eBall β.center β.radius ⊆ VA ∧ sweepBall n β ⊆ W}

/-- The current removed at generation `j` in Section 8. -/
@[expose] noncomputable def sweepStageCurrent (n j : ℕ) (Us : Set (Label d))
    (VA W : Set (Vec d)) (F : Vec d → Vec d) : Vec d → Vec d :=
  fun x => ∑ᶠ β : sweepStageLabels n j Us VA W,
    sweepLabelCurrent n β.1 (higherUnion (nominalList Us) j) F x

/-- The skew correction accumulated at generation `j` in Section 8. -/
@[expose] noncomputable def sweepStagePotential (n j : ℕ) (Us : Set (Label d))
    (VA W : Set (Vec d)) (F : Vec d → Vec d) : Vec d → Mat d :=
  fun x => ∑ᶠ β : sweepStageLabels n j Us VA W,
    sweepLabelPotential n β.1 (higherUnion (nominalList Us) j) F x

/-- The generation step of Section 8, with the geometry of
Section 7 and the separation used at Section 8. -/
theorem exists_component_stage (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (Us Vs : Set (Label d)),
      IsHierarchy (n + 1) Us → ballsSet Us ⊆ ballsSet Vs →
      AttachedClauseI (varthetaD d) (nominalList Us) →
      (∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs) →
      (∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
        Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius))) →
      ∀ {c : Vec d} {R : ℝ} {J : Vec d → Vec d} {VA : Set (Vec d)},
        IsActiveUnion Us Vs c R J VA → Bornology.IsBounded VA →
        ∀ (x : Vec d) (j : ℕ), 0 < j →
        let W := connectedComponentIn (sweepSet n Us VA) x
        let A := higherUnion (nominalList Us)
        ∀ {V : Set (Vec d)}, MeasurableSet V → VA ⊆ V →
          ∀ {F : Vec d → Vec d}, Measurable F → VecMemLp (2 * d : ℕ) V F → IsDivFreeOn V F →
          let H := sweepStageCurrent n j Us VA W F
          let Q := sweepStagePotential n j Us VA W F
          ∃ DQ : Fin d → Fin d → Vec d → Vec d,
            VecMemLp (2 * d : ℕ) univ H ∧ is_solenoidal H ∧
            IsW10pMat (2 * d : ℕ) W Q DQ ∧ (∀ y, IsSkew (Q y)) ∧
            (∀ y ∉ W, H y = 0 ∧ ∀ i k, DQ i k y = 0) ∧ colDiv DQ =ᵐ[volume] H ∧
            (∀ p ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
              vecLpNorm p (W \ A j) (fun y => F y - H y) ≤
                (1 + ENNReal.ofReal (C * (muStage d n)⁻¹)) * vecLpNorm p (W \ A (j - 1)) F) := by
  obtain ⟨C, hC, hG⟩ := exists_generation_correction hd
  refine ⟨C, hC, ?_⟩
  intro n Us Vs hU hUV hAttached hContain hSep c R J VA hAct hBound x j hj W A V hV hV₀ F hFm hF
      hFsol H Q
  have hd₀ : 0 < d := by omega
  have hb (β : Label d) (hβ : β ∈ Us) : 0 < β.radius := (hU.1 β hβ).1
  have hW : IsOpen W := (isOpen_sweepSet Us VA).connectedComponentIn
  have hWA : W ⊆ VA := (sweepComponent_subset_activeComponent hd₀ hAct hb hContain x).trans
    (connectedComponentIn_subset VA x)
  let S := sweepStageLabels n j Us VA W
  have hS : S.Finite := (finite_sweep_labels hU hBound).subset (fun _ h => ⟨h.1, h.2.2.1⟩)
  let I := ↥S
  let : Fintype I := hS.fintype
  let β : I → LBall d := fun i => ⟨i.val, i.val.center, i.val.radius⟩
  let B := fun i : I => (β i).ball
  have hβ (i : I) : β i ∈ nominalList Us := ⟨i.val, i.property.1, rfl⟩
  have hgen (i : I) : (β i).label.generation = j := i.property.2.1
  have hDis : Pairwise (Disjoint on fun i : I => sweepBall n (β i).toLabel) := by
    intro i k hik
    have hik' : i.val ≠ k.val := fun he => hik (Subtype.ext he)
    have heq : i.val.generation = k.val.generation := (hgen i).trans (hgen k).symm
    exact (hSep i.val i.property.1 k.val k.property.1 hik' heq).mono
      (sweepBall_subset_double hd₀ i.val (hb _ i.property.1))
      (sweepBall_subset_double hd₀ k.val (hb _ k.property.1))
  have hCl : closure (A j) =ᵐ[volume.restrict W] A j :=
    (higherUnion_ae_eq_closure_on_active hU hUV hAct hBound j).filter_mono
      (ae_mono (Measure.restrict_mono_set _ hWA))
  obtain ⟨DQ, hH, hHsol, hQ, hQsk, hQoff, hD, hN⟩ :=
    hG n j (nominalList Us) hAttached β hβ (fun i => hb i.val i.property.1) hgen
      hW hV (hWA.trans hV₀) (fun i => i.property.2.2.2) hDis hCl hFm hF hFsol
  have hprev : ((W \ A j) \ ⋃ i, B i) = W \ A (j - 1) := by
    ext y
    have h (k : ℕ) : A k = ballsSet {γ ∈ Us | k < γ.generation} := higherUnion_nominalList Us k
    rw [h j, h (j - 1)]
    constructor
    · rintro ⟨⟨hyW, hyn⟩, hyB⟩
      refine ⟨hyW, ?_⟩
      intro hyA
      obtain ⟨γ, hγ⟩ := mem_iUnion.mp hyA
      obtain ⟨hm, hyγ⟩ := mem_iUnion.mp hγ
      have hγgen : j ≤ γ.generation := by have := hm.2; omega
      rcases hγgen.eq_or_lt with heq | hgt
      · obtain ⟨hγA, hγW⟩ := sweepBall_subset_sweepComponent_of_inter hd₀ hAct hb hContain γ hm.1
          ⟨y, hyγ, hyW⟩
        exact hyB (mem_iUnion.mpr ⟨⟨γ, hm.1, heq.symm, hγA, hγW⟩, hyγ⟩)
      · exact hyn (mem_iUnion.mpr ⟨γ, mem_iUnion.mpr ⟨⟨hm.1, hgt⟩, hyγ⟩⟩)
    · rintro ⟨hyW, hyn⟩
      refine ⟨⟨hyW, ?_⟩, ?_⟩
      · intro hyA
        obtain ⟨γ, hγ⟩ := mem_iUnion.mp hyA
        obtain ⟨hm, hyγ⟩ := mem_iUnion.mp hγ
        have hγgen : j - 1 < γ.generation := by have := hm.2; omega
        exact hyn (mem_iUnion.mpr ⟨γ, mem_iUnion.mpr ⟨⟨hm.1, hγgen⟩, hyγ⟩⟩)
      · intro hyA
        obtain ⟨i, hi⟩ := mem_iUnion.mp hyA
        have hjg : j - 1 < i.val.generation := by
          rw [show i.val.generation = j from i.property.2.1]
          omega
        exact hyn (mem_iUnion.mpr ⟨i.val, mem_iUnion.mpr ⟨⟨i.property.1, hjg⟩, hi⟩⟩)
  have hnext : (W \ closure (A j)) =ᵐ[volume] (W \ A j) := by
    have hCa := (ae_restrict_iff' hW.measurableSet).mp hCl
    filter_upwards [hCa] with y hy
    apply propext
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ((Eq.to_iff (hy h.1)).mpr h')⟩,
      fun h => ⟨h.1, fun h' => h.2 ((Eq.to_iff (hy h.1)).mp h')⟩⟩
  have hHsum : H = fun y => ∑ i : I, sweepLabelCurrent n (β i).toLabel (A j) F y := by
    funext y
    unfold H sweepStageCurrent
    exact finsum_eq_sum_of_fintype _
  have hQsum : Q = fun y => ∑ i : I, sweepLabelPotential n (β i).toLabel (A j) F y := by
    funext y
    unfold Q sweepStagePotential
    exact finsum_eq_sum_of_fintype _
  change ∀ p ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞), _ at hN
  rw [hHsum, hQsum]
  refine ⟨DQ, hH, hHsol, hQ, hQsk, hQoff, hD, ?_⟩
  intro p hp
  have hh := hN p hp
  change vecLpNorm p (W \ closure (A j)) _ ≤ _ * vecLpNorm p ((W \ A j) \ ⋃ i, B i) F at hh
  rw [hprev] at hh
  unfold vecLpNorm at hh ⊢
  rwa [Measure.restrict_congr_set hnext] at hh

end IsotropicDrift.Foundations.SweepCore
