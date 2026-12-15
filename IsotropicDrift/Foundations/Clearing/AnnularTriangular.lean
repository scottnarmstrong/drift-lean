/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module


public import IsotropicDrift.Foundations.Clearing.AnnularGeneration

/-!
# The descending annular solve

Section 8 of an earlier version, proof step
`p.current.lift#simultaneous-system`. The recursion produces the
simultaneous weak equations with the explicit incoming field at each
date. The zero extension of each local gradient is the correction
on ambient space.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The older obstacle, including the generations above the processed
finite list. -/
@[expose] def olderObstacle (date : ι → ℕ) (D : ι → Set (Vec d))
    (O : Set (Vec d)) (j : ℕ) : Set (Vec d) :=
  O ∪ ⋃ i : {i // j < date i}, D i.1

omit [Fintype ι] in
private theorem olderObstacle_eq_union_at_date (date : ι → ℕ) (D : ι → Set (Vec d))
    (O : Set (Vec d)) (j : ℕ) :
    olderObstacle date D O j = olderObstacle date D O (j + 1) ∪ ⋃ i, ⋃ (_ : date i = j + 1), D i := by
  ext x
  simp only [olderObstacle, mem_union, mem_iUnion, Subtype.exists]
  constructor
  · rintro (hx | ⟨i, hi, hx⟩)
    · exact Or.inl (Or.inl hx)
    · by_cases h : date i = j + 1
      · exact Or.inr ⟨i, h, hx⟩
      · exact Or.inl (Or.inr ⟨i, by omega, hx⟩)
  · rintro ((hx | ⟨i, hi, hx⟩) | ⟨i, hi, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨i, by omega, hx⟩
    · exact Or.inr ⟨i, by omega, hx⟩

/-- In the explicit incoming field only corrections at strictly older
dates enter. -/
theorem incomingCurrent_congr_older (date : ι → ℕ) (ζ : ι → Vec d → ℝ)
    (G₀ : Vec d → Vec d) {h h' : ι → Vec d → Vec d} (j k : ℕ)
    (he : ∀ i, j < date i → date i < k → h i = h' i) :
    incomingCurrent date ζ G₀ h j k = incomingCurrent date ζ G₀ h' j k := by
  classical
  funext x
  simp only [incomingCurrent]
  apply congrArg (fun a : Vec d => interveningCutoff (generationCutoff date ζ) j k x • G₀ x + a)
  refine Finset.sum_congr rfl fun l hl => ?_
  apply congrArg (fun a : Vec d => interveningCutoff (generationCutoff date ζ) j l x • a)
  refine Finset.sum_congr rfl fun i hi => ?_
  have hil : date i = l := (Finset.mem_filter.mp hi).2
  rw [he i (hil.symm ▸ (Finset.mem_Ioo.mp hl).1) (hil.symm ▸ (Finset.mem_Ioo.mp hl).2)]

/-- The largest considered date has the round seed as its incoming
current. -/
theorem incomingCurrent_top (date : ι → ℕ) (ζ : ι → Vec d → ℝ)
    (G₀ : Vec d → Vec d) (h : ι → Vec d → Vec d) (k : ℕ) (hk : 0 < k) :
    incomingCurrent date ζ G₀ h (k - 1) k = G₀ := by
  have hempty : Finset.Ioo (k - 1) k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    simp only [Finset.mem_Ioo]
    omega
  funext x
  simp only [incomingCurrent, interveningCutoff, hempty, Finset.prod_empty,
    Finset.sum_empty, one_smul, add_zero]

/-- Descending full-trace repair on the exact older cuts of Section 8 of an earlier version,
preserving the incoming Lebesgue exponent and the local certificates. -/
theorem exists_annular_triangular_system_of_flux
    (date : ι → ℕ) (B D C : ι → Set (Vec d)) (O : Set (Vec d))
    (k : ℕ) (hk : 9 ≤ k) (hdates : ∀ i, 9 ≤ date i ∧ date i < k)
    (hCo : ∀ i, IsOpen (C i))
    {P : ℝ≥0∞} (hP : 2 ≤ P)
    (certificate : ι → (Vec d → ℝ) → (Vec d → Vec d) → Prop)
    (hSolve : ∀ i, ∀ f : Vec d → ℝ, MemLpOn (C i) P f → MeanZeroOn (C i) f →
      ∃ w : Vec d → Vec d, GradMemLpOn (C i) P w ∧
        HasNegativeDivergenceOnH1 (C i) w f ∧ certificate i f w)
    (hcap : ∀ i, C i = B i \ (D i ∪ olderObstacle date D O (date i)))
    (hBt : ∀ i, volume (B i) ≠ ∞) (hDB : ∀ i, D i ⊆ B i)
    (hdisj : ∀ i j, i ≠ j → date i = date j → Disjoint (B i) (B j))
    (ζ : ι → Vec d → ℝ) (g : Vec d → ℝ) (G₀ : Vec d → Vec d)
    (hζ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ζ i))
    (hζc : ∀ i, HasCompactSupport (ζ i))
    (hζTop : ∀ i, MemLpOn (univ : Set (Vec d)) ∞ (ζ i))
    (hDζTop : ∀ i, GradMemLpOn (univ : Set (Vec d)) ∞ (classicalGradient (ζ i)))
    (hflat : ∀ i, ∀ x ∈ D i, ζ i x = 1 ∧ classicalGradient (ζ i) x = 0)
    (hzero : ∀ i, ∀ x ∉ B i, ζ i x = 0 ∧ classicalGradient (ζ i) x = 0)
    (hg : MemLpOn (univ : Set (Vec d)) P g) (hG : GradMemLpOn (univ : Set (Vec d)) P G₀)
    (hg₂ : MemL2On (univ : Set (Vec d)) g) (hG₂ : GradMemLpOn (univ : Set (Vec d)) 2 G₀)
    (hgzero : ∀ x ∈ O ∪ (⋃ i, D i), g x = 0) (hGzero : ∀ x ∈ O, G₀ x = 0)
    (hdiv : HasNegativeDivergenceOnH1 (univ : Set (Vec d)) G₀ g) :
    ∃ h : ι → Vec d → Vec d,
      (∀ i, ∃ w : Vec d → Vec d, h i = (C i).indicator w ∧
        MeanZeroOn (C i) (cutoffSource (ζ i) g (incomingCurrent date ζ G₀ h (date i) k)) ∧
        certificate i (cutoffSource (ζ i) g (incomingCurrent date ζ G₀ h (date i) k)) w) ∧
      ∀ j, 8 ≤ j → j < k →
        GradMemLpOn (univ : Set (Vec d)) P (incomingCurrent date ζ G₀ h j k) ∧
        GradMemLpOn (univ : Set (Vec d)) 2 (incomingCurrent date ζ G₀ h j k) ∧ HasNegativeDivergenceOnH1 (univ : Set (Vec d)) (incomingCurrent date ζ G₀ h j k) g ∧
        ∀ x ∈ olderObstacle date D O j, incomingCurrent date ζ G₀ h j k x = 0 := by
  classical
  let Y (h : ι → Vec d → Vec d) (j : ℕ) := incomingCurrent date ζ G₀ h j k
  let CurrentOK (h : ι → Vec d → Vec d) (j : ℕ) :=
    GradMemLpOn (univ : Set (Vec d)) P (Y h j) ∧ GradMemLpOn (univ : Set (Vec d)) 2 (Y h j) ∧ HasNegativeDivergenceOnH1 (univ : Set (Vec d)) (Y h j) g ∧
      ∀ x ∈ olderObstacle date D O j, Y h j x = 0
  let CorrectionOK (h : ι → Vec d → Vec d) (i : ι) :=
    ∃ w : Vec d → Vec d, h i = (C i).indicator w ∧
      MeanZeroOn (C i) (cutoffSource (ζ i) g (Y h (date i))) ∧
      certificate i (cutoffSource (ζ i) g (Y h (date i))) w
  have hprev : ∀ m ≤ k - 9, ∃ h : ι → Vec d → Vec d,
      (∀ i, k - (m + 1) < date i → CorrectionOK h i) ∧
      ∀ j, k - (m + 1) ≤ j → j < k → CurrentOK h j := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨0, fun i hi => False.elim (by have ht := (hdates i).2; omega), ?_⟩
        intro j hj hjk
        have hje : j = k - 1 := by omega
        subst j
        change GradMemLpOn (univ : Set (Vec d)) P (Y 0 (k - 1)) ∧ GradMemLpOn (univ : Set (Vec d)) 2 (Y 0 (k - 1)) ∧ HasNegativeDivergenceOnH1 (univ : Set (Vec d)) (Y 0 (k - 1)) g ∧ _
        have hY : Y 0 (k - 1) = G₀ := incomingCurrent_top date ζ G₀ 0 k (by omega)
        rw [hY]
        refine ⟨hG, hG₂, hdiv, fun x hx => ?_⟩
        rcases hx with hx | hx
        · exact hGzero x hx
        · obtain ⟨i, _⟩ := mem_iUnion.mp hx
          have hi := i.property
          have hdate := (hdates i).2
          omega
    | succ m ih =>
        intro hm
        obtain ⟨h, hh, hOK⟩ := ih (by omega)
        let j := k - (m + 1)
        let s := Finset.univ.filter (fun i => date i = j)
        have hj : 0 < j := by dsimp [j]; omega
        have hjk : j < k := by dsimp [j]; omega
        have hnext : k - (m + 1 + 1) = j - 1 := by dsimp [j]; omega
        have hsj (i : ι) (hi : i ∈ s) : date i = j := (Finset.mem_filter.mp hi).2
        obtain ⟨hJ, hJ₂, hD, hJz⟩ := hOK j le_rfl hjk
        have hcap' (i : ι) (hi : i ∈ s) : C i = B i \ (D i ∪ olderObstacle date D O j) := by
          rw [← hsj i hi]
          exact hcap i
        have hgz (i : ι) (_ : i ∈ s) (x : Vec d) (hx : x ∈ D i ∪ olderObstacle date D O j) :
            g x = 0 := by
          apply hgzero x
          rcases hx with hx | hx
          · exact Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
          · rcases hx with hx | hx
            · exact Or.inl hx
            · obtain ⟨l, hl⟩ := mem_iUnion.mp hx
              exact Or.inr (mem_iUnion.mpr ⟨l.1, hl⟩)
        obtain ⟨u, hu, hmem, hmem₂, hdiv', hzero', _⟩ :=
          exists_simultaneous_annular_generation_of_flux s B D C (olderObstacle date D O j)
            (fun i _ => hCo i) hP certificate (fun i _ => hSolve i) hcap'
            (fun i _ => hBt i) (fun i _ => hDB i)
            (fun i hi l hl hn => hdisj i l hn ((hsj i hi).trans (hsj l hl).symm))
            ζ g (Y h j) (fun i _ => hζ i) (fun i _ => hζc i) (fun i _ => hζTop i) (fun i _ => hDζTop i)
            (fun i _ => hflat i) (fun i _ => hzero i) hg hJ hg₂ hJ₂ hgz hJz hD
        let h' (i : ι) : Vec d → Vec d :=
          if hi : i ∈ s then (C i).indicator (u ⟨i, hi⟩) else h i
        have he (i : ι) (hi : i ∈ s) : h' i = (C i).indicator (u ⟨i, hi⟩) := dite_eq_left hi
        have he' (i : ι) (hi : j < date i) : h' i = h i :=
          dite_eq_right (fun his => (ne_of_gt hi) (hsj i his))
        have hsame (l : ℕ) (hl : j ≤ l) : Y h' l = Y h l :=
          incomingCurrent_congr_older date ζ G₀ l k (fun i hi _ => he' i (hl.trans_lt hi))
        have hY' : Y h' (j - 1) = fun x => (1 - ∑ i : s, ζ i x) • Y h j x +
            ∑ i : s, (C i).indicator (u i) x := by
          funext x
          have hhj : j - 1 + 1 = j := by omega
          have hstep := incomingCurrent_step date ζ G₀ h' (show j - 1 + 1 < k by omega) x
          rw [hhj] at hstep
          change incomingCurrent date ζ G₀ h' (j - 1) k x = _
          rw [hstep, show incomingCurrent date ζ G₀ h' j k x = Y h j x from congrFun (hsame j le_rfl) x,
            generationCutoff]
          have heq (b : ι → ℝ) : (∑ i : s, b i.1) = ∑ i ∈ s, b i :=
            Finset.sum_attach s b
          rw [heq (fun i => ζ i x)]
          congr 1
          rw [← Finset.sum_attach s (fun i => h' i x)]
          exact Finset.sum_congr rfl fun i _ => congrFun (he i i.property) x
        refine ⟨h', ?_, ?_⟩
        · intro i hi
          change k - (m + 1 + 1) < date i at hi
          rw [hnext] at hi
          have hji : j ≤ date i := by omega
          have hYi := hsame (date i) hji
          by_cases hj' : date i = j
          · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj'⟩
            refine ⟨u ⟨i, his⟩, he i his, ?_⟩
            rw [hYi, hj']
            exact hu ⟨i, his⟩
          · have hi' : j < date i := lt_of_le_of_ne hji (Ne.symm hj')
            obtain ⟨v, hv₁, hv₂, hv₃⟩ := hh i hi'
            exact ⟨v, (he' i hi').trans hv₁, hYi.symm ▸ hv₂, hYi.symm ▸ hv₃⟩
        · intro l hle hlt
          change k - (m + 1 + 1) ≤ l at hle
          rw [hnext] at hle
          by_cases hlj : j ≤ l
          · change GradMemLpOn (univ : Set (Vec d)) P (Y h' l) ∧ GradMemLpOn (univ : Set (Vec d)) 2 (Y h' l) ∧ HasNegativeDivergenceOnH1 (univ : Set (Vec d)) (Y h' l) g ∧ _
            rw [hsame l hlj]
            exact hOK l hlj hlt
          · have hl : l = j - 1 := by omega
            subst l
            change GradMemLpOn (univ : Set (Vec d)) P (Y h' (j - 1)) ∧ GradMemLpOn (univ : Set (Vec d)) 2 (Y h' (j - 1)) ∧ HasNegativeDivergenceOnH1 (univ : Set (Vec d)) (Y h' (j - 1)) g ∧ _
            rw [hY']
            refine ⟨hmem, hmem₂, hdiv', fun x hx => hzero' x ?_⟩
            have hsO := olderObstacle_eq_union_at_date date D O (j - 1)
            rw [show j - 1 + 1 = j by omega] at hsO
            rw [hsO] at hx
            rcases hx with hx | hx
            · exact Or.inl hx
            · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
              obtain ⟨hi, hx⟩ := mem_iUnion.mp hi
              exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, hi⟩, hx⟩⟩)
  obtain ⟨h, hc, hj⟩ := hprev (k - 9) le_rfl
  have h8 : k - (k - 9 + 1) = 8 := by omega
  rw [h8] at hc hj
  exact ⟨h, fun i => hc i (by have hi := (hdates i).1; omega), hj⟩

end IsotropicDrift.Foundations.Clearing
