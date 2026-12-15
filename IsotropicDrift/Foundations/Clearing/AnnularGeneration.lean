/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module


public import IsotropicDrift.Foundations.Clearing.AnnularSystem
public import IsotropicDrift.Foundations.Poincare.CurrentRepair
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import IsotropicDrift.Foundations.Clearing.RemovalPairing

/-!
# Compatibility and simultaneous repair at one date

Section 4 of an earlier version, proof steps `e.annular.3`,
`e.annular.4`, and `p.current.lift#simultaneous-system`.
All defects at the date are formed from the same incoming current.
The weak identity derives the mean-zero compatibility before the local
Neumann solve.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann

variable {d : ℕ} {ι : Type*} {U : Set (Vec d)}

private theorem vecDot_add_left (F G W : Vec d) : vecDot (F + G) W = vecDot F W + vecDot G W := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem vecDot_sub_left (F G W : Vec d) : vecDot (F - G) W = vecDot F W - vecDot G W := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem memLpOn_update {P : ℝ≥0∞} (C : Set (Vec d)) (hC : MeasurableSet C) {ζ : Vec d → ℝ}
    {J w : Vec d → Vec d} (hζ : MemLpOn U ∞ ζ)
    (hJ : GradMemLpOn U P J) (hw : GradMemLpOn C P w) :
    GradMemLpOn U P (fun x => (1 - ζ x) • J x + C.indicator w x) := by
  intro i
  have hcut : MemLpOn U ∞ (fun x => 1 - ζ x) := (memLp_top_const (1 : ℝ)).sub hζ
  have he : (fun x => C.indicator w x i) = C.indicator (fun x => w x i) := by
    funext x
    by_cases hx : x ∈ C <;> simp only [hx, indicator_of_mem, indicator_of_notMem, Pi.zero_apply, not_false_eq_true]
  change MemLpOn U P ((fun x => (1 - ζ x) * J x i) + (fun x => C.indicator w x i))
  rw [he]
  exact (hcut.fun_mul (hJ i)).add (((memLp_indicator_iff_restrict hC).mpr (hw i)).restrict U)

private theorem hasNegativeDivergenceOnH1_add_differences
    (s : Finset ι) {J : Vec d → Vec d} {g : Vec d → ℝ} {K : ι → Vec d → Vec d}
    (hJ : GradMemLpOn U 2 J) (hK : ∀ i ∈ s, GradMemLpOn U 2 (K i))
    (hD : HasNegativeDivergenceOnH1 U J g)
    (hDK : ∀ i ∈ s, HasNegativeDivergenceOnH1 U (K i) g) :
    HasNegativeDivergenceOnH1 U (fun x => J x + ∑ i ∈ s, (K i x - J x)) g := by
  intro u
  have hpair (F : Vec d → Vec d) (hF : GradMemLpOn U 2 F) :
      IntegrableOn (fun x => vecDot (F x) (u.grad x)) U volume :=
    integrableOn_vecDot_of_memVectorL2On hF u.gradMemL2
  have hI (i : ι) (hi : i ∈ s) :
      IntegrableOn (fun x => vecDot (K i x - J x) (u.grad x)) U volume :=
    hpair _ (fun j => (hK i hi j).sub (hJ j))
  have hsum (x : Vec d) :
      vecDot (∑ i ∈ s, (K i x - J x)) (u.grad x) =
        ∑ i ∈ s, vecDot (K i x - J x) (u.grad x) := by
    classical
    clear hI hDK hK
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vecDot_add_left, ih]
  simp only [vecDot_add_left, hsum]
  rw [integral_add (hpair _ hJ) (integrable_finsetSum _ hI), hD u, integral_finsetSum _ hI]
  have hzero (i : ι) (hi : i ∈ s) : (∫ x in U, vecDot (K i x - J x) (u.grad x)) = 0 := by
    simp only [vecDot_sub_left]
    rw [integral_sub (hpair _ (hK i hi)) (hpair _ hJ), hDK i hi u, hD u, sub_self]
  rw [Finset.sum_eq_zero hzero, add_zero]

/-- Simultaneous cutoff repair for Section 8 of an earlier version using local full-trace
fluxes. The incoming exponent persists, and a local estimate recorded
as a certificate survives the update. -/
theorem exists_simultaneous_annular_generation_of_flux
    (s : Finset ι) (B D C : ι → Set (Vec d)) (O : Set (Vec d))
    (hCo : ∀ i ∈ s, IsOpen (C i))
    {P : ℝ≥0∞} (hP : 2 ≤ P)
    (certificate : ι → (Vec d → ℝ) → (Vec d → Vec d) → Prop)
    (hSolve : ∀ i ∈ s, ∀ f : Vec d → ℝ, MemLpOn (C i) P f → MeanZeroOn (C i) f →
      ∃ w : Vec d → Vec d, GradMemLpOn (C i) P w ∧
        HasNegativeDivergenceOnH1 (C i) w f ∧ certificate i f w)
    (hcap : ∀ i ∈ s, C i = B i \ (D i ∪ O))
    (hBt : ∀ i ∈ s, volume (B i) ≠ ∞) (hDB : ∀ i ∈ s, D i ⊆ B i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (ζ : ι → Vec d → ℝ) (g : Vec d → ℝ) (J : Vec d → Vec d)
    (hζ : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (ζ i))
    (hζc : ∀ i ∈ s, HasCompactSupport (ζ i))
    (hζTop : ∀ i ∈ s, MemLpOn (univ : Set (Vec d)) ∞ (ζ i))
    (hDζTop : ∀ i ∈ s, GradMemLpOn (univ : Set (Vec d)) ∞ (classicalGradient (ζ i)))
    (hflat : ∀ i ∈ s, ∀ x ∈ D i, ζ i x = 1 ∧ classicalGradient (ζ i) x = 0)
    (hzero : ∀ i ∈ s, ∀ x ∉ B i, ζ i x = 0 ∧ classicalGradient (ζ i) x = 0)
    (hg : MemLpOn (univ : Set (Vec d)) P g) (hJ : GradMemLpOn (univ : Set (Vec d)) P J)
    (hg₂ : MemL2On (univ : Set (Vec d)) g) (hJ₂ : GradMemLpOn (univ : Set (Vec d)) 2 J)
    (hgzero : ∀ i ∈ s, ∀ x ∈ D i ∪ O, g x = 0) (hJzero : ∀ x ∈ O, J x = 0)
    (hdiv : HasNegativeDivergenceOnH1 (univ : Set (Vec d)) J g) :
    ∃ w : s → Vec d → Vec d,
      (∀ i : s, MeanZeroOn (C i) (cutoffSource (ζ i) g J) ∧
        certificate i (cutoffSource (ζ i) g J) (w i)) ∧
      let J' := fun x => (1 - ∑ i : s, ζ i x) • J x +
        ∑ i : s, (C i).indicator (w i) x
      GradMemLpOn (univ : Set (Vec d)) P J' ∧ GradMemLpOn (univ : Set (Vec d)) 2 J' ∧ HasNegativeDivergenceOnH1 (univ : Set (Vec d)) J' g ∧
      (∀ x ∈ O ∪ (⋃ i ∈ s, D i), J' x = 0) ∧
      EqOn J' J (⋃ i ∈ s, B i)ᶜ := by
  classical
  have hCsub (i : s) : C i ⊆ B i := (hcap i i.property).le.trans sdiff_subset
  have hCU (i : s) : C i ⊆ (univ : Set (Vec d)) := subset_univ _
  have hFoff (i : s) (x : Vec d) (hx : x ∉ C i) : cutoffSource (ζ i) g J x = 0 :=
    cutoffSource_eq_zero_off_correction
      (fun x hx => (hflat i i.property x hx).2) hJzero (hgzero i i.property)
      (hzero i i.property) (by rwa [← hcap i i.property])
  have hMean (i : s) : MeanZeroOn (C i) (cutoffSource (ζ i) g J) :=
    meanZeroOn_cutoffSource_univ (hζ i i.property) (hζc i i.property) hg₂ hJ₂ hdiv
      (fun x hx => by by_contra hn; exact hx (hFoff i x hn))
  have hF (i : s) : MemLpOn (C i) P (cutoffSource (ζ i) g J) :=
    memLpOn_mono (hCU i) (memLpOn_cutoffSource (hζTop i i.property) (hDζTop i i.property) hg hJ)
  choose w hw hwD hwCert using fun i : s => hSolve i i.property _ (hF i) (hMean i)
  refine ⟨w, fun i => ⟨hMean i, hwCert i⟩, ?_⟩
  let a (i : s) := (C i).indicator (w i)
  let K (i : s) := fun x => (1 - ζ i x) • J x + a i x
  let J' := fun x => (1 - ∑ i : s, ζ i x) • J x + ∑ i : s, a i x
  have hK (i : s) : GradMemLpOn (univ : Set (Vec d)) P (K i) :=
    memLpOn_update (C i) (hCo i i.property).measurableSet (hζTop i i.property) hJ (hw i)
  have hw₂ (i : s) : GradMemLpOn (C i) 2 (w i) := by
    let _ : IsFiniteMeasure (volumeOn (C i)) :=
      isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset (hCsub i) (hBt i i.property))
    exact fun j => (hw i j).mono_exponent hP
  have hK₂ (i : s) : GradMemLpOn (univ : Set (Vec d)) 2 (K i) :=
    memLpOn_update (C i) (hCo i i.property).measurableSet (hζTop i i.property) hJ₂ (hw₂ i)
  have hDK (i : s) : HasNegativeDivergenceOnH1 (univ : Set (Vec d)) (K i) g := by
    exact cutoff_current_add_flux isOpen_univ (hCo i i.property) (hCU i) (hζ i i.property)
      (hζTop i i.property) (hDζTop i i.property) hg₂ hJ₂ (hw₂ i) hdiv
      (fun x hx => hFoff i x hx.2) (hwD i)
  have he : J' = fun x => J x + ∑ i : s, (K i x - J x) := by
    funext x j
    simp only [J', K, sub_smul, one_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_mul]
    ring
  have hnew : GradMemLpOn (univ : Set (Vec d)) P J' := by
    intro j
    rw [he]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply]
    exact (hJ j).add (memLp_finsetSum _ (fun i _ => (hK i j).sub (hJ j)))
  have hnew₂ : GradMemLpOn (univ : Set (Vec d)) 2 J' := by
    intro j
    rw [he]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply]
    exact (hJ₂ j).add (memLp_finsetSum _ (fun i _ => (hK₂ i j).sub (hJ₂ j)))
  refine ⟨hnew, hnew₂, ?_, ?_, ?_⟩
  · change HasNegativeDivergenceOnH1 (univ : Set (Vec d)) J' g
    rw [he]
    exact hasNegativeDivergenceOnH1_add_differences Finset.univ hJ₂
      (fun i _ => hK₂ i) hdiv (fun i _ => hDK i)
  · intro x hx
    rcases hx with ho | hs
    · change J' x = 0
      have ha : ∀ i : s, a i x = 0 := by
        intro i
        have hh := hcap i i.property
        change (C i) = _ at hh
        exact indicator_of_notMem (fun h => (hh ▸ h).2 (Or.inr ho)) _
      simp only [J', hJzero x ho, smul_zero, ha, Finset.sum_const_zero, add_zero]
    · change J' x = 0
      obtain ⟨i, hi⟩ := mem_iUnion.mp hs
      obtain ⟨his, hxD⟩ := mem_iUnion.mp hi
      let i' : s := ⟨i, his⟩
      have hxB := hDB i his hxD
      have hB' (j : s) (hji : j ≠ i') : x ∉ B j :=
        fun hj => Set.disjoint_left.mp (hdisj j j.property i his
          (fun h => hji (Subtype.ext h))) hj hxB
      have hcut : ∑ j : s, ζ j x = 1 := by
        rw [Finset.sum_eq_single i']
        · exact (hflat i his x hxD).1
        · exact fun j _ hj => (hzero j j.property x (hB' j hj)).1
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
      have ha : ∀ j : s, a j x = 0 := by
        intro j
        by_cases hj : j = i'
        · subst j
          have hh : C i' = B i \ (D i ∪ O) := hcap i his
          exact indicator_of_notMem (fun h => (hh ▸ h).2 (Or.inl hxD)) _
        · exact indicator_of_notMem (fun h => hB' j hj (hCsub j h)) _
      simp only [J', hcut, sub_self, zero_smul, ha, Finset.sum_const_zero, add_zero]
  · intro x hx
    change J' x = J x
    have hB' (i : s) : x ∉ B i := fun h => hx (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨i.property, h⟩⟩)
    have hζ' : ∀ i : s, ζ i x = 0 := fun i => (hzero i i.property x (hB' i)).1
    have ha : ∀ i : s, a i x = 0 := fun i =>
      indicator_of_notMem (fun h => hB' i (hCsub i h)) _
    simp only [J', hζ', ha, Finset.sum_const_zero, sub_zero, one_smul, add_zero]

end IsotropicDrift.Foundations.Clearing
