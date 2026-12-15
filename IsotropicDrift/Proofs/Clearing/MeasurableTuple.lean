/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.RemovalTuple
public import IsotropicDrift.Foundations.Extension.Density
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Foundations.Clearing.AnnularLinearity
import IsotropicDrift.Proofs.Clearing.BorelRepresentative
import IsotropicDrift.Proofs.Clearing.MeasurableL2
import IsotropicDrift.Proofs.Clearing.MeasurableNeumann
import IsotropicDrift.Proofs.Clearing.EnergyDensity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Joint measurability of the crescent recursion

On a set of configurations on which the processed balls are fixed, the
transports, the zero extensions and the successive Neumann gradients depend
measurably on the data (Section 8). -/

public section

open PDE Set MeasureTheory Filter IsotropicDrift.Foundations
open IsotropicDrift.Foundations.Clearing IsotropicDrift.Foundations.Poincare
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d k : ℕ} {X ι : Type*} [MeasurableSpace X] [Fintype ι]

private theorem measurable_classicalGradient_family (ζ : X → Vec d → ℝ)
    (hd : ∀ a, Differentiable ℝ (ζ a)) (hm : Measurable fun z : X × Vec d => ζ z.1 z.2)
    (j : Fin d) :
    Measurable fun z : X × Vec d => classicalGradient (ζ z.1) z.2 j := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => (show 0 < t n by dsimp [t]; positivity).ne'
  let q (n : ℕ) (z : X × Vec d) : ℝ :=
    (t n)⁻¹ * (ζ z.1 (z.2 + t n • basisVec j) - ζ z.1 z.2)
  have hq (n : ℕ) : Measurable (q n) := by
    have hshift : Measurable fun z : X × Vec d => (z.1, z.2 + t n • basisVec j) :=
      measurable_fst.prodMk (measurable_snd.add_const _)
    exact ((hm.comp hshift).sub hm).const_mul _
  refine measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.mpr fun z => ?_)
  have h := ((hd z.1 z.2).hasFDerivAt.hasLineDerivAt (basisVec j)).tendsto_slope_zero
  have h' := h.comp ht
  simpa only [q, Function.comp_def, zero_add, smul_eq_mul, zero_smul, add_zero,
    classicalGradient_apply] using h'

omit [MeasurableSpace X] in
private theorem incomingCurrent_ae_congr (date : ι → ℕ) (ζ : ι → Vec d → ℝ)
    {G G' : Vec d → Vec d} {h h' : ι → Vec d → Vec d} (j m : ℕ)
    (hG : G =ᵐ[volume] G') (hh : ∀ i, j < date i → h i =ᵐ[volume] h' i) :
    incomingCurrent date ζ G h j m =ᵐ[volume] incomingCurrent date ζ G' h' j m := by
  classical
  have hae : ∀ᵐ y ∂volume, ∀ i : {i : ι // j < date i}, h i.val y = h' i.val y :=
    ae_all_iff.mpr fun i => hh i.val i.property
  filter_upwards [hG, hae] with y hy hy'
  unfold incomingCurrent
  dsimp only
  rw [hy]
  refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
  refine congrArg (interveningCutoff (generationCutoff date ζ) j l y • ·) ?_
  refine Finset.sum_congr rfl fun i hi => hy' ⟨i, ?_⟩
  rw [(Finset.mem_filter.mp hi).2]
  exact (Finset.mem_Ioo.mp hl).1

private theorem measurable_incomingCurrent_family (date : ι → ℕ) (ζ : X → ι → Vec d → ℝ)
    (hζ : ∀ i, Measurable fun z : X × Vec d => ζ z.1 i z.2)
    {G : X × Vec d → Vec d} (hG : Measurable G) {h : ι → X × Vec d → Vec d}
    (hh : ∀ i, Measurable (h i)) (j m : ℕ) :
    Measurable fun z : X × Vec d => incomingCurrent date (ζ z.1) (fun y => G (z.1, y))
      (fun i y => h i (z.1, y)) j m z.2 := by
  classical
  have hθ (l : ℕ) : Measurable fun z : X × Vec d => generationCutoff date (ζ z.1) l z.2 := by
    unfold generationCutoff
    exact measurable_const.sub (Finset.measurable_sum _ fun i _ => hζ i)
  have hP (l : ℕ) : Measurable fun z : X × Vec d =>
      interveningCutoff (generationCutoff date (ζ z.1)) j l z.2 := by
    unfold interveningCutoff
    exact Finset.measurable_prod _ fun i _ => hθ i
  unfold incomingCurrent
  dsimp only
  exact ((hP m).smul hG).add (Finset.measurable_sum _ fun l _ =>
    (hP l).smul (Finset.measurable_sum _ fun i _ => hh i))

/-- The final current of the crescent recursion has a jointly measurable
representative when the crescents, cutoffs, source and seed depend measurably
on a parameter. -/
theorem measurable_clearing_removal_current (hd : 0 < d) (date : ι → Fin k)
    (W : X → ι → Set (Vec d)) (hWo : ∀ a i, IsOpen (W a i))
    (hWb : ∀ a i, Bornology.IsBounded (W a i))
    (hWin : ∀ a i, Extension.HasLocalInwardDirections (W a i))
    (hWm : ∀ i, MeasurableSet {z : X × Vec d | z.2 ∈ W z.1 i})
    (ζ : X → ι → Vec d → ℝ) (hζd : ∀ a i, Differentiable ℝ (ζ a i))
    (hζm : ∀ i, Measurable fun z : X × Vec d => ζ z.1 i z.2)
    (f : X → Vec d → ℝ) {F : X × Vec d → ℝ} (hF : Measurable F)
    (hFf : ∀ a, (fun y => F (a, y)) =ᵐ[volume] f a)
    (G : X → Vec d → Vec d) {J : X × Vec d → Vec d} (hJ : Measurable J)
    (hJG : ∀ a, (fun y => J (a, y)) =ᵐ[volume] G a)
    (h : X → ι → Vec d → Vec d)
    (hh : ∀ a, IsRemovalTuple date (W a) (ζ a) (f a) (G a) (h a)) :
    ∃ H : X × Vec d → Vec d, Measurable H ∧ ∀ a, (fun y => H (a, y)) =ᵐ[volume]
      incomingCurrent (fun i => (date i).val) (ζ a) (G a) (h a) 8 k := by
  classical
  have hstep (i : ι) : ∃ H : X × Vec d → Vec d, Measurable H ∧
      ∀ a, (fun y => H (a, y)) =ᵐ[volume] h a i := by
    generalize hm : k - (date i : ℕ) = m
    induction m using Nat.strong_induction_on generalizing i with
    | h m ih =>
      have hold (l : ι) (hl : (date i : ℕ) < (date l : ℕ)) :
          ∃ H : X × Vec d → Vec d, Measurable H ∧
            ∀ a, (fun y => H (a, y)) =ᵐ[volume] h a l :=
        ih (k - (date l : ℕ)) (by have := (date l).isLt; omega) l rfl
      let H' (l : ι) : X × Vec d → Vec d :=
        if hl : (date i : ℕ) < (date l : ℕ) then (hold l hl).choose else 0
      have hH' (l : ι) : Measurable (H' l) := by
        by_cases hl : (date i : ℕ) < (date l : ℕ)
        · simp only [H', dite_eq_left hl]
          exact (hold l hl).choose_spec.1
        · simp only [H', dite_eq_right hl]
          exact measurable_zero
      have hH'e (a : X) (l : ι) (hl : (date i : ℕ) < (date l : ℕ)) :
          (fun y => H' l (a, y)) =ᵐ[volume] h a l := by
        simp only [H', dite_eq_left hl]
        exact (hold l hl).choose_spec.2 a
      let Y (z : X × Vec d) : Vec d := incomingCurrent (fun l => (date l).val) (ζ z.1)
        (fun y => J (z.1, y)) (fun l y => H' l (z.1, y)) (date i) k z.2
      have hY : Measurable Y :=
        measurable_incomingCurrent_family _ ζ hζm hJ hH' _ _
      let φ (z : X × Vec d) : ℝ := ζ z.1 i z.2 * F z -
        vecDot (Y z) (classicalGradient (ζ z.1 i) z.2)
      have hφ : Measurable φ := by
        refine ((hζm i).mul hF).sub ?_
        unfold vecDot
        exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hY).mul
          (measurable_classicalGradient_family (fun a => ζ a i) (fun a => hζd a i) (hζm i) j)
      let S : Set (X × Vec d) := {z | z.2 ∈ W z.1 i}
      let Φ : X × Vec d → ℝ := S.indicator φ
      have hΦ : Measurable Φ := hφ.indicator (hWm i)
      have hΦs (a : X) : (fun y => Φ (a, y)) = (W a i).indicator (fun y => φ (a, y)) := by
        funext y
        by_cases hy : y ∈ W a i
        · rw [indicator_of_mem hy]
          exact indicator_of_mem (show (a, y) ∈ S from hy) φ
        · rw [indicator_of_notMem hy]
          exact indicator_of_notMem (show (a, y) ∉ S from hy) φ
      have hsol (a : X) : ∃ u : H1Function (W a i), h a i = (W a i).indicator u.grad ∧
          Neumann.IsWeakSolution u (fun y => Φ (a, y)) 0 ∧
          MemLp (fun y => Φ (a, y)) 2 volume := by
        obtain ⟨u, hu, hs⟩ := hh a i
        have hinc := incomingCurrent_ae_congr (fun l => (date l).val) (ζ a)
          (G := fun y => J (a, y)) (h := fun l y => H' l (a, y)) (date i) k (hJG a)
          (fun l hl => hH'e a l hl)
        have he : cutoffSource (ζ a i) (f a)
              (incomingCurrent (fun l => (date l).val) (ζ a) (G a) (h a) (date i) k)
            =ᵐ[volume] fun y => φ (a, y) := by
          filter_upwards [hFf a, hinc] with y hy hy'
          unfold cutoffSource
          rw [← hy, ← hy']
        have heW : cutoffSource (ζ a i) (f a)
              (incomingCurrent (fun l => (date l).val) (ζ a) (G a) (h a) (date i) k)
            =ᵐ[volume.restrict (W a i)] fun y => Φ (a, y) := by
          rw [hΦs]
          filter_upwards [he.filter_mono ae_restrict_le,
            ae_restrict_mem (hWo a i).measurableSet] with y hy hyW
          rw [hy, indicator_of_mem hyW]
        have hs' := isWeakSolution_congr_zeroFlux heW hs
        refine ⟨u, hu, hs', ?_⟩
        have h2 : MemLp (fun y => φ (a, y)) 2 (volume.restrict (W a i)) := by
          refine hs'.1.ae_eq ?_
          change (fun y => Φ (a, y)) =ᵐ[volume.restrict (W a i)] fun y => φ (a, y)
          rw [hΦs]
          exact indicator_ae_eq_restrict (hWo a i).measurableSet
        rw [hΦs]
        exact (memLp_indicator_iff_restrict (hWo a i).measurableSet).mpr h2
      choose u hu hus huL using hsol
      have hclass := measurable_L2_of_joint volume hΦ huL
      have hgrad := measurable_clearing_neumann_gradient hd (fun a => W a i)
        (fun a => hWo a i) (fun a => hWb a i) (fun a => hWin a i) (hWm i)
        (fun a => (huL a).toLp (fun y => Φ (a, y))) hclass (fun a y => Φ (a, y))
        (fun a => (huL a).coeFn_toLp.symm) u hus
      let HV := Lp (HilbertVec d) 2 (volume : Measure (Vec d))
      let : MeasurableSpace (HilbertVec d) := borel _
      let : BorelSpace (HilbertVec d) := ⟨rfl⟩
      let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
      obtain ⟨R, hR, hRe⟩ := exists_clearing_borel_L2_representative volume hgrad
      refine ⟨fun z => WithLp.ofLp (R z), ?_, fun a => ?_⟩
      · exact (PiLp.continuous_ofLp (p := 2)
          (β := fun _ : Fin d => ℝ)).measurable.comp hR
      · filter_upwards [hRe a, indicatedEnergyGradient_ae (hWo a i).measurableSet (u a)]
          with y hy hy'
        rw [hy, hy', hu a]
        by_cases hyW : y ∈ W a i
        · rw [indicator_of_mem hyW, indicator_of_mem hyW]
          rfl
        · rw [indicator_of_notMem hyW, indicator_of_notMem hyW]
          rfl
  choose H hHm hHe using hstep
  refine ⟨fun z => incomingCurrent (fun l => (date l).val) (ζ z.1) (fun y => J (z.1, y))
      (fun l y => H l (z.1, y)) 8 k z.2,
    measurable_incomingCurrent_family _ ζ hζm hJ hHm _ _, fun a => ?_⟩
  exact incomingCurrent_ae_congr _ (ζ a) 8 k (hJG a) (fun l _ => hHe l a)

end IsotropicDrift.Construction
