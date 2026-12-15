/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.OneBallLabel
public import IsotropicDrift.Foundations.SweepCore.SkewCorrection
import IsotropicDrift.Foundations.SweepCore.ZeroBoundarySum
import IsotropicDrift.Foundations.SweepCore.GenerationBound
import IsotropicDrift.Foundations.SweepCore.Solenoidal
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Corrections for one generation on a sweep component

Inside one component, all the solve balls of a generation are disjoint.
The finite sum is solenoidal, its skew potential lies in the
zero-boundary Sobolev space of the component, and the estimate
is exactly the single-generation estimate at Section 8.
-/

public section

open MeasureTheory Set
open scoped ENNReal Function

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

private theorem colDiv_sum {ι : Type*} [Fintype ι]
    (D : ι → Fin d → Fin d → Vec d → Vec d) :
    colDiv (fun j k x => ∑ i, D i j k x) = fun x => ∑ i, colDiv (D i) x := by
  funext x j
  simp only [colDiv, Finset.sum_apply]
  exact Finset.sum_comm

private theorem isSkew_sum {ι : Type*} [Fintype ι] {A : ι → Mat d}
    (hA : ∀ i, IsSkew (A i)) : IsSkew (∑ i, A i) := by
  unfold IsSkew at *
  rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hA i

/-- The skew correction of one sweep ball, as defined in Section 8. -/
@[expose] noncomputable def sweepLabelPotential (n : ℕ) (β : Label d) (A : Set (Vec d))
    (F : Vec d → Vec d) : Vec d → Mat d :=
  let R := sweepRadius n β
  Bogovskii.roundHomotopy β.center R
    (Bogovskii.scaledRoundDensity β.center R (NewtonGreen.radialMollifier (d := d) (1 / 8)))
    (sweepLabelCurrent n β A F)

/-- The supported correction and estimate at one generation of
Section 8 for the balls whose sweep balls lie in a fixed component. -/
theorem exists_generation_correction (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n j : ℕ) (Bs : Set (LBall d)),
      AttachedClauseI (varthetaD d) Bs →
      ∀ {ι : Type} [Fintype ι] (β : ι → LBall d)
        (_hβ : ∀ i, β i ∈ Bs) (_hb : ∀ i, 0 < (β i).radius)
        (_hgen : ∀ i, (β i).label.generation = j),
      let D := fun i => sweepBall n (β i).toLabel
      let B := fun i => (β i).ball
      let A := higherUnion Bs j
      ∀ {W V : Set (Vec d)}, IsOpen W → MeasurableSet V → W ⊆ V →
        (∀ i, D i ⊆ W) → Pairwise (Disjoint on D) →
        closure A =ᵐ[volume.restrict W] A →
        ∀ {F : Vec d → Vec d}, Measurable F → VecMemLp (2 * d : ℕ) V F → IsDivFreeOn V F →
        let H := fun x => ∑ i, sweepLabelCurrent n (β i).toLabel A F x
        let Q := fun x => ∑ i, sweepLabelPotential n (β i).toLabel A F x
        ∃ DQ : Fin d → Fin d → Vec d → Vec d,
          VecMemLp (2 * d : ℕ) univ H ∧ is_solenoidal H ∧
          IsW10pMat (2 * d : ℕ) W Q DQ ∧ (∀ x, IsSkew (Q x)) ∧
          (∀ x ∉ W, H x = 0 ∧ ∀ i j, DQ i j x = 0) ∧ colDiv DQ =ᵐ[volume] H ∧
          (∀ p ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
            vecLpNorm p (W \ closure A) (fun x => F x - H x) ≤
              (1 + ENNReal.ofReal (C * (muStage d n)⁻¹)) * vecLpNorm p ((W \ A) \ ⋃ i, B i) F) := by
  obtain ⟨C, hC, hball⟩ := exists_sweep_label_correction hd
  refine ⟨C, hC, ?_⟩
  intro n j Bs hGeom ι _ β hβ hb hgen D B A W V hW hV hWV hDW hdis hCl F hFm hF hFsol Hsum Qsum
  have hd₀ : 0 < d := by omega
  have hp₂ : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) :=
    by exact_mod_cast (show 1 ≤ 2 * d by omega)
  let : Fact (1 ≤ ((2 * d : ℕ) : ℝ≥0∞)) := ⟨hp₂⟩
  have hBD (i : ι) : B i ⊆ D i := subset_sweepBall hd₀ (β i).toLabel (hb i)
  have hDlp (i : ι) : VecMemLp (2 * d : ℕ) (D i) F :=
    fun k => (hF k).mono_measure (Measure.restrict_mono_set _ ((hDW i).trans hWV))
  have hDsol (i : ι) : IsDivFreeOn (D i) F :=
    isDivFreeOn_of_subset ((hDW i).trans hWV) hV hFsol
  let R := fun i : ι => sweepRadius n (β i).toLabel
  let H := fun i : ι => sweepLabelCurrent n (β i).toLabel A F
  let w := fun i : ι => sweepLabelGradient n (β i).toLabel A F
  have hBall (i : ι) := hball n Bs hGeom (β i) (hβ i) (hb i)
  have hR (i : ι) : (β i).radius < R i := (hBall i).1
  have hDR (i : ι) : D i = euclideanBall (β i).center (R i) := (hBall i).2.1
  have hDR' := hDR
  have hCorr (i : ι) := (hBall i).2.2 hFm (hDlp i) (hDsol i)
  have hHC (i : ι) : higherUnion Bs (β i).label.generation = A := congrArg (higherUnion Bs) (hgen i)
  have hSpec (i : ι) :
      VecMemLp (2 * d : ℕ) univ (H i) ∧ VecMemLp (2 * d : ℕ) univ (w i) ∧
      is_solenoidal (H i) ∧ (∀ x ∉ D i, H i x = 0 ∧ w i x = 0) ∧
      (∀ x ∈ D i \ closure A,
        F x - H i x = (1 - sweepCollar (β i).center (β i).radius (R i) x) • F x - w i x) ∧
      (∀ p ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
        vecLpNorm p (D i) (w i) ≤ ENNReal.ofReal (C * (muStage d n)⁻¹) *
          vecLpNorm p ((D i \ A) \ B i) F) := by
    have h := hCorr i
    dsimp only at h
    rwa [hHC i] at h
  have hH (i : ι) := (hSpec i).1
  have hw (i : ι) := (hSpec i).2.1
  have hHs (i : ι) := (hSpec i).2.2.1
  have hzero (i : ι) := (hSpec i).2.2.2.1
  have hrel (i : ι) := (hSpec i).2.2.2.2.1
  have hbound (i : ι) := (hSpec i).2.2.2.2.2
  have hR₀ (i : ι) := (hb i).trans (hR i)
  let Q := fun i : ι => sweepLabelPotential n (β i).toLabel A F
  have hDmeas (i : ι) : MeasurableSet (D i) := (hDR' i).symm ▸ measurableSet_euclideanBall _ _
  have hQ (i : ι) : (∀ x, IsSkew (Q i x)) ∧ ∃ DQ : Fin d → Fin d → Vec d → Vec d,
      IsW10pMat (2 * d : ℕ) W (Q i) DQ ∧ colDiv DQ =ᵐ[volume] H i ∧
        ∀ k l x, x ∉ W → DQ k l x = 0 := by
    have hHi : VecMemLp (2 * d : ℕ) (D i) (H i) :=
      fun k => (hH i k).mono_measure (Measure.restrict_mono_set _ (subset_univ _))
    obtain ⟨_, hsk, _, DQ, hQW, hdiv, hDQ₀⟩ := sweep_round_correction hd (β i).center (hR₀ i)
      (hDR i ▸ hHi) (hHs i) (fun x hx => (hzero i x (fun h => hx (hDR i ▸ h))).1)
    exact ⟨hsk, DQ, (hQW W hW (hDR i ▸ hDW i)).1, hdiv,
      fun k l x hx => hDQ₀ k l x (fun h => hx (hDW i ((hDR' i).symm ▸ h)))⟩
  choose DQ hDQ hdiv hD₀ using fun i : ι => (hQ i).2
  refine ⟨fun k l x => ∑ i, DQ i k l x, ?_,
    is_solenoidal_finsetSum Finset.univ hp₂ (fun i _ => hH i) (fun i _ => hHs i),
    isW10pMat_sum hW hDQ, fun x => isSkew_sum (fun i => (hQ i).1 x), ?_, ?_, ?_⟩
  · intro k
    change MemLp (fun x => (∑ i, H i x) k) _ _
    simp only [Finset.sum_apply]
    exact memLp_finsetSum Finset.univ (fun i _ => hH i k)
  · intro x hx
    exact ⟨Finset.sum_eq_zero (fun i _ => (hzero i x (fun h => hx (hDW i h))).1),
      fun k l => Finset.sum_eq_zero fun i _ => hD₀ i k l x hx⟩
  · rw [colDiv_sum]
    filter_upwards [ae_all_iff.mpr hdiv] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  · intro p hp
    have hpp : 1 ≤ p ∧ p ≠ ∞ := by
      rcases hp with (heq | heq)
      · rw [heq]
        exact ⟨by norm_num, by norm_num⟩
      · rw [mem_singleton_iff] at heq
        rw [heq]
        exact ⟨hp₂, ENNReal.natCast_ne_top _⟩
    let E := (closure A)ᶜ
    let η := fun i => sweepCollar (β i).center (β i).radius (R i)
    have hη (i : ι) := sweepCollar_spec (β i).center (hb i) (hR i)
    have hBmeas (i : ι) : MeasurableSet (B i) := by
      rw [show B i = eBall (β i).center (β i).radius from rfl,
        GoodLambda.eBall_eq_roundBall _ (hb i)]
      exact measurableSet_euclideanBall _ _
    have hη₁ (i : ι) (x : Vec d) (hx : x ∈ B i) : η i x = 1 := by
      apply (hη i).2.2.2.2.1 x
      apply euclideanBall_mono (hb i).le (by linarith only [hR i])
      exact GoodLambda.eBall_eq_roundBall _ (hb i) ▸ hx
    have hη₀ (i : ι) (x : Vec d) (hx : x ∉ D i) : η i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx ((hDR' i).symm ▸ ((hη i).2.2.1 h)))
    have hwm (i : ι) : AEMeasurable (w i) volume :=
      aemeasurable_pi_iff.2 fun k => by
        have h := hw i k
        rw [Measure.restrict_univ] at h
        exact h.aestronglyMeasurable.aemeasurable
    have hloc (i : ι) (x : Vec d) (hxi : x ∈ D i) (hxe : x ∈ E) :
        F x - H i x = (1 - η i x) • F x - w i x := by
      apply hrel i x
      exact ⟨hxi, hxe⟩
    have hCa := (ae_restrict_iff' hW.measurableSet).mp hCl
    have hdomains (i : ι) : ((D i \ A) \ B i) =ᵐ[volume] D i ∩ (E \ ⋃ l, B l) := by
      filter_upwards [hCa] with x hx
      apply propext
      have hxB (hxi : x ∈ D i) : x ∈ (⋃ l, B l) ↔ x ∈ B i := by
        constructor
        · intro h
          obtain ⟨l, hl⟩ := mem_iUnion.mp h
          by_cases he : l = i
          · exact he ▸ hl
          · exact (Set.disjoint_left.mp (hdis he) (hBD l hl) hxi).elim
        · exact fun h => mem_iUnion.mpr ⟨i, h⟩
      refine ⟨fun h => ⟨h.1.1, ?_, fun hl => h.2 ((hxB h.1.1).mp hl)⟩,
        fun h => ⟨⟨h.1, ?_⟩, fun hi => h.2.2 ((hxB h.1).mpr hi)⟩⟩
      · exact fun ha => h.1.2 ((Eq.to_iff (hx (hDW i h.1.1))).mp ha)
      · exact fun ha => h.2.1 ((Eq.to_iff (hx (hDW i h.1))).mpr ha)
    have hn (i : ι) : vecLpNorm p (D i) (w i) ≤
        ENNReal.ofReal (C * (muStage d n)⁻¹) * vecLpNorm p (D i ∩ (E \ ⋃ l, B l)) F := by
      have h := hbound i p hp
      unfold vecLpNorm at h ⊢
      rwa [Measure.restrict_congr_set (hdomains i)] at h
    have hbnd := sweep_generation_bound hpp.1 hpp.2 hDmeas hBmeas hW.measurableSet
      isClosed_closure.measurableSet.compl hdis hDW hBD
      (fun i => (hη i).1.continuous.measurable) (fun i => (hη i).2.2.2.1)
      hη₁ hη₀ hFm.aemeasurable hwm (fun i x hx => (hzero i x hx).1)
      (fun i x hx => (hzero i x hx).2) hloc hn
    have hWdom : (W ∩ (E \ ⋃ i, B i)) =ᵐ[volume] ((W \ A) \ ⋃ i, B i) := by
      filter_upwards [hCa] with x hx
      apply propext
      exact ⟨fun h => ⟨⟨h.1, fun ha => h.2.1 ((Eq.to_iff (hx h.1)).mpr ha)⟩, h.2.2⟩,
        fun h => ⟨h.1.1, fun ha => h.1.2 ((Eq.to_iff (hx h.1.1)).mp ha), h.2⟩⟩
    unfold vecLpNorm at hbnd ⊢
    rw [Measure.restrict_congr_set hWdom] at hbnd
    exact hbnd

end IsotropicDrift.Foundations.SweepCore
