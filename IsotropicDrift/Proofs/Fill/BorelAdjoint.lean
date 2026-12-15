/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.GenerationAdjoint
public import IsotropicDrift.Proofs.Fill.HierarchyAdjointLp
public import IsotropicDrift.Proofs.Fill.BorelSetup
import IsotropicDrift.Proofs.Fill.AdjointPotential
import IsotropicDrift.Proofs.Fill.BorelComposition
import IsotropicDrift.Proofs.Fill.BorelCutoffs
import IsotropicDrift.Proofs.Clearing.MeasurableL2
import IsotropicDrift.Proofs.Clearing.MeasurableNeumann
import IsotropicDrift.Proofs.Clearing.BorelRepresentative
import IsotropicDrift.Foundations.Extension.BoundaryGeometry
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Borel representatives of the adjoint composition

For listed labels and a jointly measurable input, square integrable on a set containing the
sampling annuli, each adjoint step, and hence the composition in decreasing generation, has a
jointly measurable representative. The Neumann gradients are measurable because their weak
equations have measurable square-integrable sources (Section 8).
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Neumann

variable {d : ℕ}

private theorem extension_roundAnnulus_eq (c : Vec d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Foundations.Extension.roundAnnulus c a b = roundAnnulus c a b := by
  ext x
  have h : euclideanSqDist x c = vecEuclideanNorm (x - c) ^ 2 := by
    rw [vecEuclideanNorm_sq]
    rfl
  change (a ^ 2 < euclideanSqDist x c ∧ euclideanSqDist x c < b ^ 2) ↔
    (a < vecEuclideanNorm (x - c) ∧ vecEuclideanNorm (x - c) < b)
  rw [h, pow_lt_pow_iff_left₀ ha (vecEuclideanNorm_nonneg _) two_ne_zero,
    pow_lt_pow_iff_left₀ (vecEuclideanNorm_nonneg _) hb two_ne_zero]

/-- The selected Neumann gradients of a jointly measurable family of mean-zero sources on moving
annuli have a jointly measurable representative. -/
private theorem exists_fill_neumann_representative (hd : 2 ≤ d) {X : Type*} [MeasurableSpace X]
    {c : X → Vec d} {r : X → ℝ} (hc : Measurable c) (hr : Measurable r) (hr₀ : ∀ x, 0 < r x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : X → Vec d → ℝ) {f₀ : X × Vec d → ℝ} (hf₀ : Measurable f₀)
    (hae : ∀ x, (fun y => f₀ (x, y)) =ᵐ[volume]
      (roundAnnulus (c x) (r x * a) (r x * b)).indicator (f x))
    (hLp : ∀ x, MemL2On (roundAnnulus (c x) (r x * a) (r x * b)) (f x))
    (hmean : ∀ x, MeanZeroOn (roundAnnulus (c x) (r x * a) (r x * b)) (f x)) :
    ∃ G : X × Vec d → Vec d, Measurable G ∧ ∀ x,
      (fun y => G (x, y)) =ᵐ[volume] (roundAnnulus (c x) (r x * a) (r x * b)).indicator
        (fillScalarNeumannGrad (roundAnnulus (c x) (r x * a) (r x * b)) (f x)) ∧
      GradMemLpOn (roundAnnulus (c x) (r x * a) (r x * b)) 2
        (fillScalarNeumannGrad (roundAnnulus (c x) (r x * a) (r x * b)) (f x)) := by
  let A : X → Set (Vec d) := fun x => roundAnnulus (c x) (r x * a) (r x * b)
  have hA (x : X) : IsOpen (A x) := isOpen_roundAnnulus _ _ _
  have hab' (x : X) : r x * a < r x * b := mul_lt_mul_of_pos_left hab (hr₀ x)
  have haa (x : X) : 0 < r x * a := mul_pos (hr₀ x) ha
  have hbdd (x : X) : Bornology.IsBounded (A x) := by
    refine (Metric.isBounded_closedBall (x := c x) (r := r x * b)).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans hy.2.le
  have hin (x : X) : Foundations.Extension.HasLocalInwardDirections (A x) := by
    have h := Foundations.Extension.hasLocalInwardDirections_roundAnnulus (c x) (haa x) (hab' x)
    rwa [extension_roundAnnulus_eq (c x) (haa x).le ((haa x).trans (hab' x)).le] at h
  have hAm : MeasurableSet {z : X × Vec d | z.2 ∈ A z.1} := by
    have hm : Measurable (fun p : X × Vec d => vecEuclideanNorm (p.2 - c p.1)) :=
      continuous_vecEuclideanNorm.measurable.comp (measurable_snd.sub (hc.comp measurable_fst))
    exact (measurableSet_lt ((hr.comp measurable_fst).mul_const a) hm).inter
      (measurableSet_lt hm ((hr.comp measurable_fst).mul_const b))
  have hex (x : X) : ∃ u : H1Function (A x), IsWeakSolution u (f x) 0 :=
    exists_annularAdjointPotential hd ha hab (c x) (hr₀ x) (hLp x) (hmean x)
  have hsec (x : X) : (fun y => f₀ (x, y)) =ᵐ[volumeOn (A x)] f x := by
    filter_upwards [ae_restrict_of_ae (hae x), ae_restrict_mem (hA x).measurableSet] with y hy hyA
    rw [hy, indicator_of_mem hyA]
  have hsol (x : X) : IsWeakSolution (hex x).choose (fun y => f₀ (x, y)) 0 := by
    have hs := (hex x).choose_spec
    refine ⟨MemLp.ae_eq (hsec x).symm hs.1, hs.2.1, fun w => ?_⟩
    have h := integral_congr_ae ((hsec x).mono fun y hy => congrArg (fun t => t * w y) hy)
    rw [h]
    exact hs.2.2 w
  have hLp₀ (x : X) : MemLp (fun y => f₀ (x, y)) 2 volume :=
    MemLp.ae_eq (hae x).symm ((memLp_indicator_iff_restrict (hA x).measurableSet).mpr (hLp x))
  have hF := measurable_L2_of_joint (volume : Measure (Vec d)) hf₀ hLp₀
  have hgrad := measurable_clearing_neumann_gradient (by omega : 0 < d) A hA hbdd hin hAm
    (fun x => (hLp₀ x).toLp (fun y => f₀ (x, y))) hF (fun x y => f₀ (x, y))
    (fun x => (hLp₀ x).coeFn_toLp.symm) (fun x => (hex x).choose) hsol
  obtain ⟨H, hH, hHae⟩ := exists_clearing_borel_L2_representative
    (volume : Measure (Vec d)) hgrad
  refine ⟨fun p => (H p).toVec, ?_, fun x => ?_⟩
  · exact (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).measurable.comp hH
  have he : fillScalarNeumannGrad (A x) (f x) = (hex x).choose.grad :=
    fillScalarNeumannGrad_eq (hex x)
  refine ⟨?_, ?_⟩
  · filter_upwards [hHae x, indicatedEnergyGradient_ae (hA x).measurableSet (hex x).choose]
      with y hy hy'
    change (H (x, y)).toVec = (A x).indicator (fillScalarNeumannGrad (A x) (f x)) y
    rw [hy, hy', he]
    by_cases hyA : y ∈ A x
    · rw [indicator_of_mem hyA, indicator_of_mem hyA]
      rfl
    · rw [indicator_of_notMem hyA, indicator_of_notMem hyA]
      rfl
  · change GradMemLpOn (A x) 2 (fillScalarNeumannGrad (A x) (f x))
    rw [he]
    exact (hex x).choose.gradMemL2

/-- The centered adjoint source of a jointly measurable input on moving annuli has a jointly
measurable representative, vanishing off the annulus. -/
private theorem exists_fill_source_representative {X : Type*} [MeasurableSpace X]
    (A : X → Set (Vec d)) (hAo : ∀ x, IsOpen (A x)) (hApos : ∀ x, 0 < volume (A x))
    (hAfin : ∀ x, volume (A x) ≠ ⊤)
    (hAm : MeasurableSet {p : X × Vec d | p.2 ∈ A p.1})
    (g : X → Vec d → ℝ) {g₀ : X × Vec d → ℝ} (hg₀ : Measurable g₀)
    (hgae : ∀ x, (fun y => g₀ (x, y)) =ᵐ[volume.restrict (A x)] g x)
    (hgL : ∀ x, MemLp (g x) 2 (volume.restrict (A x))) :
    ∃ f₀ : X × Vec d → ℝ, Measurable f₀ ∧
      (∀ x, (fun y => f₀ (x, y)) =ᵐ[volume]
        (A x).indicator (fun y => g x y - integralAverage (A x) (g x))) ∧
      (∀ x, MemL2On (A x) (fun y => g x y - integralAverage (A x) (g x))) ∧
      ∀ x, MeanZeroOn (A x) (fun y => g x y - integralAverage (A x) (g x)) := by
  let m : X → ℝ := fun x => integralAverage (A x) (fun y => g₀ (x, y))
  have hm : Measurable m := measurable_integralAverage_moving A hAm hg₀
  have hme (x : X) : m x = integralAverage (A x) (g x) :=
    integralAverage_congr_of_subset subset_rfl (hgae x)
  refine ⟨{p : X × Vec d | p.2 ∈ A p.1}.indicator (fun p => g₀ p - m p.1),
    (hg₀.sub (hm.comp measurable_fst)).indicator hAm, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · filter_upwards [(ae_restrict_iff' (hAo x).measurableSet).mp (hgae x)] with y hy
    by_cases hyA : y ∈ A x
    · rw [indicator_of_mem hyA,
        indicator_of_mem (show (x, y) ∈ {p : X × Vec d | p.2 ∈ A p.1} from hyA)]
      change g₀ (x, y) - m x = g x y - integralAverage (A x) (g x)
      rw [hy hyA, hme]
    · rw [indicator_of_notMem hyA,
        indicator_of_notMem (show (x, y) ∉ {p : X × Vec d | p.2 ∈ A p.1} from hyA)]
  · have : IsFiniteMeasure (volume.restrict (A x)) := isFiniteMeasure_restrict.mpr (hAfin x)
    exact (hgL x).sub (memLp_const _)
  · have : IsFiniteMeasure (volume.restrict (A x)) := isFiniteMeasure_restrict.mpr (hAfin x)
    exact meanZeroOn_sub_integralAverage ((hgL x).integrable (by norm_num)) (hApos x)
      (hAfin x).lt_top

/-- An adjoint step with a jointly measurable cutoff on moving annuli has a jointly measurable
representative. -/
private theorem exists_fill_annular_adjoint_representative (hd : 2 ≤ d) {X : Type*}
    [MeasurableSpace X] {c : X → Vec d} {r : X → ℝ} (hc : Measurable c) (hr : Measurable r)
    (hr₀ : ∀ x, 0 < r x) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ξ : X → Vec d → ℝ) (hξm : Measurable (fun p : X × Vec d => ξ p.1 p.2))
    (hRange : ∀ x y, 0 ≤ ξ x y ∧ ξ x y ≤ 1)
    (hbound : ∀ x, ∃ L : ℝ, ∀ y, vecEuclideanNorm (classicalGradient (ξ x) y) ≤ L)
    {Dξ : X × Vec d → Vec d} (hDm : Measurable Dξ)
    (hDae : ∀ x, (fun y => Dξ (x, y)) =ᵐ[volume] classicalGradient (ξ x))
    {Ω : Set (Vec d)} (hAΩ : ∀ x, roundAnnulus (c x) (r x * a) (r x * b) ⊆ Ω)
    (Z : X → Vec d → Vec d) {G₀ : X × Vec d → Vec d} (hG₀ : Measurable G₀)
    (hae : ∀ x, (fun y => G₀ (x, y)) =ᵐ[volume.restrict Ω] Z x)
    (hZ : ∀ x, VecMemLp 2 Ω (Z x)) :
    ∃ G : X × Vec d → Vec d, Measurable G ∧ ∀ x,
      (fun y => G (x, y)) =ᵐ[volume.restrict Ω]
        fillAnnularAdjointStep (roundAnnulus (c x) (r x * a) (r x * b)) (ξ x) (Z x) ∧
      VecMemLp 2 Ω
        (fillAnnularAdjointStep (roundAnnulus (c x) (r x * a) (r x * b)) (ξ x) (Z x)) := by
  let A : X → Set (Vec d) := fun x => roundAnnulus (c x) (r x * a) (r x * b)
  have hAo (x : X) : IsOpen (A x) := isOpen_roundAnnulus _ _ _
  have hAfin (x : X) : volume (A x) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (Metric.isBounded_closedBall (x := c x)
      (r := r x * b)).measure_lt_top.ne (measure_mono fun y hy => ?_)
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans hy.2.le
  have hApos (x : X) : 0 < volume (A x) := (hAo x).measure_pos volume
    (roundAnnulus_nonempty (by omega) _ (mul_nonneg (hr₀ x).le ha.le)
      (mul_lt_mul_of_pos_left hab (hr₀ x)))
  have hAm : MeasurableSet {p : X × Vec d | p.2 ∈ A p.1} := by
    have hn : Measurable (fun p : X × Vec d => vecEuclideanNorm (p.2 - c p.1)) :=
      continuous_vecEuclideanNorm.measurable.comp (measurable_snd.sub (hc.comp measurable_fst))
    exact (measurableSet_lt ((hr.comp measurable_fst).mul_const a) hn).inter
      (measurableSet_lt hn ((hr.comp measurable_fst).mul_const b))
  have hg₀ : Measurable (fun p => vecDot (Dξ p) (G₀ p)) := by
    change Measurable fun p => ∑ k, Dξ p k * G₀ p k
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp hDm).mul ((measurable_pi_apply k).comp hG₀)
  have hgae (x : X) : (fun y => vecDot (Dξ (x, y)) (G₀ (x, y))) =ᵐ[volume.restrict (A x)]
      fillAdjointSource (ξ x) (Z x) := by
    filter_upwards [ae_restrict_of_ae (hDae x),
      ae_restrict_of_ae_restrict_of_subset (hAΩ x) (hae x)] with y h1 h2
    change vecDot (Dξ (x, y)) (G₀ (x, y)) = vecDot (classicalGradient (ξ x) y) (Z x y)
    rw [h1, h2]
  have hZA (x : X) : VecMemLp 2 (A x) (Z x) := fun k =>
    (hZ x k).mono_measure (Measure.restrict_mono_set volume (hAΩ x))
  have hgL (x : X) : MemLp (fillAdjointSource (ξ x) (Z x)) 2 (volume.restrict (A x)) := by
    obtain ⟨L, hL⟩ := hbound x
    exact (fillAdjointSource_lp hL (hZA x)).1
  obtain ⟨f₀, hf₀, hfae, hfL, hfmean⟩ := exists_fill_source_representative A hAo hApos hAfin
    hAm (fun x => fillAdjointSource (ξ x) (Z x)) hg₀ hgae hgL
  obtain ⟨Gv, hGv, hGvae⟩ := exists_fill_neumann_representative hd hc hr hr₀ ha hab
    _ hf₀ hfae hfL hfmean
  refine ⟨fun p => (1 - ξ p.1 p.2) • G₀ p - Gv p,
    ((measurable_const.sub hξm).smul hG₀).sub hGv, fun x => ⟨?_, fun k => ?_⟩⟩
  · filter_upwards [hae x, ae_restrict_of_ae (hGvae x).1] with y h1 h2
    rw [h1, h2]
    rfl
  · have hξx : Measurable (ξ x) := hξm.comp measurable_prodMk_left
    have h1 : MemLp (fun y => (1 - ξ x y) * Z x y k) 2 (volume.restrict Ω) := by
      refine (hZ x k).of_le_mul (c := 1)
        ((measurable_const.sub hξx).aestronglyMeasurable.mul (hZ x k).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith only [(hRange x y).2], by linarith only [(hRange x y).1]⟩
    have h2 : MemLp ((A x).indicator (fun y => fillScalarNeumannGrad (A x)
        (fun y => fillAdjointSource (ξ x) (Z x) y -
          integralAverage (A x) (fillAdjointSource (ξ x) (Z x))) y k)) 2
        (volume.restrict Ω) := by
      refine (memLp_indicator_iff_restrict (hAo x).measurableSet).mpr ?_
      rw [Measure.restrict_restrict_of_subset (hAΩ x)]
      exact (hGvae x).2 k
    refine (h1.sub h2).ae_eq (Eventually.of_forall fun y => ?_)
    change (1 - ξ x y) * Z x y k - _ = (1 - ξ x y) * Z x y k -
      (A x).indicator (fillScalarNeumannGrad (A x) (fun y => fillAdjointSource (ξ x) (Z x) y -
        integralAverage (A x) (fillAdjointSource (ξ x) (Z x)))) y k
    congr 1
    by_cases hy : y ∈ A x
    · rw [indicator_of_mem hy, indicator_of_mem hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
      rfl

variable {X : Type*} [MeasurableSpace X] {N : ℕ} {β : Fin N → X → Label d}

private theorem hierarchyFillAdjointStep_eq_annular (I : Finset (Label d)) (γ : Label d)
    (Z : Vec d → Vec d) :
    hierarchyFillAdjointStep I 7 7.8 8 9 γ Z = fillAnnularAdjointStep
      (roundAnnulus γ.center (cRad d * γ.radius * 7) (cRad d * γ.radius * 9))
      (hierarchyFillCutoff (↑I) 7 7.8 8 9 γ) Z := by
  unfold hierarchyFillAdjointStep
  rfl

private theorem hierarchyFillCutoff_mem_unit (I : Set (Label d)) {p₁ p₂ : ℝ}
    (h₁₂ : p₁ < 0.99 * p₂) (p₃ p₄ : ℝ) {γ : Label d} (hγ : 0 < cRad d * γ.radius) (y : Vec d) :
    0 ≤ hierarchyFillCutoff I p₁ p₂ p₃ p₄ γ y ∧ hierarchyFillCutoff I p₁ p₂ p₃ p₄ γ y ≤ 1 := by
  unfold hierarchyFillCutoff
  exact (fillCutoff_ramp_bounds (fillFreeBalls I p₃ p₄ γ) γ.center
    (mul_lt_mul_of_pos_right h₁₂ hγ)).2.1 y

/-- One adjoint step of the interior fill has a jointly measurable representative. -/
private theorem exists_adjoint_step_representative (hd : 2 ≤ d) (hβ : ∀ i, Measurable (β i))
    (hr : ∀ i x, 0 < (β i x).radius)
    (I : X → Finset (Label d)) (hI : ∀ x, (↑(I x) : Set (Label d)) = range fun i => β i x)
    {Ω : Set (Vec d)} (i : Fin N)
    (hsub : ∀ x, eAnnulus (β i x).center (7 * (cRad d * (β i x).radius))
      (9 * (cRad d * (β i x).radius)) ⊆ Ω)
    (Z : X → Vec d → Vec d) {G₀ : X × Vec d → Vec d} (hG₀ : Measurable G₀)
    (hae : ∀ x, (fun y => G₀ (x, y)) =ᵐ[volume.restrict Ω] Z x)
    (hZ : ∀ x, VecMemLp 2 Ω (Z x)) :
    ∃ G : X × Vec d → Vec d, Measurable G ∧ ∀ x,
      (fun y => G (x, y)) =ᵐ[volume.restrict Ω]
        hierarchyFillAdjointStep (I x) 7 7.8 8 9 (β i x) (Z x) ∧
      VecMemLp 2 Ω (hierarchyFillAdjointStep (I x) 7 7.8 8 9 (β i x) (Z x)) := by
  have hρ (x : X) : 0 < cRad d * (β i x).radius :=
    mul_pos (by unfold cRad; positivity) (hr i x)
  let ξ : X → Vec d → ℝ := fun x => hierarchyFillCutoff (↑(I x)) 7 7.8 8 9 (β i x)
  have hξr (x : X) : ξ x =
      hierarchyFillCutoff (range fun k => β k x) 7 7.8 8 9 (β i x) := by
    simp only [ξ, hI]
  have hξm : Measurable (fun p : X × Vec d => ξ p.1 p.2) := by
    simp only [hξr]
    exact measurable_fill_cutoff hβ hr 7 7.8 (by norm_num) (by norm_num) i
  have hbound (x : X) : ∃ L : ℝ, ∀ y, vecEuclideanNorm (classicalGradient (ξ x) y) ≤ L := by
    rw [hξr]
    obtain ⟨L, _, _, h⟩ := fill_cutoff_lipschitz (β := β) hr (p₁ := 7) (p₂ := 7.8)
      (by norm_num) 8 9 i x
    exact ⟨L, h⟩
  have hRange (x : X) (y : Vec d) : 0 ≤ ξ x y ∧ ξ x y ≤ 1 :=
    hierarchyFillCutoff_mem_unit _ (by norm_num) 8 9 (hρ x) y
  obtain ⟨Dξ, hDm, hDae⟩ : ∃ Dξ : X × Vec d → Vec d, Measurable Dξ ∧
      ∀ x, (fun y => Dξ (x, y)) =ᵐ[volume] classicalGradient (ξ x) := by
    obtain ⟨G, hG, h⟩ := exists_fill_cutoff_gradient hβ hr (p₁ := 7) (p₂ := 7.8) (p₃ := 8)
      (p₄ := 9) (by norm_num) (by norm_num) (by norm_num) i
    refine ⟨G, hG, fun x => ?_⟩
    rw [hξr]
    exact h x
  have hAΩ (x : X) : roundAnnulus (β i x).center (cRad d * (β i x).radius * 7)
      (cRad d * (β i x).radius * 9) ⊆ Ω := by
    intro y hy
    refine hsub x ?_
    change 7 * (cRad d * (β i x).radius) < vecEuclideanNorm (y - (β i x).center) ∧
      vecEuclideanNorm (y - (β i x).center) < 9 * (cRad d * (β i x).radius)
    rw [mul_comm 7, mul_comm 9]
    exact hy
  have h := exists_fill_annular_adjoint_representative hd (c := fun x => (β i x).center)
    (r := fun x => cRad d * (β i x).radius) (measurable_fill_center hβ i)
    ((measurable_label_radius.comp (hβ i)).const_mul (cRad d)) hρ (a := 7) (b := 9)
    (by norm_num) (by norm_num) ξ hξm hRange hbound hDm hDae (Ω := Ω) hAΩ Z hG₀ hae hZ
  obtain ⟨G, hG, hh⟩ := h
  refine ⟨G, hG, fun x => ?_⟩
  rw [hierarchyFillAdjointStep_eq_annular]
  exact hh x

/-- The adjoint composition through any number of generations has a jointly measurable
representative. -/
theorem exists_adjoint_composition_representative (hd : 2 ≤ d) (hβ : ∀ i, Measurable (β i))
    (hinj : ∀ x, Function.Injective (fun i => β i x)) (hr : ∀ i x, 0 < (β i x).radius)
    (I : X → Finset (Label d)) (hI : ∀ x, (↑(I x) : Set (Label d)) = range fun i => β i x)
    {Ω : Set (Vec d)}
    (hsub : ∀ i x, eAnnulus (β i x).center (7 * (cRad d * (β i x).radius))
      (9 * (cRad d * (β i x).radius)) ⊆ Ω)
    (j : ℕ) (Z : X → Vec d → Vec d) {G₀ : X × Vec d → Vec d} (hG₀ : Measurable G₀)
    (hae : ∀ x, (fun y => G₀ (x, y)) =ᵐ[volume.restrict Ω] Z x)
    (hZ : ∀ x, VecMemLp 2 Ω (Z x)) :
    ∃ G : X × Vec d → Vec d, Measurable G ∧ ∀ x, (fun y => G (x, y)) =ᵐ[volume.restrict Ω]
      fillAdjointThrough (I x) (hierarchyFillAdjointStep (I x) 7 7.8 8 9) j (Z x) := by
  induction j generalizing Z G₀ with
  | zero => exact ⟨G₀, hG₀, hae⟩
  | succ j ih =>
    have hstep (i : Fin N) := exists_adjoint_step_representative hd hβ hr I hI i (hsub i)
      Z hG₀ hae hZ
    choose G₁ hG₁ h₁ using hstep
    let G' : X × Vec d → Vec d := fun p => G₀ p +
      ∑ i, if (β i p.1).generation = j then G₁ i p - G₀ p else 0
    have hG' : Measurable G' := by
      refine hG₀.add (Finset.measurable_sum _ fun i _ => Measurable.ite ?_
        ((hG₁ i).sub hG₀) measurable_const)
      exact (measurable_label_generation.comp ((hβ i).comp measurable_fst))
        (measurableSet_singleton j)
    let Z' : X → Vec d → Vec d := fun x => fillGeneration (I x)
      (hierarchyFillAdjointStep (I x) 7 7.8 8 9) j (Z x)
    have hZ'eq (x : X) : Z' x = fun y => Z x y + ∑ i, if (β i x).generation = j then
        hierarchyFillAdjointStep (I x) 7 7.8 8 9 (β i x) (Z x) y - Z x y else 0 := by
      funext y
      exact congrArg (fun s => Z x y + s)
        (fill_sum_listed (fun i => β i x) (hinj x) (I x) (hI x) j (fun γ =>
          hierarchyFillAdjointStep (I x) 7 7.8 8 9 γ (Z x) y - Z x y))
    have hae' (x : X) : (fun y => G' (x, y)) =ᵐ[volume.restrict Ω] Z' x := by
      have hall : ∀ᵐ y ∂volume.restrict Ω, ∀ i,
          G₁ i (x, y) = hierarchyFillAdjointStep (I x) 7 7.8 8 9 (β i x) (Z x) y :=
        ae_all_iff.mpr fun i => (h₁ i x).1
      filter_upwards [hae x, hall] with y h0 hs
      rw [hZ'eq]
      simp only [G', h0, hs]
    have hZ' (x : X) : VecMemLp 2 Ω (Z' x) := by
      intro k
      have hsum : MemLp (fun y => ∑ i, if (β i x).generation = j then
          hierarchyFillAdjointStep (I x) 7 7.8 8 9 (β i x) (Z x) y k - Z x y k else 0) 2
          (volume.restrict Ω) := by
        refine memLp_finsetSum _ fun i _ => ?_
        by_cases h : (β i x).generation = j
        · simp only [h, ite_true]
          exact ((h₁ i x).2 k).sub (hZ x k)
        · simp only [h, ite_false]
          exact MemLp.zero
      refine ((hZ x k).add hsum).ae_eq (Eventually.of_forall fun y => ?_)
      rw [hZ'eq]
      simp only [Pi.add_apply, Finset.sum_apply]
      refine congrArg (fun s => _ + s) (Finset.sum_congr rfl fun i _ => ?_)
      split <;> rfl
    exact ih Z' hG' hae' hZ'

end IsotropicDrift.Construction

end
