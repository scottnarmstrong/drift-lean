/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.DensityMoment
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Density.CellMoments
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Order.LiminfLimsup

/-!
# Mean and moments of the invariant density (Section 15)

The cell integrals `∫_{□₀} ρ_n` are bounded in `L²(P)`, hence uniformly integrable, and converge
almost surely to `∫_{□₀} ρ̃`; so `𝔼 ∫_{□₀} ρ̃ = lim ρ̄_n = ρ̄`. Fatou's lemma, the bound (H6) at
every stage and `ρ̄^{±1} ≤ 2` give the moment bound `4 · 4^Υ` of `ρ = ρ̃/ρ̄`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.StructureIV

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem abs_integral_sub_trunc_le [IsFiniteMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ W ω) {C M : ℝ} (hM : 0 < M) (hsq : ∫ ω, W ω ^ 2 ∂P ≤ C) :
    |(∫ ω, W ω ∂P) - ∫ ω, min (W ω) M ∂P| ≤ C / M := by
  have hint : Integrable W P := hW.integrable one_le_two
  have hmin : Integrable (fun ω => min (W ω) M) P := hint.inf (integrable_const M)
  have hsqi : Integrable (fun ω => W ω ^ 2 / M) P := hW.integrable_sq.div_const M
  rw [← integral_sub hint hmin]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_ae (hint.sub hmin).abs hsqi ?_).trans ?_
  · filter_upwards [h0] with ω hω
    change |W ω - min (W ω) M| ≤ W ω ^ 2 / M
    rcases le_total (W ω) M with h | h
    · rw [min_eq_left h, sub_self, abs_zero]
      exact div_nonneg (sq_nonneg _) hM.le
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h), le_div_iff₀ hM, sq]
      exact (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h)).trans
        (mul_le_mul_of_nonneg_right (sub_le_self _ hM.le) hω)
  · rw [integral_div]
    exact div_le_div_of_nonneg_right hsq hM.le

/-- Nonnegative random variables bounded in `L²` which converge almost surely converge in mean. -/
theorem iv_tendsto_integral_of_sq_le [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {C : ℝ}
    (h0 : ∀ n ω, 0 ≤ Y n ω) (hm : ∀ n, MemLp (Y n) 2 P) (hsq : ∀ n, ∫ ω, Y n ω ^ 2 ∂P ≤ C)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) :
    Integrable Z P ∧ Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 (∫ ω, Z ω ∂P)) := by
  have hC : 0 ≤ C := (integral_nonneg fun ω => sq_nonneg (Y 0 ω)).trans (hsq 0)
  have hZm : AEStronglyMeasurable Z P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).aestronglyMeasurable) hlim
  have hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω :=
    hlim.mono fun ω hω => ge_of_tendsto' hω fun n => h0 n ω
  have hF : ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P ≤ ENNReal.ofReal C := by
    have hYm (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (Y n ω ^ 2)) P :=
      ((hm n).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
    have heq : ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P =
        ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Y n ω ^ 2)) atTop ∂P := by
      refine lintegral_congr_ae (hlim.mono fun ω hω => ?_)
      exact (ENNReal.tendsto_ofReal (hω.pow 2)).liminf_eq.symm
    rw [heq]
    refine (lintegral_liminf_le' hYm).trans (liminf_le_of_frequently_le'
      (Frequently.of_forall fun n => ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (hm n).integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hsq n)
  have hZsqi : Integrable (fun ω => Z ω ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hZm.pow 2)
      (Eventually.of_forall fun ω => sq_nonneg _)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF)
  have hZ2 : MemLp Z 2 P := (memLp_two_iff_integrable_sq hZm).mpr hZsqi
  have hZsq : ∫ ω, Z ω ^ 2 ∂P ≤ C := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_integral_eq_lintegral_ofReal hZsqi
      (Eventually.of_forall fun ω => sq_nonneg _)]
    exact hF
  refine ⟨hZ2.integrable one_le_two, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  let M : ℝ := 3 * (C + 1) / ε
  have hM : 0 < M := div_pos (by linarith only [hC]) hε
  have hCM : C / M < ε / 3 := by
    rw [div_lt_iff₀ hM]
    have h : ε / 3 * M = C + 1 := by
      simp only [M]
      field_simp
    linarith only [h]
  have hdct : Tendsto (fun n => ∫ ω, min (Y n ω) M ∂P) atTop (𝓝 (∫ ω, min (Z ω) M ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hm n).aestronglyMeasurable.inf aestronglyMeasurable_const)
      (integrable_const M) (fun n => Eventually.of_forall fun ω => ?_)
      (hlim.mono fun ω hω => hω.min tendsto_const_nhds)
    rw [Real.norm_of_nonneg (le_min (h0 n ω) hM.le)]
    exact min_le_right _ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdct (ε / 3) (div_pos hε three_pos)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := abs_integral_sub_trunc_le (hm n) (Eventually.of_forall (h0 n)) hM (hsq n)
  have h2 := abs_integral_sub_trunc_le hZ2 hZ0 hM hZsq
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  have e1 := abs_le.mp h1
  have e2 := abs_le.mp h2
  have e3 := abs_lt.mp h3
  rw [abs_lt]
  constructor
  · linarith only [e1.1, e2.2, e3.1, hCM]
  · linarith only [e1.2, e2.1, e3.2, hCM]

/-- **The mean of the invariant density** (Section 15): `𝔼 ∫_{□₀} ρ = 1`. -/
theorem iv_lintegral_cell_eq_one [IsProbabilityMeasure P] {ρs : ℕ → Ω → PDE.Vec d → ℝ}
    {ρ : Ω → PDE.Vec d → ℝ} {ρbar C : ℝ} (hρbar : 0 < ρbar)
    (hsc : ∀ n ω, Continuous (ρs n ω)) (hs0 : ∀ n ω x, 0 ≤ ρs n ω x)
    (hρc : ∀ ω, Continuous (ρ ω)) (hρ0 : ∀ ω x, 0 ≤ ρ ω x)
    (hlim : ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun n => ρs n ω)
      (fun x => ρbar * ρ ω x) atTop)
    (hL2 : ∀ n, MemLp (fun ω => ∫ x in triadicCube d 0, ρs n ω x) 2 P)
    (hsq : ∀ n, ∫ ω, (∫ x in triadicCube d 0, ρs n ω x) ^ 2 ∂P ≤ C)
    (hmean : Tendsto (fun n => ∫ ω, (∫ x in triadicCube d 0, ρs n ω x) ∂P) atTop (𝓝 ρbar)) :
    ∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρ ω x)) ∂P = 1 := by
  have hQball : triadicCube d 0 = Metric.ball (0 : PDE.Vec d) (1 / 2) :=
    Foundations.PoincareForms.cube_eq_metric_ball 0 (by rw [pow_zero]; exact one_pos) |>.trans
      (by rw [pow_zero])
  have hcell : ∀ᵐ ω ∂P, Tendsto (fun n => ∫ x in triadicCube d 0, ρs n ω x) atTop
      (𝓝 (ρbar * ∫ x in triadicCube d 0, ρ ω x)) := by
    filter_upwards [hlim] with ω hω
    rw [← integral_const_mul]
    have hf : Continuous fun x => ρbar * ρ ω x := continuous_const.mul (hρc ω)
    have huni : TendstoUniformlyOn (fun n => ρs n ω) (fun x => ρbar * ρ ω x) atTop
        (Metric.closedBall (0 : PDE.Vec d) (1 / 2)) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall _ _)).mp hω.tendstoLocallyUniformlyOn
    have hQm : MeasurableSet (triadicCube d 0) := hQball ▸ Metric.isOpen_ball.measurableSet
    have : IsFiniteMeasure (volume.restrict (triadicCube d 0)) :=
      isFiniteMeasure_restrict.mpr (hQball ▸ measure_ball_lt_top.ne)
    have hQsub : triadicCube d 0 ⊆ Metric.closedBall (0 : PDE.Vec d) (1 / 2) :=
      hQball ▸ Metric.ball_subset_closedBall
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖ρbar * ρ ω x‖ + 1)
      (Eventually.of_forall fun n => (hsc n ω).aestronglyMeasurable) ?_ ?_ ?_
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni 1 one_pos] with n hn
      refine (ae_restrict_iff' hQm).mpr (Eventually.of_forall fun x hx => ?_)
      have h := hn x (hQsub hx)
      rw [dist_comm, dist_eq_norm] at h
      have := norm_le_norm_add_norm_sub' (ρs n ω x) (ρbar * ρ ω x)
      linarith only [h, this]
    · exact (integrableOn_unitCell_of_continuous hf).norm.add (integrable_const 1)
    · refine (ae_restrict_iff' hQm).mpr (Eventually.of_forall fun x hx => ?_)
      exact huni.tendsto_at (hQsub hx)
  obtain ⟨hZ, hZlim⟩ := iv_tendsto_integral_of_sq_le
    (fun n ω => integral_nonneg (hs0 n ω)) hL2 hsq hcell
  have hZmean := tendsto_nhds_unique hZlim hmean
  rw [integral_const_mul] at hZmean
  have hone : ∫ ω, (∫ x in triadicCube d 0, ρ ω x) ∂P = 1 :=
    mul_left_cancel₀ hρbar.ne' (hZmean.trans (mul_one ρbar).symm)
  have hint : Integrable (fun ω => ∫ x in triadicCube d 0, ρ ω x) P := by
    have h := hZ.const_mul ρbar⁻¹
    simp only [inv_mul_cancel_left₀ hρbar.ne'] at h
    exact h
  have hinner (ω : Ω) : ∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρ ω x) =
      ENNReal.ofReal (∫ x in triadicCube d 0, ρ ω x) :=
    (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_unitCell_of_continuous (hρc ω))
      (Eventually.of_forall (hρ0 ω))).symm
  simp only [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω => integral_nonneg (hρ0 ω)), hone, ENNReal.ofReal_one]

/-- The supremum over a set of a continuous random field is measurable. -/
theorem iv_measurable_biSup {f : Ω → PDE.Vec d → ℝ≥0∞} (hc : ∀ ω, Continuous (f ω))
    (hm : ∀ x, Measurable fun ω => f ω x) (Q : Set (PDE.Vec d)) :
    Measurable fun ω => ⨆ x ∈ Q, f ω x := by
  obtain ⟨D, hDQ, hDc, hQD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace Q).exists_countable_dense_subset
  have heq : (fun ω => ⨆ x ∈ Q, f ω x) = fun ω => ⨆ x ∈ D, f ω x := by
    funext ω
    refine le_antisymm (iSup₂_le fun x hx => ?_) (biSup_mono hDQ)
    exact closure_minimal (t := {y | f ω y ≤ ⨆ x ∈ D, f ω x})
      (fun y hy => le_iSup₂ (f := fun x (_ : x ∈ D) => f ω x) y hy)
      (isClosed_le (hc ω) continuous_const) (hQD hx)
  rw [heq]
  exact Measurable.biSup D hDc fun x _ => hm x

private theorem iv_liminf_add_le_liminf (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n => u n + v n) atTop := by
  simp only [liminf_eq_iSup_iInf_of_nat]
  rw [ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ h => biInf_mono fun _ hi => le_trans h hi)
    (fun _ _ h => biInf_mono fun _ hi => le_trans h hi)]
  exact iSup_mono fun n => le_iInf₂ fun i hi => add_le_add (iInf₂_le i hi) (iInf₂_le i hi)

private theorem biSup_le_of_tendsto {Q : Set (PDE.Vec d)} {f : ℕ → PDE.Vec d → ℝ}
    {g : PDE.Vec d → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ Q, ∃ l : ℝ, Tendsto (fun n => f n x) atTop (𝓝 l) ∧ g x ≤ c * l) :
    ⨆ x ∈ Q, ENNReal.ofReal (g x) ≤
      ENNReal.ofReal c * liminf (fun n => ⨆ x ∈ Q, ENNReal.ofReal (f n x)) atTop := by
  refine iSup₂_le fun x hx => ?_
  obtain ⟨l, hl, hgl⟩ := h x hx
  refine (ENNReal.ofReal_le_ofReal hgl).trans ?_
  rw [ENNReal.ofReal_mul hc]
  refine mul_le_mul_right ?_ _
  rw [← (ENNReal.tendsto_ofReal hl).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    le_iSup₂ (f := fun x (_ : x ∈ Q) => ENNReal.ofReal (f n x)) x hx)

/-- **The moment bound of the invariant density** (Section 15): Fatou's lemma, (H6) and
`ρ̄^{±1} ≤ 2` give `𝔼[sup ρ^Υ + sup ρ^{-Υ}] ≤ 4 · 4^Υ`. -/
theorem iv_densityMoment_le {ρs : ℕ → Ω → PDE.Vec d → ℝ} {ρ : Ω → PDE.Vec d → ℝ}
    {ρbar : ℝ} (hlow : 1 / 2 ≤ ρbar) (hhigh : ρbar ≤ 2) (Υ : ℕ)
    (hsc : ∀ n ω, Continuous (ρs n ω)) (hsp : ∀ n ω x, 0 < ρs n ω x)
    (hsm : ∀ n x, Measurable fun ω => ρs n ω x) (hρp : ∀ ω x, 0 < ρ ω x)
    (hlim : ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun n => ρs n ω)
      (fun x => ρbar * ρ ω x) atTop)
    (h6 : ∀ n, densityMoment P (ρs n) Υ ≤ ENNReal.ofReal (4 * 2 ^ Υ)) :
    densityMoment P ρ Υ ≤ ENNReal.ofReal (4 * 4 ^ Υ) := by
  have hρbar : 0 < ρbar := lt_of_lt_of_le (by norm_num) hlow
  let A : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ⨆ x ∈ triadicCube d 0, ENNReal.ofReal (ρs n ω x ^ Υ)
  let B : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ⨆ x ∈ triadicCube d 0, ENNReal.ofReal ((ρs n ω x)⁻¹ ^ Υ)
  have hA (n : ℕ) : Measurable (A n) :=
    iv_measurable_biSup (f := fun ω x => ENNReal.ofReal (ρs n ω x ^ Υ))
      (fun ω => ENNReal.continuous_ofReal.comp ((hsc n ω).pow Υ))
      (fun x => ((hsm n x).pow_const Υ).ennreal_ofReal) _
  have hB (n : ℕ) : Measurable (B n) :=
    iv_measurable_biSup (f := fun ω x => ENNReal.ofReal ((ρs n ω x)⁻¹ ^ Υ))
      (fun ω => ENNReal.continuous_ofReal.comp
        (((hsc n ω).inv₀ fun x => (hsp n ω x).ne').pow Υ))
      (fun x => ((hsm n x).inv.pow_const Υ).ennreal_ofReal) _
  have h2 : (0 : ℝ) ≤ 2 ^ Υ := by positivity
  have hpt : ∀ᵐ ω ∂P,
      (⨆ x ∈ triadicCube d 0, ENNReal.ofReal (ρ ω x ^ Υ)) +
          (⨆ x ∈ triadicCube d 0, ENNReal.ofReal ((ρ ω x)⁻¹ ^ Υ)) ≤
        ENNReal.ofReal (2 ^ Υ) * liminf (fun n => A n ω + B n ω) atTop := by
    filter_upwards [hlim] with ω hω
    have hx (x : PDE.Vec d) : Tendsto (fun n => ρs n ω x) atTop (𝓝 (ρbar * ρ ω x)) :=
      hω.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
    have h1 : (⨆ x ∈ triadicCube d 0, ENNReal.ofReal (ρ ω x ^ Υ)) ≤
        ENNReal.ofReal (2 ^ Υ) * liminf (fun n => A n ω) atTop := by
      refine biSup_le_of_tendsto (f := fun n x => ρs n ω x ^ Υ) h2 fun x _ =>
        ⟨_, (hx x).pow Υ, ?_⟩
      rw [← mul_pow]
      refine pow_le_pow_left₀ (hρp ω x).le ?_ Υ
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (hρp ω x).le (by linarith only [hlow])
    have h3 : (⨆ x ∈ triadicCube d 0, ENNReal.ofReal ((ρ ω x)⁻¹ ^ Υ)) ≤
        ENNReal.ofReal (2 ^ Υ) * liminf (fun n => B n ω) atTop := by
      have hne (x : PDE.Vec d) : ρbar * ρ ω x ≠ 0 := (mul_pos hρbar (hρp ω x)).ne'
      refine biSup_le_of_tendsto (f := fun n x => (ρs n ω x)⁻¹ ^ Υ) h2 fun x _ =>
        ⟨_, ((hx x).inv₀ (hne x)).pow Υ, ?_⟩
      rw [← mul_pow]
      refine pow_le_pow_left₀ (inv_nonneg.mpr (hρp ω x).le) ?_ Υ
      have h : 2 * (ρbar * ρ ω x)⁻¹ = (2 / ρbar) * (ρ ω x)⁻¹ := by
        rw [mul_inv, div_eq_mul_inv, mul_assoc]
      rw [h]
      exact le_mul_of_one_le_left (inv_nonneg.mpr (hρp ω x).le)
        ((one_le_div hρbar).mpr hhigh)
    have hadd : liminf (fun n => A n ω) atTop + liminf (fun n => B n ω) atTop ≤
        liminf (fun n => A n ω + B n ω) atTop :=
      iv_liminf_add_le_liminf (fun n => A n ω) (fun n => B n ω)
    refine (add_le_add h1 h3).trans ?_
    rw [← mul_add]
    exact mul_le_mul_right hadd _
  have hF : ∫⁻ ω, liminf (fun n => A n ω + B n ω) atTop ∂P ≤ ENNReal.ofReal (4 * 2 ^ Υ) :=
    (lintegral_liminf_le fun n => (hA n).add (hB n)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall h6))
  unfold densityMoment
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hF _).trans_eq ?_
  rw [← ENNReal.ofReal_mul h2]
  congr 1
  have h4 : (4 : ℝ) ^ Υ = 2 ^ Υ * 2 ^ Υ := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  ring

end IsotropicDrift.Construction.StructureIV

end
