/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import IsotropicDrift.Proofs.Clearing.MeasurableMoments
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.Sequences

/-! # Measurability of parameterized energy classes -/

public section

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace IsotropicDrift.Construction

/-- A jointly measurable function with square-integrable sections gives a
Borel map into the separable Hilbert-space quotient. -/
theorem measurable_L2_of_joint {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace.SeparableSpace H]
    (μ : Measure Y) [SFinite μ] [IsSeparable μ]
    {F : X × Y → H} (hF : Measurable F) (hLp : ∀ x, MemLp (fun y => F (x, y)) 2 μ) :
    Measurable[inferInstance, borel (Lp H 2 μ)] (fun x => (hLp x).toLp (fun y => F (x, y))) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let L := Lp H 2 μ
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let G (x : X) : L := (hLp x).toLp (fun y => F (x, y))
  change Measurable G
  have hDense := exists_dense_seq L
  obtain ⟨V, hV⟩ := hDense
  refine measurable_of_dense_moving_moments (G := G) (v := fun i _ => V i)
    (fun _ => measurable_const) (fun i => ?_) (fun x => hV (G x))
  have hVi := (Lp.aestronglyMeasurable (V i)).aemeasurable
  let v : Y → H := hVi.mk (V i)
  have he (x : X) : ⟪G x, V i⟫_ℝ = ∫ y, ⟪F (x, y), v y⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hLp x).coeFn_toLp, hVi.ae_eq_mk] with y hy hy'
    rw [hy, hy']
  have hm : Measurable (fun a : X × Y => ⟪F a, v a.2⟫_ℝ) :=
    hF.inner (hVi.measurable_mk.comp measurable_snd)
  simpa only [he] using hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The integrals over fixed measurable sets of finite measure generate the
Borel structure of the real scalar energy class. -/
theorem measurable_L2_of_setIntegrals {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [IsSeparable μ] {G : X → Lp ℝ 2 μ}
    (hRead : ∀ s : Set Y, MeasurableSet s → μ s < ∞ → Measurable fun x => ∫ y in s, G x y ∂μ) :
    Measurable[inferInstance, borel (Lp ℝ 2 μ)] G := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let L := Lp ℝ 2 μ
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let P (v : L) : Prop := Measurable fun x => ⟪G x, v⟫_ℝ
  have hSimple (v : Lp.simpleFunc ℝ 2 μ) : P v := by
    refine Lp.simpleFunc.induction (by norm_num) (by norm_num) ?_ ?_ v
    · intro c s hs hμ
      change Measurable fun x => ⟪G x, (↑(Lp.simpleFunc.indicatorConst 2 hs hμ.ne c) : L)⟫_ℝ
      simp only [Lp.simpleFunc.coe_indicatorConst]
      have he (x : X) : ⟪G x, indicatorConstLp 2 hs hμ.ne c⟫_ℝ =
          c * ∫ y in s, G x y ∂μ := by
        rw [real_inner_comm, L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ]
        exact real_inner_comm _ _
      simpa only [he] using (hRead s hs hμ).const_mul c
    · intro f g hf hg _ hF hG
      change Measurable fun x => ⟪G x,
        hf.toLp f + hg.toLp g⟫_ℝ
      simp only [inner_add_right]
      exact hF.add hG
  have hAll (v : L) : P v := by
    have hv := Lp.simpleFunc.denseRange (E := ℝ) (p := 2) (μ := μ) (by norm_num) v
    obtain ⟨a, ha, hl⟩ := mem_closure_iff_seq_limit.mp hv
    choose b hb using ha
    apply measurable_of_tendsto_metrizable (f := fun n x => ⟪G x, (↑(b n) : L)⟫_ℝ)
      (fun n => hSimple (b n))
    rw [tendsto_pi_nhds]
    intro x
    have hc : Continuous (fun w : L => ⟪G x, w⟫_ℝ) := continuous_const.inner continuous_id
    exact (hc.tendsto v).comp (hl.congr (fun n => (hb n).symm))
  obtain ⟨v, hv⟩ := exists_dense_seq L
  exact measurable_of_dense_moving_moments (v := fun n _ => v n) (fun _ => measurable_const)
    (fun n => hAll (v n)) (fun x => hv (G x))

end IsotropicDrift.Construction
