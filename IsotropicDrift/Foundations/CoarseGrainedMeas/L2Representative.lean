/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.L2Spaces
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # Jointly measurable representatives of scalar L²-valued maps -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)}

local instance repOneLeTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
local instance repTwoNeTop : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
noncomputable section

local instance repScalarMeasurableSpace : MeasurableSpace (ScalarL2 U) := borel _
local instance repScalarBorelSpace : BorelSpace (ScalarL2 U) := ⟨rfl⟩

/-- A Borel parameterization of scalar L² classes admits a jointly measurable
representative, agreeing with the given class for every parameter separately. -/
theorem exists_jointlyMeasurable_scalarL2 {Ω : Type*} [MeasurableSpace Ω]
    {s : Ω → ScalarL2 U} (hs : @Measurable Ω (ScalarL2 U) _ (borel _) s) :
    ∃ f : Ω × PDE.Vec d → ℝ, Measurable f ∧
      ∀ ω, (fun x => f (ω, x)) =ᵐ[volume.restrict U] (s ω : PDE.Vec d → ℝ) := by
  classical
  let e := TopologicalSpace.denseSeq (ScalarL2 U)
  have he := TopologicalSpace.denseRange_denseSeq (ScalarL2 U)
  let r (n : ℕ) : ℝ := (1 / 2) ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hex (n : ℕ) (ω : Ω) : ∃ k, dist (s ω) (e k) < r n :=
    Metric.denseRange_iff.mp he (s ω) (r n) (hr n)
  let a (n : ℕ) (ω : Ω) := e (Nat.find (hex n ω))
  let F (n : ℕ) (z : Ω × PDE.Vec d) := (a n z.1 : PDE.Vec d → ℝ) z.2
  have hF (n : ℕ) : Measurable (F n) :=
    Measurable.find (fun k => (Lp.stronglyMeasurable (e k)).measurable.comp measurable_snd)
      (fun k => measurableSet_lt ((hs.comp measurable_fst).dist measurable_const)
        measurable_const) (fun z => hex n z.1)
  refine ⟨fun z => limsup (fun n => F n z) atTop, Measurable.limsup hF, fun ω => ?_⟩
  have hd (n : ℕ) : dist (s ω) (a n ω) < r n := Nat.find_spec (hex n ω)
  have hmono : Antitone r := pow_right_anti₀ (by norm_num) (by norm_num)
  have hsum : (∑' n, ENNReal.ofReal (2 * r n)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by norm_num) (hr n).le)
      ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left 2)]
    exact ENNReal.ofReal_ne_top
  have hpoint := Lp.ae_tendsto_of_cauchy_eLpNorm
    (μ := volume.restrict U) (p := 2) (f := fun n => (a n ω : PDE.Vec d → ℝ))
    (fun n => (Lp.stronglyMeasurable (a n ω)).aestronglyMeasurable) (by norm_num) hsum
    (fun N n m hn hm => by
      rw [← Lp.edist_def, edist_lt_ofReal]
      have htri := dist_triangle (a n ω) (s ω) (a m ω)
      rw [dist_comm (a n ω) (s ω)] at htri
      linarith only [htri, hd n, hd m, hmono hn, hmono hm])
  have ht : Tendsto (fun n => a n ω) atTop (𝓝 (s ω)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hzero : Tendsto r atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hzero
    rw [dist_comm]
    exact (hd n).le
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hpoint, hsub] with x h₁ h₂
  obtain ⟨l, hl⟩ := h₁
  have heq : l = (s ω : PDE.Vec d → ℝ) x :=
    tendsto_nhds_unique (hl.comp hns.tendsto_atTop) h₂
  exact hl.limsup_eq.trans heq

end

end IsotropicDrift.Foundations
