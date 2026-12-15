/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
import IsotropicDrift.Foundations.DriftLimit.IncrementBounds
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! # The environment on the realization space (Section 6, Section 10) -/

public section

open PDE Filter Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open DriftLimit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Lam η α : ℝ} {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d}

private theorem ae_increment_memLp (hd : 0 < d) (hη : 0 ≤ η)
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P 1 η α a bs) :
    ∀ᵐ ω ∂P, ∀ l k : ℕ, l ≤ k → MemLp (increment bs l ω) (2 * d : ℕ)
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ k))) := by
  refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun k => ?_
  by_cases hlk : l ≤ k
  · have hp : (0 : ℝ) < 2 * (d : ℝ) := by exact mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
    have htail := moment_increment_le_of_le hd henv hscale (mul_nonneg hη zero_le_one)
      (p := 2 * (d : ℝ)) le_rfl 0 hlk
    have hfinite := (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hp)).mp
      (htail.trans_lt ENNReal.ofReal_lt_top)
    have hnorm := measurable_driftCubeNorm hd (measurable_increment henv.2 l) 0 k
    have hae := ae_lt_top (hnorm.pow_const (2 * (d : ℝ))) hfinite.ne
    refine hae.mono fun ω hω _ => ?_
    let Q := cube (0 : Vec d) ((3 : ℝ) ^ k)
    have hz : latticePoint (0 : Fin d → ℤ) = (0 : Vec d) := by
      funext i
      exact Int.cast_zero
    have hω' : driftCubeNorm 0 k (increment bs l ω) < ⊤ :=
      (ENNReal.rpow_lt_top_iff_of_pos hp).mp hω
    have hm : AEStronglyMeasurable (increment bs l ω) (volume.restrict Q) :=
      ((measurable_increment henv.2 l).comp measurable_prodMk_left).aestronglyMeasurable
    refine (eLpNorm_vec_le hm).trans_lt ?_
    change eLpNorm _ _ (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ k))) < ⊤
    rw [restrict_eLpNorm_cube_eq hd 0 (by positivity)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by simpa only [driftCubeNorm, hz] using hω')
  · exact Eventually.of_forall fun _ h => (hlk h).elim

/-- Under the random-environment hypotheses, every truncation is locally in
`L^{2d}` and the realized coefficient is admissible almost surely. -/
theorem ae_realize_mem_of_pos (hd : 0 < d) (hη : 0 ≤ η)
    (henv : IsRandomEnvironment a bs) (hEll : Ellipticity P 1 Lam a)
    (hscale : ScaleDecomposition P 1 η α a bs) :
    ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω) := by
  filter_upwards [hEll, ae_increment_memLp hd hη henv hscale] with ω he hi
  have ha : AEStronglyMeasurable (a ω) volume := by
    have ha' : Measurable fun x : Vec d => fun i j : Fin d => a ω x i j :=
      Measurable.of_eval fun i => Measurable.of_eval fun j =>
        ((henv.1.eval_matrix (i := i) (j := j)).comp measurable_prodMk_left)
    have hc : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Mat d) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    exact hc.comp_aestronglyMeasurable ha'.aestronglyMeasurable
  refine ⟨ha, he.mono (fun _ hx ξ => ⟨by simpa only [one_mul, realize] using (hx ξ).1, (hx ξ).2⟩),
    fun m K hK i => ?_⟩
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 0
  obtain ⟨k, hk, hrk⟩ : ∃ k : ℕ, m ≤ k ∧ 2 * r ≤ (3 : ℝ) ^ k := by
    have hp : Tendsto (fun k : ℕ => (3 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hpow := hp.eventually_ge_atTop (2 * r)
    exact ((eventually_ge_atTop m).and hpow).exists
  have hsub : K ⊆ cube (0 : Vec d) ((3 : ℝ) ^ k) := by
    rw [Foundations.PoincareForms.cube_eq_metric_ball _ (by positivity)]
    refine hKr.trans (Metric.ball_subset_ball ?_)
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact hrk
  have hLp : MemLp (bs m ω) (2 * d : ℕ)
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ k))) := by
    clear hsub hKr hrk hr
    induction m with
    | zero => exact hi 0 k (Nat.zero_le _)
    | succ m ih =>
      have h := (ih (Nat.le_of_succ_le hk)).add (hi (m + 1) k hk)
      change MemLp (bs m ω + (bs (m + 1) ω - bs m ω)) _ _ at h
      simpa only [add_sub_cancel] using h
  have hLp' := hLp.mono_measure (Measure.restrict_mono_set _ hsub)
  refine hLp'.of_le ((continuous_apply i).comp_aestronglyMeasurable hLp'.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => norm_le_pi_norm (bs m ω x) i

/-- A local event on realizations has a representative in the environmental
sigma field. Its pullback agrees almost surely with the event on the original space. -/
theorem exists_fieldSigma_event_ae_eq {P : Measure Ω} {m : ℕ} {U : Set (Vec d)}
    {E : Realization d → Prop} (hReal : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    (hE : MeasurableSet[realSigmaOn Lam m U] {ω : RealSpace d Lam | E ω.1}) :
    ∃ B : Set Ω, MeasurableSet[fieldSigma a bs m U] B ∧
      B =ᵐ[P] {ω | E (realize a bs ω)} := by
  obtain ⟨A, hA, hpre⟩ := MeasurableSpace.measurableSet_comap.mp hE
  refine ⟨realize a bs ⁻¹' A, ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    exact MeasurableSpace.measurableSet_comap.mpr ⟨S, hS, rfl⟩
  · filter_upwards [hReal] with ω hω
    exact congrArg (fun T : Set (RealSpace d Lam) => T ⟨realize a bs ω, hω⟩) hpre

end IsotropicDrift.Construction
