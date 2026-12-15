/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.CoarseGrainedMeas.Reconstruction
import IsotropicDrift.Foundations.DriftLimit.CubeNorm

/-!
# Measurability of the `L̲^{2d}` norm of an increment of the drifts on a cube

For `m ≤ m'` and a cube `Q ⊆ U` in an open bounded `U`, the norm
`‖b_{m'} - b_m‖_{L̲^{2d}(Q)}` is `F_{m'}(U)`-measurable on the realization space. Adapted from
`measurable_local_drift_norms` in `Proofs/StageZero/EventMeasurable.lean` (private there):
the local averages recover the field, which is then jointly measurable.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations Foundations.PoincareForms

variable {d : ℕ}

theorem measurableSet_increment_avg (hd : 0 < d) {Lam : ℝ} {m m' : ℕ} (hmm : m ≤ m')
    {U : Set (PDE.Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {x : PDE.Vec d} {r : ℝ} (hsub : cube x r ⊆ U) (t : ℝ≥0∞) :
    MeasurableSet[realSigmaOn Lam m' U]
      {ω : RealSpace d Lam | avgLpNorm (2 * d : ℕ) (cube x r)
        (fun y => PDE.vecEuclideanNorm (ω.1.b m' y - ω.1.b m y)) ≤ t} := by
  classical
  let Ω := RealSpace d Lam
  let _ : MeasurableSpace Ω := realSigmaOn Lam m' U
  let g (ω : Ω) (y : PDE.Vec d) : PDE.Vec d := ω.1.b m' y - ω.1.b m y
  let datum (k : ℕ) (i : Fin d) (ω : Ω) (E : BoundedBorel U) := ∫ y in E.1, ω.1.b k y i
  have hdata (k : ℕ) (hk : k ≤ m') (i : Fin d) (E : BoundedBorel U) :
      Measurable (fun ω : Ω => datum k i ω E) := by
    let ξ := fun (ω : Ω) (E : BoundedBorel U) =>
      ((restrictField U ω.1.a ω.1.b E).1, fun k : Fin (m' + 1) =>
        (restrictField U ω.1.a ω.1.b E).2 k)
    have hξ : Measurable ξ := by
      change Measurable[realSigmaOn Lam m' U] ξ
      rw [show realSigmaOn Lam m' U = MeasurableSpace.comap ξ inferInstance from
        MeasurableSpace.comap_comp]
      exact comap_measurable ξ
    exact (measurable_pi_apply i).comp
      ((measurable_pi_apply (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (m' + 1))).comp
        (measurable_snd.comp ((measurable_pi_apply E).comp hξ)))
  let dd (i : Fin d) (ω : Ω) : BoundedBorel U → ℝ := fun E => datum m' i ω E - datum m i ω E
  have hdd (i : Fin d) : Measurable (dd i) :=
    Measurable.of_eval fun E => (hdata m' le_rfl i E).sub (hdata m hmm i E)
  let f (ω : Ω) (y : PDE.Vec d) : PDE.Vec d :=
    fun i => recoverScalar hU.measurableSet (dd i ω) y
  have hf : Measurable (Function.uncurry f) :=
    Measurable.of_eval fun i => (measurable_recoverScalar hU.measurableSet).comp
      (((hdd i).comp measurable_fst).prodMk measurable_snd)
  have hint (ω : Ω) (k : ℕ) (i : Fin d) : IntegrableOn (fun y => ω.1.b k y i) U := by
    have hK := hUb.isCompact_closure
    have hLp := ω.2.2.2 k (closure U) hK i
    have : IsFiniteMeasure (volume.restrict (closure U)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact IntegrableOn.mono_set (hLp.integrable (DriftLimit.exponent_one_le hd)) subset_closure
  have hdd_eq (ω : Ω) (i : Fin d) :
      dd i ω = fun E => ∫ y in E.1, g ω y i := by
    funext E
    have h1 : IntegrableOn (fun y => ω.1.b m' y i) E.1 := (hint ω m' i).mono_set E.2.2.2
    have h2 : IntegrableOn (fun y => ω.1.b m y i) E.1 := (hint ω m i).mono_set E.2.2.2
    exact (integral_sub h1 h2).symm
  have heq (ω : Ω) : f ω =ᵐ[volume.restrict U] g ω := by
    suffices h : ∀ i : Fin d, (fun y => f ω y i) =ᵐ[volume.restrict U] (fun y => g ω y i) by
      exact (ae_all_iff.mpr h).mono (fun _ hx => funext hx)
    intro i
    have := recoverScalar_integrals_ae hU
      (f := fun y => g ω y i) ((hint ω m' i).sub (hint ω m i))
    simpa only [f, hdd_eq] using this
  have hv : Measurable (fun z : Ω × PDE.Vec d => PDE.vecEuclideanNorm (f z.1 z.2)) :=
    PDE.continuous_vecEuclideanNorm.measurable.comp hf
  have hG : Measurable (fun ω : Ω => avgLpNorm (2 * d : ℕ) (cube x r)
      (fun y => PDE.vecEuclideanNorm (f ω y))) :=
    DriftLimit.measurable_avgLpNorm_sections
      (v := fun ω y => PDE.vecEuclideanNorm (f ω y)) hv hd _
  have hsubG (ω : Ω) : avgLpNorm (2 * d : ℕ) (cube x r)
      (fun y => PDE.vecEuclideanNorm (f ω y)) =
      avgLpNorm (2 * d : ℕ) (cube x r) (fun y => PDE.vecEuclideanNorm (g ω y)) := by
    refine eLpNorm_congr_ae ?_
    exact ((heq ω).filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))).mono
      (fun _ hx => congrArg PDE.vecEuclideanNorm hx) |>.filter_mono
        (Measure.ae_smul_measure_le _)
  have he : {ω : Ω | avgLpNorm (2 * d : ℕ) (cube x r)
      (fun y => PDE.vecEuclideanNorm (g ω y)) ≤ t} =
      {ω : Ω | avgLpNorm (2 * d : ℕ) (cube x r)
        (fun y => PDE.vecEuclideanNorm (f ω y)) ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq, hsubG ω]
  change MeasurableSet {ω : Ω | avgLpNorm (2 * d : ℕ) (cube x r)
      (fun y => PDE.vecEuclideanNorm (g ω y)) ≤ t}
  rw [he]
  exact measurableSet_le hG measurable_const

end IsotropicDrift.Construction

end
