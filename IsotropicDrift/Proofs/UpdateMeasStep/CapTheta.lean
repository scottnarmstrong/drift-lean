/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Proofs.UpdateMeasStep.RandomEvents
import IsotropicDrift.Proofs.UpdateSolve.TrialSolve
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The cap test `ϑ_z` is a measurable random variable (Section 11)

`ϑ_z = 1` iff `‖φ*_z‖_{L^∞(B_{2S}(z))} + S‖1_{V_ext} q*_z‖_{L̲^{2d}(B_{4S}(z))} +
S‖f_ν‖_{L̲^{2d}(B_{6S}(z))} ≤ C_cap L^{1/n_sub} ε_n L^{-5/4}`.  The three terms are functionals
of the measurable random fields `φ*_z`, `∇φ*_z`, `f_ν` over fixed balls (with the random cut-off
to `V_ext`, a random set with measurable graph), hence measurable in the parameter; so is the
indicator of the inequality.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (n : ℕ)
  {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- Euclidean balls are nested. -/
theorem eBall_subset_eBall {x : PDE.Vec d} {r s : ℝ} (h : r ≤ s) : eBall x r ⊆ eBall x s :=
  fun _ hy => lt_of_lt_of_le hy h

/-- The cut-off `vecIndicator` is the indicator of the set. -/
theorem vecIndicator_eq_indicator (D : Set (PDE.Vec d)) (F : PDE.Vec d → PDE.Vec d) :
    vecIndicator D F = D.indicator F := by
  classical
  funext x
  by_cases hx : x ∈ D <;> simp [vecIndicator, hx]

/-- **The cap test of a trial is a measurable random variable.** -/
theorem measurable_capTheta {ν : ℕ} (z : Fin d → ℤ)
    (hphi : HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω => (dt ω).phi ν z))
    (hdphi : HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω => (dt ω).dphi ν z))
    (hf : MeasVecField (fun ω x => (dt ω).f ν x))
    (hA : MeasMatField (fun ω x => trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x))
    (hVext : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Vext p (st q.1).labels}) :
    Measurable (fun ω => capTheta p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z) := by
  classical
  set S := substepScale p n (ν + 1) with hS
  have hSpos : 0 < S := substepScale_pos p n (ν + 1)
  set B := eBall (latticePoint z) (6 * S) with hB
  have hopen : ∀ c : ℝ, 0 < c → IsOpen (eBall (latticePoint z) (c * S)) := fun c hc =>
    IsotropicDrift.Foundations.HarnackCore.isOpen_eBall _ (by positivity)
  have h2B : eBall (latticePoint z) (2 * S) ⊆ B := eBall_subset_eBall (by linarith only [hSpos])
  have h4B : eBall (latticePoint z) (4 * S) ⊆ B := eBall_subset_eBall (by linarith only [hSpos])
  -- the three terms
  have T1 : Measurable fun ω => eLpNorm ((dt ω).phi ν z) ⊤
      (volume.restrict (eBall (latticePoint z) (2 * S))) :=
    measurable_eLpNorm_fixed_on h2B (hopen 2 (by norm_num)).measurableSet hphi ⊤
  have hfv : HasMeasVersion (volume.restrict B) (fun ω x => (dt ω).f ν x) :=
    hf.hasMeasVersion.restrict B
  have hq : HasMeasVersion (volume.restrict B) (fun ω x =>
      (dt ω).f ν x + matTVec (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x) ((dt ω).dphi ν z x)) :=
    hfv.add ((hA.transpose.hasMeasVersion.restrict B).matVecMul hdphi)
  have hqi : HasMeasVersion (volume.restrict B) (fun ω => vecIndicator (Vext p (st ω).labels)
      (fun x => (dt ω).f ν x +
        matTVec (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x) ((dt ω).dphi ν z x))) := by
    simp only [vecIndicator_eq_indicator]
    exact hq.indicator hVext
  have T2 : Measurable fun ω => vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * S))
      (vecIndicator (Vext p (st ω).labels) (fun x => (dt ω).f ν x +
        matTVec (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x) ((dt ω).dphi ν z x))) :=
    measurable_avgLpNorm_random_on (A := fun _ => eBall (latticePoint z) (4 * S))
      (measurable_snd (hopen 4 (by norm_num)).measurableSet) (fun _ => h4B) hqi.vecEuclideanNorm
      (ENNReal.natCast_ne_top _)
  have T3 : Measurable fun ω => vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (6 * S))
      ((dt ω).f ν) :=
    measurable_avgLpNorm_random_on (A := fun _ => B)
      (measurable_snd (hopen 6 (by norm_num)).measurableSet) (fun _ => subset_rfl)
      hfv.vecEuclideanNorm (ENNReal.natCast_ne_top _)
  have hle : MeasurableSet {ω | eLpNorm ((dt ω).phi ν z) ⊤
        (volume.restrict (eBall (latticePoint z) (2 * S))) +
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * S))
        (vecIndicator (Vext p (st ω).labels) (fun x => (dt ω).f ν x +
          matTVec (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x) ((dt ω).dphi ν z x))) +
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (6 * S))
        ((dt ω).f ν) ≤ ENNReal.ofReal (capThreshold p n)} :=
    measurableSet_le ((T1.add (T2.const_mul _)).add (T3.const_mul _)) measurable_const
  have heq : (fun ω => capTheta p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z) =
      {ω | eLpNorm ((dt ω).phi ν z) ⊤
        (volume.restrict (eBall (latticePoint z) (2 * S))) +
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * S))
        (vecIndicator (Vext p (st ω).labels) (fun x => (dt ω).f ν x +
          matTVec (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x) ((dt ω).dphi ν z x))) +
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (6 * S))
        ((dt ω).f ν) ≤ ENNReal.ofReal (capThreshold p n)}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    unfold capTheta
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    congr
  rw [heq]
  exact measurable_const.indicator hle

end IsotropicDrift.Proofs.UpdateMeasStep

end
