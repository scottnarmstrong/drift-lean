/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.FixedObstacle.BallBorel
import IsotropicDrift.Proofs.FixedObstacle.BorelProjection
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Borel tests for a finite list of higher balls
-/

public section

open PDE Set MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι : Type*}

/-- The exposed sphere equations for a tuple of parent indices. -/
@[expose] def exposedConstraints (u : ι → LBall d) (J : Finset ι) (p : Vec d) : Prop :=
  (∀ i, (u i).radius ≤ vecEuclideanNorm (p - (u i).center)) ∧
    ∀ i ∈ J, vecEuclideanNorm (p - (u i).center) = (u i).radius

private theorem continuous_center_dist {X : Type*} [TopologicalSpace X]
    {p z : X → Vec d} (hp : Continuous p) (hz : Continuous z) :
    Continuous (fun x => vecEuclideanNorm (p x - z x)) :=
  PDE.continuous_vecEuclideanNorm.comp (hp.sub hz)

private theorem isClosed_exposedConstraints {X : Type*} [TopologicalSpace X]
    {u : X → ι → LBall d} (hu : ∀ i, Continuous (fun x => u x i))
    {p : X → Vec d} (hp : Continuous p) (J : Finset ι) :
    IsClosed {x | exposedConstraints (u x) J (p x)} := by
  have hr (i : ι) := continuous_ball_radius.comp (hu i)
  have hd (i : ι) := continuous_center_dist hp (continuous_ball_center.comp (hu i))
  have hout : IsClosed (⋂ i, {x : X | (u x i).radius ≤ vecEuclideanNorm (p x - (u x i).center)}) :=
    isClosed_iInter fun i => isClosed_le (hr i) (hd i)
  have hpar : IsClosed (⋂ i ∈ J, {x : X | vecEuclideanNorm (p x - (u x i).center) = (u x i).radius}) :=
    isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (hd i) (hr i)
  convert hout.inter hpar using 1
  ext x
  simp only [exposedConstraints, mem_iInter, mem_inter_iff, mem_ofPred_eq]

section Tests

variable [Finite ι]

theorem measurableSet_close_exposed (J : Finset ι) (κ : ℝ) :
    MeasurableSet {x : LBall d × (ι → LBall d) |
      ∃ p : Vec d, exposedConstraints x.2 J p ∧ vecEuclideanNorm (p - x.1.center) < κ * x.1.radius} := by
  let X := LBall d × (ι → LBall d)
  have hC : IsClosed {x : X × Vec d | exposedConstraints x.1.2 J x.2} :=
    isClosed_exposedConstraints (fun i => (continuous_apply i).comp (continuous_snd.comp continuous_fst))
      continuous_snd J
  have hO : IsOpen {x : X × Vec d | vecEuclideanNorm (x.2 - x.1.1.center) < κ * x.1.1.radius} :=
    isOpen_lt
      (continuous_center_dist continuous_snd (continuous_ball_center.comp (continuous_fst.comp continuous_fst)))
      (continuous_const.mul (continuous_ball_radius.comp (continuous_fst.comp continuous_fst)))
  exact measurableSet_exists_closed_open hC hO

theorem measurableSet_close_higher :
    MeasurableSet {x : LBall d × (ι → LBall d) |
      ∃ i, ∃ p : Vec d, p ∈ (x.2 i).ball ∧ vecEuclideanNorm (x.1.center - p) < 6 * x.1.radius} := by
  have HC (i : ι) :
      MeasurableSet {x : LBall d × (ι → LBall d) |
        ∃ p : Vec d, p ∈ (x.2 i).ball ∧ vecEuclideanNorm (x.1.center - p) < 6 * x.1.radius} := by
    have H₁ : IsOpen {y : (LBall d × (ι → LBall d)) × Vec d |
        y.2 ∈ (y.1.2 i).ball} :=
      isOpen_lt
        (continuous_center_dist continuous_snd
          (continuous_ball_center.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))))
        (continuous_ball_radius.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))
    have H₂ : IsOpen {y : (LBall d × (ι → LBall d)) × Vec d |
        vecEuclideanNorm (y.1.1.center - y.2) < 6 * y.1.1.radius} :=
      isOpen_lt
        (continuous_center_dist (continuous_ball_center.comp (continuous_fst.comp continuous_fst)) continuous_snd)
        (continuous_const.mul (continuous_ball_radius.comp (continuous_fst.comp continuous_fst)))
    have h := measurableSet_exists_closed_open isClosed_univ (H₁.inter H₂)
    simpa only [mem_univ, true_and, mem_inter_iff, mem_ofPred_eq] using h
  convert MeasurableSet.iUnion HC using 1
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]

abbrev FiniteInsertionInput (d : ℕ) (ι : Type*) := LBall d × (ι → LBall d)

theorem measurableSet_unique_nearest_exposed (J : Finset ι) :
    MeasurableSet {x : FiniteInsertionInput d ι × Vec d |
      exposedConstraints x.1.2 J x.2 ∧
        ∀ q, exposedConstraints x.1.2 J q → q ≠ x.2 →
          vecEuclideanNorm (x.2 - x.1.1.center) < vecEuclideanNorm (q - x.1.1.center)} := by
  let X := FiniteInsertionInput d ι × Vec d
  have hstr : IsClosed {x : X | exposedConstraints x.1.2 J x.2} :=
    isClosed_exposedConstraints
      (fun i => (continuous_apply i).comp (continuous_snd.comp continuous_fst)) continuous_snd J
  have htest : IsClosed {x : X × Vec d | exposedConstraints x.1.1.2 J x.2} :=
    isClosed_exposedConstraints (fun i => (continuous_apply i).comp
      (continuous_snd.comp (continuous_fst.comp continuous_fst))) continuous_snd J
  have hc : Continuous (fun x : X × Vec d => x.1.1.1.center) :=
    continuous_ball_center.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
  have hle : IsClosed {x : X × Vec d |
      vecEuclideanNorm (x.2 - x.1.1.1.center) ≤ vecEuclideanNorm (x.1.2 - x.1.1.1.center)} :=
    isClosed_le (continuous_center_dist continuous_snd hc)
      (continuous_center_dist (continuous_snd.comp continuous_fst) hc)
  have hne : IsOpen {x : X × Vec d | x.2 ≠ x.1.2} :=
    isOpen_ne_fun continuous_snd (continuous_snd.comp continuous_fst)
  have hbad := measurableSet_exists_closed_open (htest.inter hle) hne
  refine MeasurableSet.congr (hstr.measurableSet.inter hbad.compl) ?_
  ext x
  change (exposedConstraints x.1.2 J x.2 ∧
    ¬ (∃ q, (exposedConstraints x.1.2 J q ∧
      vecEuclideanNorm (q - x.1.1.center) ≤ vecEuclideanNorm (x.2 - x.1.1.center)) ∧ q ≠ x.2)) ↔
    (exposedConstraints x.1.2 J x.2 ∧
      ∀ q, exposedConstraints x.1.2 J q → q ≠ x.2 →
        vecEuclideanNorm (x.2 - x.1.1.center) < vecEuclideanNorm (q - x.1.1.center))
  refine and_congr_right fun _ => ?_
  constructor
  · intro h q hq hne
    exact lt_of_not_ge (fun hle => h ⟨q, ⟨hq, hle⟩, hne⟩)
  · rintro h ⟨q, ⟨hq, hle⟩, hn⟩
    exact (h q hq hn).not_ge hle

end Tests

end IsotropicDrift.Construction
