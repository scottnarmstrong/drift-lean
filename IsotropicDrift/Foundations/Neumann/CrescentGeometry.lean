/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.AnnulusGeometry
public import PDEFoundation.Analysis.Newtonian.Representation.Calculus

/-!
# Geometry of normalized crescents

The parent inequalities of Section 4 of an earlier version, are
(Tx)ᵢ + βᵢ |x|² > 0. The row index set records the parents in the chosen
orthonormal frame. Both radial faces are included in the defining family.
-/

@[expose] public section

open PDE Set Metric Filter Topology

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

/-- The inner and outer radial inequalities and one slot for each possible
parent row. Inactive parent slots impose no constraint. -/
noncomputable def crescentWall (J : Finset (Fin d))
    (a : (Vec d →L[ℝ] Vec d) × Vec d) : Bool ⊕ Fin d → Vec d → ℝ
  | .inl false => fun x => vecNormSq x - 1
  | .inl true => fun x => 4 - vecNormSq x
  | .inr i => if i ∈ J then fun x => a.1 x i + a.2 i * vecNormSq x else fun _ => 1

/-- The open crescent on the unit shell, written in the orthonormal frame
of the parent normals. -/
def unitCrescent (J : Finset (Fin d)) (T : Vec d →L[ℝ] Vec d) (β : Vec d) : Set (Vec d) :=
  {x | ∀ i, 0 < crescentWall J (T, β) i x}

/-- Unfold the physical and radial walls of a unit crescent. -/
theorem mem_unitCrescent {J : Finset (Fin d)} {T : Vec d →L[ℝ] Vec d} {β x : Vec d} :
    x ∈ unitCrescent J T β ↔
      x ∈ roundAnnulus 0 1 2 ∧ ∀ i ∈ J, 0 < T x i + β i * vecNormSq x := by
  constructor
  · intro hx
    have hlo : 0 < vecNormSq x - 1 := hx (.inl false)
    have hhi : 0 < 4 - vecNormSq x := hx (.inl true)
    change (1 < vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) < 2) ∧ _
    rw [sub_zero]
    rw [← vecEuclideanNorm_sq] at hlo hhi
    refine ⟨⟨?_, ?_⟩, fun i hi => ?_⟩
    · nlinarith only [hlo, vecEuclideanNorm_nonneg x]
    · nlinarith only [hhi, vecEuclideanNorm_nonneg x]
    · simpa only [crescentWall, ite_eq_left hi] using hx (.inr i)
  · rintro ⟨hx, hparent⟩ i
    change 1 < vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) < 2 at hx
    rw [sub_zero] at hx
    rcases i with b | i
    · cases b
      · change 0 < vecNormSq x - 1
        rw [← vecEuclideanNorm_sq]
        nlinarith only [hx.1]
      · change 0 < 4 - vecNormSq x
        rw [← vecEuclideanNorm_sq]
        nlinarith only [hx.2, vecEuclideanNorm_nonneg x]
    · by_cases hi : i ∈ J
      · simpa only [crescentWall, ite_eq_left hi] using hparent i hi
      · simp only [crescentWall, ite_eq_right hi, zero_lt_one]

/-- Each defining function is smooth in the space variable. -/
theorem contDiff_crescentWall (J : Finset (Fin d)) (a : (Vec d →L[ℝ] Vec d) × Vec d)
    (i : Bool ⊕ Fin d) : ContDiff ℝ 1 (crescentWall J a i) := by
  have hq : ContDiff ℝ 1 (vecNormSq : Vec d → ℝ) := contDiff_vecNormSq.of_le (by simp)
  rcases i with b | i
  · cases b
    · exact hq.sub contDiff_const
    · exact contDiff_const.sub hq
  · by_cases hi : i ∈ J
    · simp only [crescentWall, ite_eq_left hi]
      exact ((ContinuousLinearMap.proj i).contDiff.comp a.1.contDiff).add
        (contDiff_const.mul hq)
    · simp only [crescentWall, ite_eq_right hi]
      exact contDiff_const

/-- The crescent walls vary continuously with the parent parameters. -/
theorem continuous_crescentWall (J : Finset (Fin d)) (i : Bool ⊕ Fin d) :
    Continuous fun q : ((Vec d →L[ℝ] Vec d) × Vec d) × Vec d => crescentWall J q.1 i q.2 := by
  rcases i with b | i
  · cases b
    · exact (continuous_vecNormSq.comp continuous_snd).sub continuous_const
    · exact continuous_const.sub (continuous_vecNormSq.comp continuous_snd)
  · by_cases hi : i ∈ J
    · simp only [crescentWall, ite_eq_left hi]
      have hlin : Continuous (fun q : ((Vec d →L[ℝ] Vec d) × Vec d) × Vec d => q.1.1 q.2) :=
        continuous_fst.fst.clm_apply continuous_snd
      exact ((continuous_apply i).comp hlin).add
        (((continuous_apply i).comp continuous_fst.snd).mul (continuous_vecNormSq.comp continuous_snd))
    · simp only [crescentWall, ite_eq_right hi]
      exact continuous_const

/-- For an active parent, the directional derivative is the linear row
applied to the direction plus the derivative of the quadratic term. -/
theorem fderiv_crescentWall_parent (J : Finset (Fin d)) (a : (Vec d →L[ℝ] Vec d) × Vec d)
    {i : Fin d} (hi : i ∈ J) (x e : Vec d) :
    fderiv ℝ (crescentWall J a (.inr i)) x e = a.1 e i + a.2 i * (2 * vecDot x e) := by
  have hlin : HasFDerivAt (fun y : Vec d => a.1 y i)
      ((ContinuousLinearMap.proj i).comp a.1) x :=
    ((ContinuousLinearMap.proj i).comp a.1).hasFDerivAt
  have hq := (NewtonRepresentation.hasFDerivAt_vecNormSq x).const_mul (a.2 i)
  rw [crescentWall, ite_eq_left hi, fderiv_fun_add hlin.differentiableAt hq.differentiableAt,
    hlin.fderiv, hq.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_apply, smul_eq_mul]
  rw [← (NewtonRepresentation.hasFDerivAt_vecNormSq x).fderiv,
    NewtonRepresentation.fderiv_vecNormSq_apply]

/-- The directional derivative of the inner radial wall. -/
theorem fderiv_crescentWall_inner (J : Finset (Fin d)) (a : (Vec d →L[ℝ] Vec d) × Vec d)
    (x e : Vec d) :
    fderiv ℝ (crescentWall J a (.inl false)) x e = 2 * vecDot x e := by
  rw [crescentWall, fderiv_sub_const, NewtonRepresentation.fderiv_vecNormSq_apply]

/-- The directional derivative of the outer radial wall. -/
theorem fderiv_crescentWall_outer (J : Finset (Fin d)) (a : (Vec d →L[ℝ] Vec d) × Vec d)
    (x e : Vec d) :
    fderiv ℝ (crescentWall J a (.inl true)) x e = -(2 * vecDot x e) := by
  rw [crescentWall, fderiv_const_sub, neg_apply,
    NewtonRepresentation.fderiv_vecNormSq_apply]

/-- Directional derivatives of the walls also vary continuously with the
parent parameters. -/
theorem continuous_fderiv_crescentWall (J : Finset (Fin d)) (i : Bool ⊕ Fin d) (e : Vec d) :
    Continuous fun q : ((Vec d →L[ℝ] Vec d) × Vec d) × Vec d =>
      fderiv ℝ (crescentWall J q.1 i) q.2 e := by
  have hd : Continuous (fun x : Vec d => 2 * vecDot x e) := by
    unfold vecDot
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul continuous_const)
  rcases i with b | i
  · cases b
    · simp only [fderiv_crescentWall_inner]
      exact hd.comp continuous_snd
    · simp only [fderiv_crescentWall_outer]
      exact (hd.comp continuous_snd).neg
  · by_cases hi : i ∈ J
    · simp only [fderiv_crescentWall_parent J _ hi]
      have hlin : Continuous (fun q : ((Vec d →L[ℝ] Vec d) × Vec d) × Vec d => q.1.1 e) :=
        continuous_fst.fst.clm_apply continuous_const
      exact ((continuous_apply i).comp hlin).add
        (((continuous_apply i).comp continuous_fst.snd).mul (hd.comp continuous_snd))
    · simp only [crescentWall, ite_eq_right hi, fderiv_fun_const]
      exact continuous_const

/-- A unit crescent is open. -/
theorem isOpen_unitCrescent (J : Finset (Fin d)) (T : Vec d →L[ℝ] Vec d) (β : Vec d) :
    IsOpen (unitCrescent J T β) := by
  rw [show unitCrescent J T β = ⋂ i, {x | 0 < crescentWall J (T, β) i x} by
    ext x; simp only [unitCrescent, mem_iInter, mem_ofPred_eq]]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (contDiff_crescentWall J (T, β) i).continuous

/-- The closed outer ball contains every weakly feasible point. -/
theorem mem_closedBall_of_crescentWall_nonneg {J : Finset (Fin d)}
    {a : (Vec d →L[ℝ] Vec d) × Vec d} {x : Vec d}
    (hx : ∀ i, 0 ≤ crescentWall J a i x) : x ∈ euclideanClosedBall 0 2 := by
  have h : 0 ≤ 4 - vecNormSq x := hx (.inl true)
  change vecNormSq (x - 0) ≤ (2 : ℝ) ^ 2
  rw [sub_zero]
  linarith

end IsotropicDrift.Foundations.Neumann
