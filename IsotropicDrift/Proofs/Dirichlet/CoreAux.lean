/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Foundations.RoughDrift.Defs
import IsotropicDrift.Foundations.PoincareForms.Domains
public import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.H1.Algebra

/-!
# Auxiliary facts for the comparison argument

Shifting the solutions by a constant, vanishing sources, and the volume of the cube.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Dirichlet

variable {d : ℕ}

/-- Subtracting a constant keeps the trace relation. -/
theorem sameTrace_shift {U : Set (Vec d)} [IsFiniteMeasure (volumeOn U)] {p : ENNReal}
    {u gt : H1Function U} {g : W1pFunction U p} (hug : HasBoundaryValues u g) (t : ℝ)
    (hgtF : gt.toFun = fun x => g.toFun x - t) (hgtG : gt.grad = g.grad) :
    SameTrace (u - PDE.H1Function.const (U := U) t) gt := by
  obtain ⟨v, hv1, hv2⟩ := hug
  refine ⟨v, hv1.mono fun x hx => ?_, hv2.mono fun x hx => ?_⟩
  · rw [← hx]
    change u.toFun x - t - gt.toFun x = _
    rw [hgtF]
    ring
  · rw [← hx]
    change u.grad x - 0 - gt.grad x = _
    rw [hgtG, sub_zero]

/-- The weak solution property only sees the gradient, which a constant does not change. -/
theorem grad_sub_const {U : Set (Vec d)} [IsFiniteMeasure (volumeOn U)] (u : H1Function U)
    (t : ℝ) : (u - PDE.H1Function.const (U := U) t).grad = u.grad := by
  funext x
  change u.grad x - 0 = u.grad x
  rw [sub_zero]

theorem toFun_sub_const {U : Set (Vec d)} [IsFiniteMeasure (volumeOn U)] (u : H1Function U)
    (t : ℝ) (x : Vec d) : (u - PDE.H1Function.const (U := U) t).toFun x = u.toFun x - t := rfl

/-- The finiteness of `volumeOn` for a cube. -/
theorem finiteMeasure_volumeOn_cube (z : Vec d) {R : ℝ} (hR : 0 < R) :
    IsFiniteMeasure (volumeOn (cube z R)) :=
  ⟨by
    simpa only [volumeOn, Measure.restrict_apply_univ] using
      (PoincareForms.volume_cube_lt_top z hR)⟩

/-- A weak solution with a source vanishing a.e. solves the homogeneous equation. -/
theorem isWeakSol_zero_of_ae_zero {U : Set (Vec d)} {c : Vec d → Mat d} {b : Vec d → Vec d}
    {F : Vec d → ℝ} {u : H1Function U} (hF : F =ᵐ[volume.restrict U] 0)
    (hu : IsWeakSolution U c b F u) : IsWeakSol U c b 0 0 u := by
  intro φ
  obtain ⟨h1, h2, -, h4⟩ := hu φ
  refine ⟨h1, h2, ?_⟩
  have hz : ∫ x in U, F x * φ.toFun x = 0 := by
    have : (fun x => F x * φ.toFun x) =ᵐ[volume.restrict U] 0 :=
      hF.mono fun x hx => by simp [hx]
    rw [integral_congr_ae this]
    simp
  have h0 : ∀ v : Vec d, vecDot ((0 : Vec d → Vec d) 0) v = 0 := fun v => by
    simp [vecDot]
  rw [hz] at h4
  simpa [vecDot] using h4

/-- The volume of the cube is `R^d`, and `‖1‖_{L²(U)} = R^{d/2}`. -/
theorem sqrt_volume_real_cube (z : Vec d) {R : ℝ} (hR : 0 < R) :
    Real.sqrt (volume.real (cube z R)) = R ^ ((d : ℝ) / 2) := by
  rw [Measure.real, PoincareForms.volume_cube z hR, ENNReal.toReal_ofReal (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  congr 1
  ring

end IsotropicDrift.Proofs.Dirichlet
