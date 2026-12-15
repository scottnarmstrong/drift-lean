/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularProjection
import PDEFoundation.PDE.DGNM.Bridge
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Sobolev.H1.Mean

/-!
# Linearity and symmetry of the annular projection

The mean-zero weak problem determines the scalar potential on its
almost-everywhere class. The gradient projection is symmetric in the
vector energy pairing.
-/

public section

open Set MeasureTheory PDE IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {A : Set (Vec d)}

private theorem weakNeumann_flux_pairing {u : H1Function A} {Y : Vec d → Vec d}
    (hu : IsWeakSolution u 0 Y) (w : H1Function A) :
    (∫ x in A, vecDot (u.grad x) (w.grad x)) = ∫ x in A, vecDot (Y x) (w.grad x) := by
  simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_add] using hu.2.2 w

private theorem weakNeumann_flux_congr {u : H1Function A} {Y Z : Vec d → Vec d}
    (hu : IsWeakSolution u 0 Y) (hZ : GradMemLpOn A 2 Z) (he : Y =ᵐ[volumeOn A] Z) :
    IsWeakSolution u 0 Z := by
  refine ⟨MemLp.zero, hZ, fun w => ?_⟩
  refine (hu.2.2 w).trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

private theorem weakNeumann_flux_add {u v : H1Function A} {Y Z : Vec d → Vec d}
    (hu : IsWeakSolution u 0 Y) (hv : IsWeakSolution v 0 Z) :
    IsWeakSolution (u + v) 0 (Y + Z) := by
  refine ⟨MemLp.zero, fun i => (hu.2.1 i).add (hv.2.1 i), fun w => ?_⟩
  simp only [H1Function.add_grad, Pi.add_apply, DGNM.vecDot_add_left, Pi.zero_apply,
    zero_mul, integral_zero, zero_add]
  rw [integral_add (integrableOn_vecDot_of_memVectorL2On u.gradMemL2 w.gradMemL2)
    (integrableOn_vecDot_of_memVectorL2On v.gradMemL2 w.gradMemL2),
    integral_add (integrableOn_vecDot_of_memVectorL2On hu.2.1 w.gradMemL2)
      (integrableOn_vecDot_of_memVectorL2On hv.2.1 w.gradMemL2),
    weakNeumann_flux_pairing hu, weakNeumann_flux_pairing hv]

private theorem weakNeumann_flux_smul {u : H1Function A} {Y : Vec d → Vec d}
    (hu : IsWeakSolution u 0 Y) (c : ℝ) :
    IsWeakSolution (c • u) 0 (c • Y) := by
  refine ⟨MemLp.zero, fun i => (hu.2.1 i).const_mul c, fun w => ?_⟩
  simp only [H1Function.smul_grad, Pi.smul_apply, DGNM.vecDot_smul_left, Pi.zero_apply,
    zero_mul, integral_zero, zero_add, integral_const_mul, weakNeumann_flux_pairing hu]

private theorem annular_finite (z : Vec d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsFiniteMeasure (volumeOn (roundAnnulus z a b)) := by
  apply isFiniteMeasure_restrict.mpr
  exact ne_top_of_le_ne_top (isOpenBoundedConvexDomain_euclideanBall z (ha.trans hab)).volume_lt_top.ne
    (measure_mono (roundAnnulus_subset_ball z a (ha.trans hab)))

/-- The annular projection is independent of the representative of the input. -/
theorem annularFluxPotential_congr (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y Z : Vec d → Vec d}
    (hY : GradMemLpOn (roundAnnulus z a b) 2 Y) (hZ : GradMemLpOn (roundAnnulus z a b) 2 Z)
    (he : Y =ᵐ[volumeOn (roundAnnulus z a b)] Z) :
    (annularFluxPotential hd z ha hab hY).toFun =ᵐ[volumeOn (roundAnnulus z a b)]
      (annularFluxPotential hd z ha hab hZ).toFun := by
  obtain ⟨hM, hS⟩ := annularFluxPotential_spec hd z ha hab hZ
  exact annularFluxPotential_ae_eq hd z ha hab hY _ hM (weakNeumann_flux_congr hS hY he.symm)

/-- The mean-zero solution is additive in the prescribed flux. -/
theorem annularFluxPotential_add (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y Z : Vec d → Vec d}
    (hY : GradMemLpOn (roundAnnulus z a b) 2 Y) (hZ : GradMemLpOn (roundAnnulus z a b) 2 Z)
    (hYZ : GradMemLpOn (roundAnnulus z a b) 2 (Y + Z)) :
    (annularFluxPotential hd z ha hab hYZ).toFun =ᵐ[volumeOn (roundAnnulus z a b)]
      fun x => annularFluxPotential hd z ha hab hY x + annularFluxPotential hd z ha hab hZ x := by
  let u := annularFluxPotential hd z ha hab hY
  let v := annularFluxPotential hd z ha hab hZ
  let A := roundAnnulus z a b
  let : IsFiniteMeasure (volumeOn A) := annular_finite z ha hab
  obtain ⟨huM, huS⟩ := annularFluxPotential_spec hd z ha hab hY
  obtain ⟨hvM, hvS⟩ := annularFluxPotential_spec hd z ha hab hZ
  have hm : MeanZeroOn A (u + v) := by
    change (∫ x in A, u x + v x) = 0
    rw [integral_add u.integrableOn v.integrableOn,
      meanZeroOn_iff_integral_eq_zero.mp huM, meanZeroOn_iff_integral_eq_zero.mp hvM, add_zero]
  have hh := annularFluxPotential_ae_eq hd z ha hab hYZ (u + v) hm
    (weakNeumann_flux_add huS hvS)
  rw [H1Function.add_toFun] at hh
  exact hh

/-- The mean-zero solution commutes with scalar multiplication of the flux. -/
theorem annularFluxPotential_smul (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y : Vec d → Vec d}
    (hY : GradMemLpOn (roundAnnulus z a b) 2 Y) (c : ℝ)
    (hcY : GradMemLpOn (roundAnnulus z a b) 2 (c • Y)) :
    (annularFluxPotential hd z ha hab hcY).toFun =ᵐ[volumeOn (roundAnnulus z a b)]
      fun x => c * annularFluxPotential hd z ha hab hY x := by
  let u := annularFluxPotential hd z ha hab hY
  obtain ⟨huM, huS⟩ := annularFluxPotential_spec hd z ha hab hY
  have hm : MeanZeroOn (roundAnnulus z a b) (c • u) := by
    change (∫ x in roundAnnulus z a b, c * u x) = 0
    rw [integral_const_mul,
      meanZeroOn_iff_integral_eq_zero.mp huM, mul_zero]
  have hh := annularFluxPotential_ae_eq hd z ha hab hcY (c • u) hm
    (weakNeumann_flux_smul huS c)
  rw [H1Function.smul_toFun] at hh
  exact hh

/-- The Neumann flux-to-gradient map is symmetric under the (L²) pairing. -/
theorem weakNeumann_flux_symmetric {u v : H1Function A} {Y Z : Vec d → Vec d}
    (hu : IsWeakSolution u 0 Y) (hv : IsWeakSolution v 0 Z) :
    (∫ x in A, vecDot (u.grad x) (Z x)) = ∫ x in A, vecDot (Y x) (v.grad x) := by
  calc
    _ = ∫ x in A, vecDot (Z x) (u.grad x) := integral_congr_ae (Filter.Eventually.of_forall fun _ => vecDot_comm _ _)
    _ = ∫ x in A, vecDot (v.grad x) (u.grad x) := (weakNeumann_flux_pairing hv u).symm
    _ = ∫ x in A, vecDot (u.grad x) (v.grad x) := integral_congr_ae (Filter.Eventually.of_forall fun _ => vecDot_comm _ _)
    _ = _ := weakNeumann_flux_pairing hu v

end IsotropicDrift.Construction

end
