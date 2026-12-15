/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
import IsotropicDrift.Foundations.MainDeduction.EquationScale
public import PDEFoundation.Sobolev.H1.Algebra

/-! Restoring λ in the two Dirichlet problems and their source terms
(Section 5, Section 1). -/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.MainDeduction

open PDE

variable {d : ℕ}

/-- Division by λ reduces both Dirichlet problems, with their original trace,
to the normalized ones. The same equivalences transport unique solvability.
The normalized homogenized scalar restores to λ times that scalar, inside
the printed interval (Section 1, Section 5). -/
theorem dirichlet_normalized {lam Lam ahom : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha : 1 / 4 ≤ ahom) (ha' : ahom ≤ 4) {U : Set (Vec d)} {p : ℝ≥0∞}
    (a : Vec d → Mat d) (b : Vec d → Vec d) (g : W1pFunction U p) (f : Vec d → ℝ) :
    let f' := fun x => lam⁻¹ * f x
    let A := fun u : H1Function U => HasBoundaryValues u g ∧ IsWeakSolution U a b f u
    let A' := fun u : H1Function U => HasBoundaryValues u g ∧
      IsWeakSolution U (fun x => lam⁻¹ • a x) (fun x => lam⁻¹ • b x) f' u
    let H := fun u : H1Function U => HasBoundaryValues u g ∧
      IsWeakSolution U (fun _ => (lam * ahom) • (1 : Mat d)) 0 f u
    let H' := fun u : H1Function U => HasBoundaryValues u g ∧
      IsWeakSolution U (fun _ => ahom • (1 : Mat d)) 0 f' u
    lam / 4 ≤ lam * ahom ∧ lam * ahom ≤ 4 * Lam ∧
      (∀ u, A u ↔ A' u) ∧ (∀ u, H u ↔ H' u) ∧
      (UniquelySolvable A ↔ UniquelySolvable A') ∧ (UniquelySolvable H ↔ UniquelySolvable H') := by
  intro f' A A' H H'
  have eA (u : H1Function U) : A u ↔ A' u :=
    and_congr_right fun _ => (weakSolution_smul_iff (inv_ne_zero hlam.ne')).symm
  have eH (u : H1Function U) : H u ↔ H' u := by
    apply and_congr_right
    intro _
    have h := (weakSolution_smul_iff (U := U)
      (a := fun _ => (lam * ahom) • (1 : Mat d)) (b := 0) (f := f) (u := u)
      (k := lam⁻¹) (inv_ne_zero hlam.ne')).symm
    simpa only [smul_smul, inv_mul_cancel_left₀ hlam.ne', Pi.zero_apply, smul_zero,
      show (fun _ : Vec d => (0 : Vec d)) = 0 from rfl] using h
  have congrSol {F G : H1Function U → Prop} (e : ∀ u, F u ↔ G u) :
      UniquelySolvable F ↔ UniquelySolvable G := by
    have he : F = G := funext fun u => propext (e u)
    rw [he]
  refine ⟨?_, ?_, eA, eH, congrSol eA, congrSol eH⟩
  · simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonneg_left ha hlam.le
  · exact (mul_le_mul_of_nonneg_left ha' hlam.le).trans (mul_comm lam 4 ▸
      mul_le_mul_of_nonneg_left hLam (by norm_num))

/-- Normalization multiplies the source norms in both clauses by λ⁻¹.
The normalized H¹ source is the scalar multiple of the original H¹ function
(Section 1 and Section 5). -/
theorem source_norms_normalized {lam : ℝ} (hlam : 0 < lam) (U : Set (Vec d)) (s : ℝ)
    (f : Vec d → ℝ) (F : H1Function U) :
    avgLpNorm 2 U (fun x => lam⁻¹ * f x) = ENNReal.ofReal lam⁻¹ * avgLpNorm 2 U f ∧
    holderSeminorm U s (fun x => lam⁻¹ * f x) = ENNReal.ofReal lam⁻¹ * holderSeminorm U s f ∧
    (lam⁻¹ • F : H1Function U).toFun = (fun x => lam⁻¹ * F.toFun x) ∧
    avgLpNorm 2 U (fun x => vecEuclideanNorm ((lam⁻¹ • F : H1Function U).grad x)) =
      ENNReal.ofReal lam⁻¹ * avgLpNorm 2 U (fun x => vecEuclideanNorm (F.grad x)) := by
  have hn := (inv_pos.mpr hlam).le
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [avgLpNorm_const_mul, abs_of_nonneg hn]
  · rw [holderSeminorm_const_mul, abs_of_nonneg hn]
  · simp only [H1Function.smul_grad, vecEuclideanNorm_smul, abs_of_nonneg hn, avgLpNorm_const_mul]

end IsotropicDrift.MainDeduction

end
