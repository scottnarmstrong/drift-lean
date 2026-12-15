/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CellDual
public import IsotropicDrift.Frozen.Defs.LatticePoint
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Duality on the retained grid

Summing the mean and oscillation pairings by Cauchy–Schwarz gives the
grid pairing bound, with unnormalized norms on the union of the cubes
(Section 11).
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

/-- The mean–oscillation bound on the grid in Section 11. The signed mean
bound and the (L^2) norm of the residual enter as separate factors. -/
theorem abs_setIntegral_vecDot_le_grid_mean_oscillation
    (y₀ : Fin d → ℤ) {l : ℝ} (hl : 0 < l) (Z : Finset (Fin d → ℤ))
    {g Y : Vec d → Vec d} {DY : Vec d → Mat d} :
    let Q := fun z => cube (latticePoint y₀ + l • latticePoint z) l
    let R := ⋃ z ∈ Z, Q z
    (∀ z ∈ Z, MemVectorL2On (Q z) g) →
    (∀ z ∈ Z, MemVectorL2On (Q z) Y) →
    (∀ z ∈ Z, ∀ i, MemVectorL2On (Q z) (fun x => DY x i)) →
    (∀ z ∈ Z, ∀ i, HasWeakGradientOn (Q z) (fun x => Y x i) (fun x => DY x i)) →
    |∫ x in R, vecDot (g x) (Y x)| ≤
      Real.sqrt (∑ z ∈ Z, l ^ d * vecNormSq (⨍ x in Q z, g x)) *
        Real.sqrt (∫ x in R, vecNormSq (Y x)) +
      Real.sqrt (∫ x in R, vecNormSq (g x)) *
        (((2 : ℝ) ^ d * Real.sqrt d) * l *
          Real.sqrt (∑ i, ∫ x in R, vecNormSq (DY x i))) := by
  intro Q R hg hY hDm hDw
  let A := (2 : ℝ) ^ d * Real.sqrt d * l
  let M z := l ^ d * vecNormSq (⨍ x in Q z, g x)
  let Y₂ z := ∫ x in Q z, vecNormSq (Y x)
  let G₂ z := ∫ x in Q z, vecNormSq (g x)
  let D₂ z := ∑ i, ∫ x in Q z, vecNormSq (DY x i)
  have hMn : ∀ z, 0 ≤ M z := fun _ =>
    mul_nonneg (pow_nonneg hl.le _) (vecNormSq_nonneg _)
  have hGn : ∀ z, 0 ≤ G₂ z := fun _ => integral_nonneg fun _ => vecNormSq_nonneg _
  have hYn : ∀ z, 0 ≤ Y₂ z := fun _ => integral_nonneg fun _ => vecNormSq_nonneg _
  have hDn : ∀ z, 0 ≤ D₂ z := fun _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => vecNormSq_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hQm (z) (_ : z ∈ Z) : MeasurableSet (Q z) :=
    (PoincareForms.isOpen_cube (latticePoint y₀ + l • latticePoint z) l).measurableSet
  have hdis : (Z : Set (Fin d → ℤ)).PairwiseDisjoint Q := fun _ _ _ _ hn =>
    pairwise_disjoint_lattice_grid y₀ hl hn
  have hcell z (hz : z ∈ Z) :
      |∫ x in Q z, vecDot (g x) (Y x)| ≤
        Real.sqrt (M z) * Real.sqrt (Y₂ z) + A * (Real.sqrt (G₂ z) * Real.sqrt (D₂ z)) := by
    have hc := abs_setIntegral_vecDot_le_cell_mean_oscillation
      (latticePoint y₀ + l • latticePoint z) hl (hg z hz) (hY z hz) (hDm z hz) (hDw z hz)
    change |∫ x in Q z, vecDot (g x) (Y x)| ≤
      Real.sqrt (volume.real (Q z) * vecNormSq (⨍ x in Q z, g x)) * Real.sqrt (Y₂ z) +
        Real.sqrt (G₂ z) * (A * Real.sqrt (D₂ z)) at hc
    have hvol : volume.real (Q z) = l ^ d := by
      rw [measureReal_def, PoincareForms.volume_cube _ hl,
        ENNReal.toReal_ofReal (pow_nonneg hl.le _)]
    rwa [hvol, mul_left_comm (Real.sqrt (G₂ z))] at hc
  have hsum (f : Vec d → ℝ) (hf : ∀ z ∈ Z, IntegrableOn f (Q z)) :
      (∫ x in R, f x) = ∑ z ∈ Z, ∫ x in Q z, f x :=
    integral_biUnion_finset Z hQm hdis hf
  have hYsum : (∑ z ∈ Z, Y₂ z) = ∫ x in R, vecNormSq (Y x) :=
    (hsum _ (fun z hz => integrableOn_vecNormSq_of_memVectorL2On (hY z hz))).symm
  have hGsum : (∑ z ∈ Z, G₂ z) = ∫ x in R, vecNormSq (g x) :=
    (hsum _ (fun z hz => integrableOn_vecNormSq_of_memVectorL2On (hg z hz))).symm
  have hDsum : (∑ z ∈ Z, D₂ z) = ∑ i, ∫ x in R, vecNormSq (DY x i) := by
    dsimp only [D₂]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      (hsum _ (fun z hz => integrableOn_vecNormSq_of_memVectorL2On (hDm z hz i))).symm
  rw [hsum _ (fun z hz => integrableOn_vecDot_of_memVectorL2On (hg z hz) (hY z hz))]
  calc
    _ ≤ ∑ z ∈ Z, |∫ x in Q z, vecDot (g x) (Y x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ Z, (Real.sqrt (M z) * Real.sqrt (Y₂ z) +
        A * (Real.sqrt (G₂ z) * Real.sqrt (D₂ z))) := Finset.sum_le_sum hcell
    _ ≤ Real.sqrt (∑ z ∈ Z, M z) * Real.sqrt (∑ z ∈ Z, Y₂ z) +
        A * (Real.sqrt (∑ z ∈ Z, G₂ z) * Real.sqrt (∑ z ∈ Z, D₂ z)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (Real.sum_sqrt_mul_sqrt_le Z hMn hYn)
        (mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Z hGn hDn) hA)
    _ = _ := by rw [hYsum, hGsum, hDsum, mul_left_comm A]

end IsotropicDrift.Foundations.ConstitutiveCore
