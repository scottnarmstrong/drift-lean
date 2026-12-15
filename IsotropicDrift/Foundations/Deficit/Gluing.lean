/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.ChildLaw
public import IsotropicDrift.Foundations.Deficit.EnergyGap
public import IsotropicDrift.Foundations.Deficit.SignedField
public import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockScalar
public import IsotropicDrift.Foundations.LABlocks.Deficits
public import Mathlib.Probability.Independence.Basic
public import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Deficit.GluedEnergy
import IsotropicDrift.Foundations.Deficit.Field
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-!
# The expected gluing identity

The paper, Section 10 (`e.glue.id`).
The realization-wise energy gap is integrated. The common law of the centered
children makes all the child terms equal in expectation, and the volume weights sum to one.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {ι : Type*} [Fintype ι]

omit [IsProbabilityMeasure ν] in
private theorem scalarBlocks_of_invariant_mean {U : Set (PDE.Vec d)}
    {c : Ω → PDE.Vec d → PDE.Mat d} {A : Ω → Mat2 d}
    (hA : ∀ ω, IsCoarseGrained U (c ω) (A ω))
    (hO : ∀ O : PDE.Mat d, Homogenization.IsSignedPermutationMatrix O →
      diagBlock Oᵀ * expectedMatrix A ν * diagBlock O = expectedMatrix A ν) :
    ∃ a b m : ℝ, expectedMatrix A ν = scalarBlocks a b m := by
  have hs : (expectedMatrix A ν).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hA ω).1.apply i j)
  obtain ⟨a, m, b, hm⟩ := blockScalar_of_signedPermutation_invariant _ hs hO
  exact ⟨a, b, m, hm⟩

/-- The expectation in `e.glue.id` (Section 10), under the finite expectations
and law and invariance conditions in (a). The weighted adjoint gradient is evaluated by
`weightedAdjointGradient_eq` from the minimizing doubled fields, so the fields below are
the (Y,Y') from the paper. -/
theorem expected_glued_balanced_field (k : ℕ) {R σ : ℝ} (hR : 1 ≤ R)
    (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 2) (p : PDE.Vec d) (hp : PDE.vecEuclideanNorm p = 1)
    (w : PDE.Vec d) (z : ι → PDE.Vec d) (i₀ : ι) (transposed : Bool)
    (c : Ω → PDE.Vec d → PDE.Mat d)
    (hsub : ∀ i, cube (z i) R ⊆ cube w (3 ^ k * R))
    (hdisj : Pairwise fun i j => Disjoint (cube (z i) R) (cube (z j) R))
    (hfull : volume (cube w (3 ^ k * R) \ ⋃ i, cube (z i) R) = 0)
    (hc : ∀ ω, IsCGData (cube w (3 ^ k * R)) (c ω))
    (hlaw : ∀ i, IdentDistrib (fun ω => centeredCoefficientDatum (z i) R (c ω))
      (fun ω => centeredCoefficientDatum (z i₀) R (c ω)) ν ν)
    (_hindep : ∀ i j, (∀ x ∈ cube (z i) R, ∀ y ∈ cube (z j) R, 64 * R ≤ dist x y) →
      IndepFun (fun ω => centeredCoefficientDatum (z i) R (c ω))
        (fun ω => centeredCoefficientDatum (z j) R (c ω)) ν)
    (hIW : ∀ i j, Integrable (fun ω => coarseGrainedMatrix (cube w (3 ^ k * R)) (c ω) (hc ω) i j) ν)
    (hIR : ∀ i j, Integrable (fun ω => coarseGrainedMatrix (cube (z i₀) R) (c ω)
      (IsCGData.restrict_domain (hc ω) (PoincareForms.isOpen_cube _ _) (hsub i₀)) i j) ν)
    (hOW : ∀ O : PDE.Mat d, Homogenization.IsSignedPermutationMatrix O →
      let E := expectedMatrix (fun ω => coarseGrainedMatrix (cube w (3 ^ k * R)) (c ω) (hc ω)) ν
      diagBlock Oᵀ * E * diagBlock O = E)
    (hOR : ∀ O : PDE.Mat d, Homogenization.IsSignedPermutationMatrix O →
      let E := expectedMatrix (fun ω => coarseGrainedMatrix (cube (z i₀) R) (c ω)
        (IsCGData.restrict_domain (hc ω) (PoincareForms.isOpen_cube _ _) (hsub i₀))) ν
      diagBlock Oᵀ * E * diagBlock O = E) :
    let W := cube w (3 ^ k * R)
    let Q := fun i => cube (z i) R
    let A := fun ω => coarseGrainedMatrix W (c ω) (hc ω)
    let B := fun i ω => coarseGrainedMatrix (Q i) (c ω)
      (IsCGData.restrict_domain (hc ω) (PoincareForms.isOpen_cube _ _) (hsub i))
    let cι := fun ω => deficitCoefficient transposed (c ω)
    let q := σ • p
    ∃ aW bW mW aR bR mR : ℝ,
      expectedMatrix A ν = scalarBlocks aW bW mW ∧
      expectedMatrix (B i₀) ν = scalarBlocks aR bR mR ∧
      ∃ (φ : Ω → PDE.H10Function W) (g : Ω → PDE.Vec d → PDE.Vec d)
        (φi : ∀ i, Ω → PDE.H10Function (Q i)) (gi : ι → Ω → PDE.Vec d → PDE.Vec d),
        (∀ ω, IsSolenoidalZero W (g ω) ∧ IsLeast (cgEnergies W (cι ω) p q)
          (cgEnergy W (cι ω) (fun x => p + (φ ω).grad x) (fun x => q + g ω x))) ∧
        (∀ i ω, IsSolenoidalZero (Q i) (gi i ω) ∧ IsLeast (cgEnergies (Q i) (cι ω) p q)
          (cgEnergy (Q i) (cι ω) (fun x => p + (φi i ω).grad x) (fun x => q + gi i ω x))) ∧
        let Y := fun ω x => ∑ i, (Q i).indicator (fun y =>
          weightedAdjointGradient (cι ω y) (p + (φi i ω).grad y) (q + gi i ω y)) x
        let Y' := fun ω x => weightedAdjointGradient (cι ω x) (p + (φ ω).grad x) (q + g ω x)
        (2 / σ) * (∫ ω, (⨍ x in W, PDE.vecEuclideanNorm (Y ω x - Y' ω x) ^ 2) ∂ν) =
          deficit aR bR mR σ (deficitSign transposed) - deficit aW bW mW σ (deficitSign transposed) := by
  classical
  intro W Q A B cι q
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσ.1
  have hWpos : 0 < (3 : ℝ) ^ k * R := mul_pos (pow_pos (by norm_num) _) hRpos
  have hWo : IsOpen W := PoincareForms.isOpen_cube _ _
  have hWb : Bornology.IsBounded W :=
    (PoincareForms.isOpenBoundedConvexDomain_cube _ _).isBoundedDomain.isBounded
  have hWne : W.Nonempty := ⟨w, PoincareForms.center_mem_cube w hWpos⟩
  have hQo : ∀ i, IsOpen (Q i) := fun i => PoincareForms.isOpen_cube (z i) R
  have hcQ (i : ι) (ω : Ω) : IsCGData (Q i) (c ω) :=
    IsCGData.restrict_domain (hc ω) (hQo i) (hsub i)
  have hA (ω : Ω) : IsCoarseGrained W (c ω) (A ω) :=
    (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (hc ω)).1
  have hB (i : ι) (ω : Ω) : IsCoarseGrained (Q i) (c ω) (B i ω) :=
    (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (hcQ i ω)).1
  have hBlaw (i : ι) : IdentDistrib (B i) (B i₀) ν ν :=
    identDistrib_coarseGrainedMatrix_of_centered_law hRpos (hcQ i) (hcQ i₀) (hlaw i)
  have hBlaw_entry (i : ι) (j l : Fin d ⊕ Fin d) :
      IdentDistrib (fun ω => B i ω j l) (fun ω => B i₀ ω j l) ν ν :=
    (hBlaw i).comp (measurable_id.eval_matrix (i := j) (j := l))
  have hIB (i : ι) (j l : Fin d ⊕ Fin d) : Integrable (fun ω => B i ω j l) ν :=
    (hBlaw_entry i j l).integrable_iff.mpr (hIR j l)
  have hBmean (i : ι) : expectedMatrix (B i) ν = expectedMatrix (B i₀) ν := by
    ext j l
    exact (hBlaw_entry i j l).integral_eq
  obtain ⟨aW, bW, mW, hAW⟩ := scalarBlocks_of_invariant_mean hA hOW
  obtain ⟨aR, bR, mR, hBR⟩ := scalarBlocks_of_invariant_mean (hB i₀) hOR
  refine ⟨aW, bW, mW, aR, bR, mR, hAW, hBR, ?_⟩
  obtain ⟨Aι, hAι, hIAι, hAιmean⟩ := exists_deficitCoefficient_matrix hA hIW hAW transposed
  choose Bι hBι hIBι hBιmean using fun i =>
    exists_deficitCoefficient_matrix (hB i) (hIB i) ((hBmean i).trans hBR) transposed
  have hEll (ω : Ω) : ∃ μ M : ℝ, EllipticOn W (cι ω) μ M := by
    obtain ⟨μ, M, h⟩ := (isCGData_iff_exists_ellipticOn.mp (hc ω)).2.2
    obtain ⟨M', h'⟩ := h.deficitCoefficient transposed
    exact ⟨μ, M', h'⟩
  choose μ M hell using hEll
  choose φ g hg he using fun ω => ((hAι ω).2 p q).1
  choose φi gi hgi hei using fun i ω => ((hBι i ω).2 p q).1
  refine ⟨φ, g, φi, gi, fun ω => ⟨hg ω, ?_⟩, fun i ω => ⟨hgi i ω, ?_⟩, ?_⟩
  · rw [cgEnergy_eq_setAverage_blockMatrix, ← he ω]
    exact (hAι ω).2 p q
  · rw [cgEnergy_eq_setAverage_blockMatrix, ← hei i ω]
    exact (hBι i ω).2 p q
  intro Y Y'
  let P := Sum.elim p q
  let F := fun ω => ⨍ x in W, PDE.vecEuclideanNorm (Y ω x - Y' ω x) ^ 2
  let weight := fun i => volume.real (Q i) / volume.real W
  let T := fun ω => P ⬝ᵥ (Aι ω *ᵥ P)
  let S := fun i ω => P ⬝ᵥ (Bι i ω *ᵥ P)
  have h4 (ω : Ω) : 4 * F ω = (∑ i, weight i * S i ω) - T ω := by
    exact glued_weighted_energy hWo hWb (hell ω) hQo hsub hdisj hfull (hAι ω)
      (fun i => Bι i ω) p q (φ ω) (hg ω) (fun i => φi i ω) (fun i => gi i ω)
      (fun i => hgi i ω) ((he ω).trans (cgEnergy_eq_setAverage_blockMatrix _ _).symm)
      (fun i => (hei i ω).trans (cgEnergy_eq_setAverage_blockMatrix _ _).symm)
  have hF (ω : Ω) : F ω = ((∑ i, weight i * S i ω) - T ω) / 4 := by
    linarith only [h4 ω]
  obtain ⟨hTi, hT⟩ := expectedMatrix_quad hIAι P
  have hSi (i : ι) : Integrable (S i) ν := (expectedMatrix_quad (hIBι i) P).1
  have hS (i : ι) : (∫ ω, S i ω ∂ν) =
      2 * σ * (1 + deficit aR bR mR σ (deficitSign transposed)) := by
    rw [(expectedMatrix_quad (hIBι i) P).2, hBιmean i]
    exact scalarBlocks_balanced_quad hσpos hp _ _ _ _
  have hTW : (∫ ω, T ω ∂ν) =
      2 * σ * (1 + deficit aW bW mW σ (deficitSign transposed)) := by
    rw [hT, hAιmean]
    exact scalarBlocks_balanced_quad hσpos hp _ _ _ _
  have hw : ∑ i, weight i = 1 := sum_volume_ratios_tiling hWo hWb hWne hQo hsub hdisj hfull
  change (2 / σ) * (∫ ω, F ω ∂ν) = _
  simp_rw [hF, div_eq_mul_inv _ (4 : ℝ)]
  rw [integral_mul_const, integral_sub (integrable_finsetSum _ fun i _ => (hSi i).const_mul _) hTi,
    integral_finsetSum _ (fun i _ => (hSi i).const_mul _), hTW]
  simp_rw [integral_const_mul, hS]
  rw [← Finset.sum_mul, hw, one_mul]
  field_simp
  ring

end IsotropicDrift.Foundations

end
