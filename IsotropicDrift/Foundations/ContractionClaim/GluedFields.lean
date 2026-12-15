/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.TrialField
public import IsotropicDrift.Foundations.Deficit.Gluing
import IsotropicDrift.Foundations.Deficit.GluedEnergy
import IsotropicDrift.Foundations.Deficit.ZeroExtension
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # The fields and gap from the gluing identity

The paper, Section 10.
The gap readout uses the same fields as the expected identity and records
the integrability needed to average the spatial fluctuation estimate.
-/

public section

open MeasureTheory Matrix PDE
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations.ContractionClaim

variable {d : ℕ} {ι : Type*} [Fintype ι] {W : Set (Vec d)} {Q : ι → Set (Vec d)}

/-- The pasted realization is in spatial L² on the parent. -/
theorem memVectorL2On_glued_fields (hQ : ∀ i, MeasurableSet (Q i)) (hsub : ∀ i, Q i ⊆ W)
    {Y : ι → Vec d → Vec d} (hY : ∀ i, MemVectorL2On (Q i) (Y i)) :
    MemVectorL2On W (fun x => ∑ i, (Q i).indicator (Y i) x) := by
  classical
  intro j
  simp only [Finset.sum_apply]
  apply memLp_finsetSum
  intro i _
  have hi := hY i j
  have hm : MemLp ((Q i).indicator (fun x => Y i x j)) 2 (volume.restrict W) := by
    rw [memLp_indicator_iff_restrict (hQ i), Measure.restrict_restrict (hQ i),
      Set.inter_eq_left.mpr (hsub i)]
    exact hi
  convert hm using 1
  funext x
  by_cases hx : x ∈ Q i
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    rfl

/-- On a child interior the pasted field has the value of that child. -/
theorem glued_fields_apply (hdisj : Pairwise (Function.onFun Disjoint Q))
    (Y : ι → Vec d → Vec d) (i : ι) {x : Vec d} (hx : x ∈ Q i) :
    (∑ j, (Q j).indicator (Y j) x) = Y i x := by
  exact glued_apply_of_mem hdisj Y hx

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- The parent-child energy gap is integrable if the matrix entries at both
scales are integrable, using the realization-wise gluing formula. -/
theorem integrable_glued_weighted_gap (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (hQ : ∀ i, IsOpen (Q i)) (hsub : ∀ i, Q i ⊆ W)
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hfull : volume (W \ ⋃ i, Q i) = 0)
    (c : Ω → Vec d → Mat d) (hc : ∀ ω, ∃ μ M : ℝ, EllipticOn W (c ω) μ M)
    (A : Ω → Mat2 d) (B : ι → Ω → Mat2 d)
    (hA : ∀ ω, IsCoarseGrained W (c ω) (A ω))
    (hB : ∀ i ω, IsCoarseGrained (Q i) (c ω) (B i ω))
    (hIA : ∀ i j, Integrable (fun ω => A ω i j) ν)
    (hIB : ∀ i j l, Integrable (fun ω => B i ω j l) ν)
    (p q : Vec d) (φ : Ω → H10Function W) (g : Ω → Vec d → Vec d)
    (φi : ∀ i, Ω → H10Function (Q i)) (gi : ι → Ω → Vec d → Vec d)
    (hmin : ∀ ω, IsSolenoidalZero W (g ω) ∧ IsLeast (cgEnergies W (c ω) p q)
      (cgEnergy W (c ω) (fun x => p + (φ ω).grad x) (fun x => q + g ω x)))
    (hmini : ∀ i ω, IsSolenoidalZero (Q i) (gi i ω) ∧ IsLeast (cgEnergies (Q i) (c ω) p q)
      (cgEnergy (Q i) (c ω) (fun x => p + (φi i ω).grad x) (fun x => q + gi i ω x))) :
    let Y := fun ω x => ∑ i, (Q i).indicator (fun y =>
      weightedAdjointGradient (c ω y) (p + (φi i ω).grad y) (q + gi i ω y)) x
    let Y' := fun ω x => weightedAdjointGradient (c ω x) (p + (φ ω).grad x) (q + g ω x)
    Integrable (fun ω => integralAverage W (fun x => vecEuclideanNorm (Y ω x - Y' ω x) ^ 2)) ν := by
  intro Y Y'
  let P := Sum.elim p q
  let E := fun ω => integralAverage W (fun x => vecEuclideanNorm (Y ω x - Y' ω x) ^ 2)
  let S := fun i ω => P ⬝ᵥ (B i ω *ᵥ P)
  let T := fun ω => P ⬝ᵥ (A ω *ᵥ P)
  let weight := fun i => volume.real (Q i) / volume.real W
  have hE (ω : Ω) : E ω = ((∑ i, weight i * S i ω) - T ω) * (4 : ℝ)⁻¹ := by
    obtain ⟨μ, M, he⟩ := hc ω
    have h := glued_weighted_energy hW hWb he hQ hsub hdisj hfull (hA ω)
      (fun i => B i ω) p q (φ ω) (hmin ω).1 (fun i => φi i ω) (fun i => gi i ω)
      (fun i => (hmini i ω).1) ((hA ω).2 p q |>.unique (hmin ω).2)
      (fun i => ((hB i ω).2 p q).unique (hmini i ω).2)
    change 4 * (⨍ x in W, vecEuclideanNorm (Y ω x - Y' ω x) ^ 2) =
      (∑ i, weight i * S i ω) - T ω at h
    rw [setAverage_eq, smul_eq_mul, Measure.real, ← integralAverage] at h
    change 4 * E ω = _ at h
    norm_num
    linarith only [h]
  change Integrable E ν
  rw [funext hE]
  have hSi (i : ι) : Integrable (S i) ν := (expectedMatrix_quad (hIB i) P).1
  have hTi : Integrable T ν := (expectedMatrix_quad hIA P).1
  exact ((integrable_finsetSum _ fun i _ => (hSi i).const_mul _).sub hTi).mul_const _

end IsotropicDrift.Foundations.ContractionClaim

end
