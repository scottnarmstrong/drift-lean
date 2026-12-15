/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.Gluing
import IsotropicDrift.Foundations.Deficit.MeasurableRepresentative
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-! # The gluing identity for jointly measurable weighted adjoint fields -/

public section

open MeasureTheory Matrix ProbabilityTheory Filter Set
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {ι : Type*} [Fintype ι]

/-- Section 10. The parent and the glued child fields in the expected
gap can be taken jointly measurable, with each child measurable before gluing. -/
theorem expected_glued_balanced_field_measurable (k : ℕ) {R σ : ℝ} (hR : 1 ≤ R)
    (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 2) (p : PDE.Vec d) (hp : PDE.vecEuclideanNorm p = 1)
    (w : PDE.Vec d) (z : ι → PDE.Vec d) (i₀ : ι) (transposed : Bool)
    (c : Ω → PDE.Vec d → PDE.Mat d) (ha : Measurable fun z : Ω × PDE.Vec d => c z.1 z.2)
    (hsub : ∀ i, cube (z i) R ⊆ cube w (3 ^ k * R))
    (hdisj : Pairwise fun i j => Disjoint (cube (z i) R) (cube (z j) R))
    (hfull : volume (cube w (3 ^ k * R) \ ⋃ i, cube (z i) R) = 0)
    (hc : ∀ ω, IsCGData (cube w (3 ^ k * R)) (c ω))
    (hlaw : ∀ i, IdentDistrib (fun ω => centeredCoefficientDatum (z i) R (c ω))
      (fun ω => centeredCoefficientDatum (z i₀) R (c ω)) ν ν)
    (hindep : ∀ i j, (∀ x ∈ cube (z i) R, ∀ y ∈ cube (z j) R, 64 * R ≤ dist x y) →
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
        (φi : ∀ i, Ω → PDE.H10Function (Q i)) (gi : ι → Ω → PDE.Vec d → PDE.Vec d)
        (Y' : Ω → PDE.Vec d → PDE.Vec d) (Yi : ι → Ω → PDE.Vec d → PDE.Vec d),
        Measurable (fun z : Ω × PDE.Vec d => Y' z.1 z.2) ∧
        (∀ i, Measurable (fun z : Ω × PDE.Vec d => Yi i z.1 z.2)) ∧
        (∀ ω, ∀ᵐ x ∂volume.restrict W,
          Y' ω x = weightedAdjointGradient (cι ω x) (p + (φ ω).grad x) (q + g ω x)) ∧
        (∀ i ω, ∀ᵐ x ∂volume.restrict (Q i),
          Yi i ω x = weightedAdjointGradient (cι ω x) (p + (φi i ω).grad x) (q + gi i ω x)) ∧
        (∀ ω, IsSolenoidalZero W (g ω) ∧ IsLeast (cgEnergies W (cι ω) p q)
          (cgEnergy W (cι ω) (fun x => p + (φ ω).grad x) (fun x => q + g ω x))) ∧
        (∀ i ω, IsSolenoidalZero (Q i) (gi i ω) ∧ IsLeast (cgEnergies (Q i) (cι ω) p q)
          (cgEnergy (Q i) (cι ω) (fun x => p + (φi i ω).grad x) (fun x => q + gi i ω x))) ∧
        let Y := fun ω x => ∑ i, (Q i).indicator (Yi i ω) x
        Measurable (fun z : Ω × PDE.Vec d => Y z.1 z.2) ∧
        (2 / σ) * (∫ ω, (⨍ x in W, PDE.vecEuclideanNorm (Y ω x - Y' ω x) ^ 2) ∂ν) =
          deficit aR bR mR σ (deficitSign transposed) - deficit aW bW mW σ (deficitSign transposed) := by
  classical
  intro W Q A B cι q
  obtain ⟨aW, bW, mW, aR, bR, mR, hAW, hBR, φ, g, φi, gi, hmin, hmini, hgap⟩ :=
    expected_glued_balanced_field k hR hσ p hp w z i₀ transposed c hsub hdisj hfull hc
      hlaw hindep hIW hIR hOW hOR
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hWpos : 0 < (3 : ℝ) ^ k * R := mul_pos (pow_pos (by norm_num) _) hRpos
  have hWdom := PoincareForms.isOpenBoundedConvexDomain_cube w (3 ^ k * R)
  have hQdom (i : ι) := PoincareForms.isOpenBoundedConvexDomain_cube (z i) R
  have hWne : W.Nonempty := ⟨w, PoincareForms.center_mem_cube w hWpos⟩
  have hQne (i : ι) : (Q i).Nonempty := ⟨z i, PoincareForms.center_mem_cube (z i) hRpos⟩
  obtain ⟨Y', hY'm, hY'⟩ := exists_jointlyMeasurable_signedWeightedAdjointGradient hWdom.isOpen
    hWdom.isBoundedDomain.isBounded hWne ha hc transposed p q
  choose Yi hYim hYi using fun i => exists_jointlyMeasurable_signedWeightedAdjointGradient
    (hQdom i).isOpen (hQdom i).isBoundedDomain.isBounded (hQne i) ha
    (fun ω => IsCGData.restrict_domain (hc ω) (hQdom i).isOpen (hsub i)) transposed p q
  have hparent (ω : Ω) := hY' ω (φ ω) (g ω) (hmin ω).1 (hmin ω).2
  have hchild (i : ι) (ω : Ω) := hYi i ω (φi i ω) (gi i ω) (hmini i ω).1 (hmini i ω).2
  refine ⟨aW, bW, mW, aR, bR, mR, hAW, hBR, φ, g, φi, gi, Y', Yi, hY'm, hYim, hparent,
    hchild, hmin, hmini, ?_⟩
  intro Y
  constructor
  · refine Finset.measurable_sum _ fun i _ => ?_
    have hm := (hYim i).indicator ((hQdom i).isOpen.measurableSet.preimage measurable_snd)
    exact hm
  · let Z (ω : Ω) (x : PDE.Vec d) := ∑ i, (Q i).indicator (fun y =>
      weightedAdjointGradient (cι ω y) (p + (φi i ω).grad y) (q + gi i ω y)) x
    let Z' (ω : Ω) (x : PDE.Vec d) :=
      weightedAdjointGradient (cι ω x) (p + (φ ω).grad x) (q + g ω x)
    have hsame (ω : Ω) : (⨍ x in W, PDE.vecEuclideanNorm (Y ω x - Y' ω x) ^ 2) =
        ⨍ x in W, PDE.vecEuclideanNorm (Z ω x - Z' ω x) ^ 2 := by
      rw [setAverage_eq, setAverage_eq]
      congr 1
      have hi (i : ι) := (ae_restrict_iff' (hQdom i).isOpen.measurableSet).mp (hchild i ω)
      have hiW (i : ι) := ae_mono (Measure.restrict_le_self (μ := volume) (s := W)) (hi i)
      refine integral_congr_ae ?_
      filter_upwards [hparent ω, ae_all_iff.2 hiW] with x hx hxi
      rw [hx]
      congr 3
      apply Finset.sum_congr rfl
      intro i _
      by_cases hmem : x ∈ Q i
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, hxi i hmem]
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
    simp_rw [hsame]
    exact hgap

end IsotropicDrift.Foundations
