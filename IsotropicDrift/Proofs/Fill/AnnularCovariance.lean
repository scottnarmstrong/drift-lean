/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.NeumannCovariance
public import IsotropicDrift.Proofs.Fill.AnnularL2Step
import PDEFoundation.Sobolev.H1.Mean

/-!
# Covariance of the unanchored annular field step

The annular potential and the cutoff gradient use the same spatial
action. Their product transports on the annulus and vanishes off it.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Neumann

variable {d : ℕ} {O : Mat d}
variable (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)

/-- The unanchored annular field step commutes with the action on the
square-integrable domain. -/
theorem annularFillL2Step_act (hd : 2 ≤ d) (c : Vec d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {U : Set (Vec d)} (hAU : roundAnnulus c a b ⊆ U)
    (ξ : Vec d → ℝ) (hOff : ∀ x ∉ roundAnnulus c a b, classicalGradient ξ x = 0)
    {Y : Vec d → Vec d} (hY : VecMemLp 2 U Y) :
    let e := fillAction hO z
    let V := annularFillL2Step hd c ha hab ξ none Y
    let W := annularFillL2Step hd (e c) ha hab (actScalar O z ξ) none (actVec O z Y)
    W =ᵐ[volumeOn (e '' U)] actVec O z V := by
  intro e V W
  let A := roundAnnulus c a b
  let A' := roundAnnulus (e c) a b
  let P := annularNegativePotentialL2 hd c ha hab Y
  let P' := annularNegativePotentialL2 hd (e c) ha hab (actVec O z Y)
  have hA : e '' A = A' := fillAction_roundAnnulus hO z c a b
  have hY₀ : GradMemLpOn A 2 Y := fun i =>
    (hY i).mono_measure (Measure.restrict_mono_set volume hAU)
  have hY₁ : GradMemLpOn A' 2 (actVec O z Y) := hA ▸ fillAction_memLp_field hO z hY₀
  have hPP : P' =ᵐ[volumeOn A'] actScalar O z P := by
    change annularNegativePotentialL2 hd (e c) ha hab (actVec O z Y) =ᵐ[volumeOn A']
      actScalar O z (annularNegativePotentialL2 hd c ha hab Y)
    rw [annularNegativePotentialL2, annularNegativePotentialL2, dite_eq_left hY₀, dite_eq_left hY₁]
    have h := annularFluxPotential_act hO z hd c ha hab hY₀ hY₁
    filter_upwards [h] with x hx
    exact congrArg Neg.neg hx
  have hPP' : ∀ᵐ x ∂volumeOn A, P' (e x) = P x := by
    have hh := (fillAction_ae_iff hO z A (fun x => P' x = actScalar O z P x)).mp (hA.symm ▸ hPP)
    filter_upwards [hh] with x hx
    exact hx.trans (fillAction_actScalar hO z P x)
  have hP : ∀ᵐ x ∂volumeOn U, x ∈ A → P' (e x) = P x := by
    have hm : MeasurableSet A := (isOpen_roundAnnulus c a b).measurableSet
    apply (ae_restrict_iff' hm).mp
    rwa [Measure.restrict_restrict_of_subset hAU]
  apply (fillAction_ae_iff hO z U (fun x => W x = actVec O z V x)).mpr
  filter_upwards [hP] with x hx
  rw [fillAction_actVec]
  change (1 - actScalar O z ξ (e x)) • actVec O z Y (e x) +
      P' (e x) • classicalGradient (actScalar O z ξ) (e x) =
    matVecMul O ((1 - ξ x) • Y x + P x • classicalGradient ξ x)
  rw [fillAction_actScalar, fillAction_actVec, fillAction_classicalGradient]
  let T := Matrix.toLin' O
  change (1 - ξ x) • T (Y x) + P' (e x) • T (classicalGradient ξ x) =
    T ((1 - ξ x) • Y x + P x • classicalGradient ξ x)
  rw [map_add, map_smul, map_smul]
  by_cases hm : x ∈ A
  · rw [hx hm]
  · rw [hOff x hm, map_zero, smul_zero, smul_zero]

end IsotropicDrift.Construction

end
