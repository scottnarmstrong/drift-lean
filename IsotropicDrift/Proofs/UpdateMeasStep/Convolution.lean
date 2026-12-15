/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Foundations.MeasFields.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Convolutions of a measurable random field with a Borel kernel (Section 11)

`x ↦ ∫ K(x - y) J(ω, y) dy` is a measurable function of `(ω, x)` for a Borel kernel `K` and a
field `J` with a jointly measurable version, *whatever the integrability* (the integral is the
junk value `0` where it diverges): the integrand is jointly measurable, and the integral depends
on `J ω` only through its almost-everywhere class.  This covers `∂_jΓ_S * 𝐉_ν`, `Φ_S * 𝐉_ν` and
`∇Γ_S * ∇·𝐉_ν`, for which `∇Γ_S` is the Borel function `fderiv`.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **A convolution with a Borel kernel of a field with a measurable version has a measurable
version.** -/
theorem hasMeasVersion_convolution {K : PDE.Vec d → ℝ} (hK : Measurable K)
    {J : Ω → PDE.Vec d → ℝ} (hJ : HasMeasVersion volume J) :
    HasMeasVersion volume (fun ω x => ∫ y, K (x - y) * J ω y) := by
  obtain ⟨G, hG, hGJ⟩ := hJ
  refine ⟨fun q => ∫ y, K (q.2 - y) * G (q.1, y), ?_, fun ω => ?_⟩
  · have h : Measurable fun r : (Ω × PDE.Vec d) × PDE.Vec d =>
        K (r.1.2 - r.2) * G (r.1.1, r.2) :=
      (hK.comp (measurable_snd.comp measurable_fst |>.sub measurable_snd)).mul
        (hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  · refine Eventually.of_forall fun x => ?_
    exact integral_congr_ae ((hGJ ω).mono fun y hy => by simp only [hy])

/-- `∂_j Γ_S` is a Borel function. -/
theorem measurable_dGammaS (kit : Kit d) (S : ℝ) (j : Fin d) :
    Measurable fun x => dGammaS kit S x j :=
  measurable_fderiv_apply_const ℝ (gammaS kit S) (PDE.basisVec j)

/-- The scaled mollifier of the kit is Borel if the mollifier is. -/
theorem measurable_mollifierScaled {Φ : PDE.Vec d → ℝ} (hΦ : Measurable Φ) (S : ℝ) :
    Measurable (mollifierScaled Φ S) :=
  (hΦ.comp (measurable_const_smul _)).const_mul _

end IsotropicDrift.Proofs.UpdateMeasStep

end
