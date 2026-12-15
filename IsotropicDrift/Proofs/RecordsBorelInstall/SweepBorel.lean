/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Proofs.UpdateMeasurable.KitBridge

/-!
# The Borel clause of `p.sweep`(iv) along a measurable family of inward data (Section 13, Section 8)

The skew primitive `𝐏_γ = Θ` of an installed group is `kit.sweepTheta` applied to the datum
`(𝒰, 𝒱, x_γ, 1.50 R, inward 1.8 R, J)` with the canonical active union.  For a family of data
`ω ↦ (Us ω, Vs ω, x₀ ω, ρ ω, r ω, J ω)` which is measurable (ball configurations for `ballsSigma`,
the field `J` for `fieldsSigma`) and admissible on an event `T`, the local integrals of the
output over bounded Borel sets are measurable on `T`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift IsotropicDrift.Construction PDE
open IsotropicDrift.Proofs.UpdateMeasurable

variable {d : ℕ}

/-- **The Borel clause of `p.sweep`(iv) for a measurable family of inward data.** -/
theorem measurable_integral_sweepTheta_inward {κ : KitConstants d} {p : ConstructionParams d}
    {kit : Kit d} (hp : κ.Standing p) (hkit : SweepSpec κ p kit.sweepQ kit.sweepTheta) (n : ℕ)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (Us Vs : Ω → Set (Label d))
    (hUs : Measurable[mΩ, ballsSigma] Us) (hVs : Measurable[mΩ, ballsSigma] Vs)
    (x₀ : Ω → Vec d) (hx₀ : Measurable x₀) (ρ : Ω → ℝ) (hρ : Measurable ρ)
    (r : Ω → ℝ) (hr : Measurable r) (J : Ω → Vec d → Vec d)
    (hJ : ∀ E : Set (Vec d), MeasurableSet E → Bornology.IsBounded E → ∀ k : Fin d,
      Measurable fun ω => ∫ x in E, J ω x k)
    (hadm : ∀ ω, IsIncreasingPairBalls p n (Us ω) (Vs ω) ∧
      SweepInput (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω))
        (activeUnion (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω)) (J ω)) (J ω))
    {E : Set (Vec d)} (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) (a b : Fin d) :
    Measurable fun ω => ∫ x in E, kit.sweepTheta n (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω))
      (activeUnion (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω)) (J ω)) (J ω) x a b := by
  obtain ⟨⟨-, hΘ⟩, -⟩ := (hkit hp n).2
  have hloc : Measurable fun ω => localIntegrals (Set.univ : Set (Vec d)) (J ω) :=
    measurable_pi_iff.2 fun E => measurable_pi_iff.2 fun k => hJ E.1 E.2.1 E.2.2.1 k
  have hJm : Measurable[mΩ, fieldsSigma (Fin d)] J := by
    refine Measurable.of_comap_le ?_
    unfold fieldsSigma
    rw [MeasurableSpace.comap_comp]
    exact hloc.comap_le
  have hrr : Measurable fun ω => (Sum.inr (r ω) : Unit ⊕ ℝ) := measurable_inr.comp hr
  have hΦ := hUs.prodMk (hVs.prodMk (hx₀.prodMk (hρ.prodMk (hrr.prodMk hJm))))
  exact measurable_integral_of_isBorelIn hΘ hΦ (fun ω => hadm ω) hE hEb (a, b)

end IsotropicDrift.Proofs.RecordsBorelInstall

end
