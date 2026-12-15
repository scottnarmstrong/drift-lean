/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelInstall.SweepBorel
public import IsotropicDrift.Proofs.RecordsBorelInstall.RandomOpen
import IsotropicDrift.Foundations.MeasFields.OpenFamily
import IsotropicDrift.Foundations.MeasFields.DirichletDomains

/-!
# A jointly measurable version of the skew primitive `𝐏_γ` on `B_{1.50 R}(x_γ)` (Section 13)

`Θ = kit.sweepTheta` is only specified on the ball `B = B_ρ(x₀)` (`p.sweep`(i)–(iii): it is
`W^{1,2d}(B)`).  Combining the Borel clause `p.sweep`(iv) along a measurable family of inward
data (`SweepBorel.lean`) with the version lemma on a random open set (`RandomOpen.lean`), the
output has a jointly measurable version which agrees with it almost everywhere on `B`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift IsotropicDrift.Construction PDE IsotropicDrift.Foundations.MeasFields

variable {d : ℕ}

/-- The output `Θ` of `p.sweep` on an admissible datum is locally integrable on `B`. -/
theorem locallyIntegrableOn_sweepTheta_inward {κ : KitConstants d} {p : ConstructionParams d}
    {kit : Kit d} (hp : κ.Standing p) (hkit : SweepSpec κ p kit.sweepQ kit.sweepTheta) (n : ℕ)
    {Us Vs : Set (Label d)} {x₀ : Vec d} {ρ r : ℝ} {J : Vec d → Vec d}
    (hpair : IsIncreasingPairBalls p n Us Vs)
    (hin : SweepInput Us Vs x₀ ρ (.inward r) (activeUnion Us Vs x₀ ρ (.inward r) J) J)
    (a b : Fin d) :
    LocallyIntegrableOn (fun x => kit.sweepTheta n Us Vs x₀ ρ (.inward r)
      (activeUnion Us Vs x₀ ρ (.inward r) J) J x a b) (eBall x₀ ρ) := by
  obtain ⟨DQ, DΘ, -, -, hΘ, -⟩ :=
    ((hkit hp n).1 Us Vs hpair x₀ ρ (.inward r) (activeUnion Us Vs x₀ ρ (.inward r) J)).1 J hin
  have hfin : IsFiniteMeasure (volume.restrict (eBall x₀ ρ)) :=
    isFiniteMeasure_restrict.2 (isBounded_eBall x₀ ρ).measure_lt_top.ne
  have hp1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    have : (1 : ℕ) ≤ 2 * d := by have := a.pos; omega
    exact_mod_cast this
  exact IntegrableOn.locallyIntegrableOn ((hΘ.1 a b).integrable hp1)

open scoped Classical in
/-- **A jointly measurable version of `Θ` on the ball `B_ρ(x₀)`** along a measurable family of
admissible inward data. -/
theorem exists_measurable_sweepTheta_version {κ : KitConstants d} {p : ConstructionParams d}
    {kit : Kit d} (hp : κ.Standing p) (hkit : SweepSpec κ p kit.sweepQ kit.sweepTheta) (n : ℕ)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (Us Vs : Ω → Set (Label d))
    (hUs : Measurable[mΩ, ballsSigma] Us) (hVs : Measurable[mΩ, ballsSigma] Vs)
    (x₀ : Ω → Vec d) (hx₀ : Measurable x₀) (ρ : Ω → ℝ) (hρ : Measurable ρ)
    (r : Ω → ℝ) (hr : Measurable r) (J : Ω → Vec d → Vec d)
    (hJ : ∀ E : Set (Vec d), MeasurableSet E → Bornology.IsBounded E → ∀ k : Fin d,
      Measurable fun ω => ∫ x in E, J ω x k)
    (hadm : ∀ ω, IsIncreasingPairBalls p n (Us ω) (Vs ω) ∧
      SweepInput (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω))
        (activeUnion (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω)) (J ω)) (J ω)) :
    ∃ P : Ω × Vec d → Mat d, Measurable P ∧ ∀ ω,
      ∀ᵐ x ∂(volume.restrict (eBall (x₀ ω) (ρ ω))), P (ω, x) =
        kit.sweepTheta n (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω))
          (activeUnion (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω)) (J ω)) (J ω) x := by
  have hA : MeasOpenSet (fun ω => eBall (x₀ ω) (ρ ω)) := measOpenSet_eBall hx₀ hρ
  have hentry : ∀ a b : Fin d, ∃ G : Ω × Vec d → ℝ, Measurable G ∧ ∀ ω,
      ∀ᵐ x ∂(volume.restrict (eBall (x₀ ω) (ρ ω))), G (ω, x) =
        kit.sweepTheta n (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω))
          (activeUnion (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω)) (J ω)) (J ω) x a b := by
    intro a b
    refine exists_measurable_version_random_open (fun ω => eBall (x₀ ω) (ρ ω)) hA.isOpen
      hA.measurableSet_ratBox_subset _ (fun ω => ?_) fun a' b' => ?_
    · exact locallyIntegrableOn_sweepTheta_inward hp hkit n (hadm ω).1 (hadm ω).2 a b
    · exact Measurable.ite (hA.measurableSet_ratBox_subset a' b')
        (measurable_integral_sweepTheta_inward hp hkit n Us Vs hUs hVs x₀ hx₀ ρ hρ r hr J hJ hadm
          (measurableSet_ratBox a' b') (isCompact_ratBox a' b').isBounded a b) measurable_const
  choose G hGm hGF using hentry
  refine ⟨fun q => Matrix.of fun a b => G a b q, measurable_pi_iff.2 fun a =>
    measurable_pi_iff.2 fun b => hGm a b, fun ω => ?_⟩
  have : ∀ᵐ x ∂(volume.restrict (eBall (x₀ ω) (ρ ω))), ∀ a b : Fin d,
      G a b (ω, x) = kit.sweepTheta n (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω))
        (activeUnion (Us ω) (Vs ω) (x₀ ω) (ρ ω) (.inward (r ω)) (J ω)) (J ω) x a b :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun b => hGF a b ω
  filter_upwards [this] with x hx
  ext a b
  exact hx a b

end IsotropicDrift.Proofs.RecordsBorelInstall

end
