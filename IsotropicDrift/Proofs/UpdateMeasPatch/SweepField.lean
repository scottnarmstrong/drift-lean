/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Foundations.MeasFields.DirichletDomains
import IsotropicDrift.Foundations.MeasFields.OpenFamily
import IsotropicDrift.Proofs.UpdateMeasurable.KitBridge
import IsotropicDrift.Proofs.UpdateMeasPatch.LiftField
import IsotropicDrift.Proofs.UpdateMeasPatch.RandomOpenField

/-!
# The sweep potential for the canonical active union is a measurable random field

`p.sweep` produces the skew potential `Θ[J]` on `B = B_ρ(x₀)`; outside `B` the kit's `sweepTheta`
is unspecified.  Its first Borel clause says that the local integrals of `Θ` are Borel in the data
`(U, V, x₀, ρ, outward, J)` when the prescribed union is the canonical active union of the data
(Section 8).  We show that `1_B Θ` is then a measurable random matrix field when the data depend
measurably on a parameter (Section 11).  The union prescribed in `l.patch` is treated
in `PrescribedSweep.lean`.
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Proofs.UpdateMeasurable

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The data `(U, V, x₀, ρ, outward-or-inward, J)` of the sweep operators. -/
abbrev SweepData (d : ℕ) : Type :=
  Set (Label d) × Set (Label d) × PDE.Vec d × ℝ × (Unit ⊕ ℝ) × (PDE.Vec d → PDE.Vec d)

/-- The σ-algebra of the data of the sweep operators (as in `SweepSpec`). -/
noncomputable abbrev sweepSigma (d : ℕ) : MeasurableSpace (SweepData d) :=
  MeasurableSpace.prod ballsSigma (MeasurableSpace.prod ballsSigma (MeasurableSpace.prod
    inferInstance (MeasurableSpace.prod inferInstance (MeasurableSpace.prod inferInstance
      (fieldsSigma (Fin d))))))

/-- The sweep potential of an admissible current has integrable entries on `B`. -/
theorem integrableOn_sweepTheta {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    (hSweep : SweepSpec κ p kit.sweepQ kit.sweepTheta) (hstand : κ.Standing p) {n : ℕ}
    {Us Vs : Set (Label d)} (hpair : IsIncreasingPairBalls p n Us Vs) {x₀ : PDE.Vec d} {ρ : ℝ}
    {VA : Set (PDE.Vec d)} {J : PDE.Vec d → PDE.Vec d}
    (hin : SweepInput Us Vs x₀ ρ SweepDomain.outward VA J) (i j : Fin d) :
    IntegrableOn (fun x => kit.sweepTheta n Us Vs x₀ ρ SweepDomain.outward VA J x i j)
      (eBall x₀ ρ) volume := by
  obtain ⟨DQ, DΘ, -, -, hΘ, -⟩ :=
    ((hSweep hstand n).1 Us Vs hpair x₀ ρ SweepDomain.outward VA).1 J hin
  have : IsFiniteMeasure (volume.restrict (eBall x₀ ρ)) :=
    isFiniteMeasure_restrict.2 (isBounded_eBall _ _).measure_lt_top.ne
  have hd : 0 < d := Fin.pos i
  exact (hΘ.1 i j).integrable (by exact_mod_cast (show 1 ≤ 2 * d by omega))

/-- **The cut-off sweep potential for the canonical active union is a measurable random matrix
field.** -/
theorem measMatField_sweepActive {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    (hSweep : SweepSpec κ p kit.sweepQ kit.sweepTheta) (hstand : κ.Standing p) {n : ℕ}
    {Us Vs : Ω → Set (Label d)} (hUs : Measurable[mΩ, ballsSigma] Us)
    (hVs : Measurable[mΩ, ballsSigma] Vs) {x₀ : Ω → PDE.Vec d} (hx₀ : Measurable x₀)
    {ρ : Ω → ℝ} (hρ : Measurable ρ) {J : Ω → PDE.Vec d → PDE.Vec d} (hJ : MeasVecField J)
    (hpair : ∀ ω, IsIncreasingPairBalls p n (Us ω) (Vs ω))
    (hin : ∀ ω, SweepInput (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward
      (activeUnion (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward (J ω)) (J ω)) :
    MeasMatField (fun ω x => (eBall (x₀ ω) (ρ ω)).indicator
      (kit.sweepTheta n (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward
        (activeUnion (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward (J ω)) (J ω)) x) := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω0⟩⟩
  · exact fun i j => ⟨fun ω => (hΩ.false ω).elim, fun E _ _ => measurable_of_empty _⟩
  have hBor := ((hSweep hstand n).2).1.2
  have hΦ : Measurable[mΩ, sweepSigma d] fun ω =>
      ((Us ω, Vs ω, x₀ ω, ρ ω, Sum.inl (), fun y => J ω y) : SweepData d) :=
    Measurable.prodMk hUs (Measurable.prodMk hVs (Measurable.prodMk hx₀ (Measurable.prodMk hρ
      (Measurable.prodMk measurable_const (measurable_fieldsSigma_fin hJ)))))
  have hΘm : ∀ i j : Fin d, ∀ E : Set (PDE.Vec d), MeasurableSet E → Bornology.IsBounded E →
      Measurable fun ω => ∫ x in E, kit.sweepTheta n (Us ω) (Vs ω) (x₀ ω) (ρ ω)
        SweepDomain.outward (activeUnion (Us ω) (Vs ω) (x₀ ω) (ρ ω) SweepDomain.outward (J ω))
          (J ω) x i j := by
    intro i j E hE hb
    exact measurable_integral_of_isBorelIn hBor hΦ
      (fun ω => And.intro (hpair ω) (hin ω)) hE hb (i, j)
  intro i j
  refine (measField_indicator_randomOpen (U := fun ω => eBall (x₀ ω) (ρ ω))
    (measOpenSet_eBall hx₀ hρ)
    (fun ω => integrableOn_sweepTheta hSweep hstand (hpair ω) (hin ω) i j) (hΘm i j)).congr
    fun ω => Filter.Eventually.of_forall fun x => ?_
  beta_reduce
  by_cases hx : x ∈ eBall (x₀ ω) (ρ ω)
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    rfl

end IsotropicDrift.Proofs.UpdateMeasPatch

end
