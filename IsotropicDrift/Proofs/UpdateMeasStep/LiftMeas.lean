/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Proofs.UpdateMeasurable.KitBridge
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Foundations.MeasFields.Integrals

/-!
# The lift `L_A` of a measurable random datum is a measurable random vector field (Section 11)

`p.clearing(i)` (`LiftSpec`) says the lift is *Borel in its data* `(balls, x_*, R, g)`: all local
integrals of `lift Bs xs R k g` are measurable functions of the datum for the σ-algebra
`liftSigma` (counting σ-algebra of the balls, the Borel sets for `x_*`, `R`, local integrals for
the field `g`).  If the random balls, centre and radius are measurable and the datum `g ω` has a
measurable version, the lift is a measurable random vector field.

* `hasMeasVersion_lift_fixedGen`: for a generation `k` which does not depend on the parameter;
* `hasMeasVersion_lift_randomGen`: for a measurable random generation.

The lift reads the datum only on `A ∖ K` (a.e.-class clause of `LiftSpec`), so the datum may be
replaced there by a measurable version which is junk off `A ∖ K`.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Proofs.UpdateMeasurable
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)

/-- `L^{4d}(ℝ^d)`-membership of all components gives local integrability. -/
theorem locallyIntegrable_of_vecMemLp_univ (hd : 0 < d) {F : PDE.Vec d → PDE.Vec d}
    (h : VecMemLp (4 * d : ℕ) Set.univ F) (j : Fin d) :
    LocallyIntegrable (fun x => F x j) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hp : (1 : ℝ≥0∞) ≤ ((4 * d : ℕ) : ℝ≥0∞) := by
    have : (1 : ℕ) ≤ 4 * d := by omega
    exact_mod_cast this
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h' : MemLp (fun x => F x j) ((4 * d : ℕ) : ℝ≥0∞) (volume.restrict K) :=
    (h j).mono_measure (Measure.restrict_mono (subset_univ K) le_rfl)
  exact memLp_one_iff_integrable.1 (h'.mono_exponent hp)

/-- **The lift of a measurable random datum, for a fixed generation.** -/
theorem hasMeasVersion_lift_fixedGen {κ : KitConstants d} (hKit : LiftSpec κ p kit.lift)
    (hstand : κ.Standing p) (hd : 0 < d) {n k : ℕ} {Bs : Ω → Set (Label d)}
    (hBs : Measurable[_, ballsSigma] Bs) {c : Ω → PDE.Vec d} {R : Ω → ℝ} (hc : Measurable c)
    (hR : Measurable R) {g g' : Ω → PDE.Vec d → ℝ} (hg' : HasMeasVersion volume g')
    (hfix : ∀ ω, IsFixedObstacleBalls p n (Bs ω))
    (hclear : ∀ ω, ClearHyp p n (Bs ω) (c ω) (R ω) k)
    (hdom : ∀ ω, ClearDomain (obstacleSet (Bs ω)) (c ω) (R ω) (g ω))
    (hgg' : ∀ ω, g ω =ᵐ[volume.restrict (clearA (c ω) (R ω) \ obstacleSet (Bs ω))] g' ω) :
    HasMeasVersion volume (fun ω => kit.lift (Bs ω) (c ω) (R ω) k (g ω)) := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω0⟩⟩
  · exact ⟨fun q => (hΩ.false q.1).elim, measurable_of_empty _, fun ω => (hΩ.false ω).elim⟩
  have hdom' : ∀ ω, ClearDomain (obstacleSet (Bs ω)) (c ω) (R ω) (g' ω) := fun ω =>
    ⟨(hdom ω).1.ae_eq (hgg' ω), by rw [← (hdom ω).2]; exact (integral_congr_ae (hgg' ω)).symm⟩
  have hBorel := ((hKit hstand n (Bs ω0) (hfix ω0) (c ω0) (R ω0) k (hclear ω0)).2.2.2.2.2) n k
  have hΦ : @Measurable Ω (Set (Label d) × PDE.Vec d × ℝ × (PDE.Vec d → Unit → ℝ)) _
      (liftSigma (d := d)) (fun ω => (Bs ω, c ω, R ω, fun y _ => g' ω y)) := by
    let _ : MeasurableSpace (Set (Label d)) := ballsSigma
    let _ : MeasurableSpace (PDE.Vec d → Unit → ℝ) := fieldsSigma Unit
    refine hBs.prodMk (hc.prodMk (hR.prodMk ?_))
    refine measurable_comap_iff.2 ?_
    refine measurable_pi_iff.2 fun E => measurable_pi_iff.2 fun _ => ?_
    exact (hg'.restrict E.1).measurable_integral
  have hmem : ∀ ω, (Bs ω, c ω, R ω, fun y (_ : Unit) => g' ω y) ∈
      {a : Set (Label d) × PDE.Vec d × ℝ × (PDE.Vec d → Unit → ℝ) |
        ∃ Bs', a.1 = Bs' ∧ IsFixedObstacleBalls p n Bs' ∧ ClearHyp p n Bs' a.2.1 a.2.2.1 k ∧
          ClearDomain (obstacleSet Bs') a.2.1 a.2.2.1 (fun x => a.2.2.2 x ())} := fun ω =>
    ⟨Bs ω, rfl, hfix ω, hclear ω, hdom' ω⟩
  have hli : ∀ ω (j : Fin d), LocallyIntegrable
      (fun x => kit.lift (Bs ω) (c ω) (R ω) k (g' ω) x j) volume := fun ω j =>
    locallyIntegrable_of_vecMemLp_univ hd
      ((hKit hstand n (Bs ω) (hfix ω) (c ω) (R ω) k (hclear ω)).1 (g' ω) (hdom' ω)).1 j
  have hfield : MeasVecField (fun ω x => kit.lift (Bs ω) (c ω) (R ω) k (g' ω) x) := fun j =>
    measField_of_isBorelIn (ι := Fin d) hBorel hΦ hmem j (hli · j)
  refine hfield.hasMeasVersion.congr fun ω => ?_
  exact ((hKit hstand n (Bs ω) (hfix ω) (c ω) (R ω) k (hclear ω)).2.2.1 (g ω) (g' ω)
    (hdom ω) (hdom' ω) (hgg' ω)).symm

/-- **The lift of a measurable random datum, for a measurable random generation.** -/
theorem hasMeasVersion_lift_randomGen {κ : KitConstants d} (hKit : LiftSpec κ p kit.lift)
    (hstand : κ.Standing p) (hd : 0 < d) {n : ℕ} {k : Ω → ℕ} (hk : Measurable k)
    {Bs : Ω → Set (Label d)} (hBs : Measurable[_, ballsSigma] Bs) {c : Ω → PDE.Vec d}
    {R : Ω → ℝ} (hc : Measurable c) (hR : Measurable R) {g g' : Ω → PDE.Vec d → ℝ}
    (hg' : HasMeasVersion volume g')
    (hfix : ∀ ω, IsFixedObstacleBalls p n (Bs ω))
    (hclear : ∀ ω, ClearHyp p n (Bs ω) (c ω) (R ω) (k ω))
    (hdom : ∀ ω, ClearDomain (obstacleSet (Bs ω)) (c ω) (R ω) (g ω))
    (hgg' : ∀ ω, g ω =ᵐ[volume.restrict (clearA (c ω) (R ω) \ obstacleSet (Bs ω))] g' ω) :
    HasMeasVersion volume (fun ω => kit.lift (Bs ω) (c ω) (R ω) (k ω) (g ω)) := by
  refine HasMeasVersion.of_param_cover (T := fun m => k ⁻¹' {m})
    (fun m => hk (measurableSet_singleton m)) (fun ω => ⟨k ω, rfl⟩) fun m => ?_
  have hkm : ∀ ω : k ⁻¹' {m}, k ω = m := fun ω => ω.2
  have := hasMeasVersion_lift_fixedGen p kit hKit hstand hd (n := n) (k := m)
    (Bs := fun ω : k ⁻¹' {m} => Bs ω) (hBs.comp measurable_subtype_coe)
    (c := fun ω : k ⁻¹' {m} => c ω) (R := fun ω : k ⁻¹' {m} => R ω)
    (hc.comp measurable_subtype_coe) (hR.comp measurable_subtype_coe)
    (g := fun ω : k ⁻¹' {m} => g ω) (g' := fun ω : k ⁻¹' {m} => g' ω) (hg'.subtype _)
    (fun ω => hfix ω) (fun ω => by have h := hclear ω.1; rwa [hkm ω] at h) (fun ω => hdom ω)
    (fun ω => hgg' ω)
  refine this.congr fun ω => Eventually.of_forall fun x => ?_
  simp only [hkm ω]

end IsotropicDrift.Proofs.UpdateMeasStep

end
