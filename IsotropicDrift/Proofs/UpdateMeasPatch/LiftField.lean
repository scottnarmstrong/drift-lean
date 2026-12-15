/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Proofs.UpdateMeasurable.KitBridge
import IsotropicDrift.Proofs.UpdateMeasPatch.EventGlue

/-!
# The annular lifts `a_j` of `l.patch` are measurable random fields

The lift `L_A` of `p.clearing` is Borel in its data `(balls, x_*, R, g)` (`LiftSpec`, last clause).
If the balls, centre and radius of the annulus depend measurably on a parameter `ω`, the datum
`g ω` is a measurable random field and the generation `k ω` is a measurable natural number,
then `ω ↦ L_A(…)` is a measurable random vector field (Section 11).
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Proofs.UpdateMeasurable

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A measurable random scalar field is a measurable parameter for the field σ-algebra. -/
theorem measurable_fieldsSigma_unit {g : Ω → PDE.Vec d → ℝ} (hg : MeasField g) :
    Measurable[mΩ, fieldsSigma Unit] (fun ω => fun y (_ : Unit) => g ω y) := by
  have h : Measurable (fun ω => localIntegrals (Set.univ : Set (PDE.Vec d))
      (fun y (_ : Unit) => g ω y)) := by
    refine Measurable.of_eval fun E => Measurable.of_eval fun _ => ?_
    exact hg.measurable_setIntegral E.1 E.2.1 E.2.2.1
  unfold fieldsSigma
  rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 h

/-- A measurable random vector field is a measurable parameter for the field σ-algebra. -/
theorem measurable_fieldsSigma_fin {g : Ω → PDE.Vec d → PDE.Vec d} (hg : MeasVecField g) :
    Measurable[mΩ, fieldsSigma (Fin d)] (fun ω => fun y => g ω y) := by
  have h : Measurable (fun ω => localIntegrals (Set.univ : Set (PDE.Vec d))
      (fun y => g ω y)) := by
    refine Measurable.of_eval fun E => Measurable.of_eval fun i => ?_
    exact (hg i).measurable_setIntegral E.1 E.2.1 E.2.2.1
  unfold fieldsSigma
  rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 h

/-- Measurable random fields restrict to a measurable event of parameters. -/
theorem MeasField.restrictParam {g : Ω → PDE.Vec d → ℝ} (hg : MeasField g) (P : Set Ω) :
    MeasField (fun ω : P => g ω) :=
  ⟨fun ω => hg.locallyIntegrable ω, fun E hE hb =>
    (hg.measurable_setIntegral E hE hb).comp measurable_subtype_coe⟩

/-- **The lift is a measurable random field, for a fixed generation.** -/
theorem measVecField_lift_fixed {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    (hLift : LiftSpec κ p kit.lift) (hstand : κ.Standing p) {n k : ℕ}
    {Bs : Ω → Set (Label d)} (hBs : Measurable[mΩ, ballsSigma] Bs)
    {xs : Ω → PDE.Vec d} (hxs : Measurable xs) {R : Ω → ℝ} (hR : Measurable R)
    {g : Ω → PDE.Vec d → ℝ} (hg : MeasField g)
    (hfix : ∀ ω, IsFixedObstacleBalls p n (Bs ω)) (hcl : ∀ ω, ClearHyp p n (Bs ω) (xs ω) (R ω) k)
    (hdom : ∀ ω, ClearDomain (obstacleSet (Bs ω)) (xs ω) (R ω) (g ω)) :
    MeasVecField (fun ω x => kit.lift (Bs ω) (xs ω) (R ω) k (g ω) x) := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω0⟩⟩
  · exact fun i => ⟨fun ω => (hΩ.false ω).elim, fun E _ _ => measurable_of_empty _⟩
  have hborel := (hLift hstand n (Bs ω0) (hfix ω0) (xs ω0) (R ω0) k (hcl ω0)).2.2.2.2.2 n k
  intro i
  refine measField_of_isBorelIn (A := Set (Label d) × PDE.Vec d × ℝ × (PDE.Vec d → Unit → ℝ))
    (out := fun a x => kit.lift a.1 a.2.1 a.2.2.1 k (fun y => a.2.2.2 y ()) x) hborel
    (Φ := fun ω => (Bs ω, xs ω, R ω, fun y (_ : Unit) => g ω y))
    (Measurable.prodMk hBs (Measurable.prodMk hxs (Measurable.prodMk hR
      (measurable_fieldsSigma_unit hg)))) (fun ω => ⟨Bs ω, rfl, hfix ω, hcl ω, hdom ω⟩) i
    (fun ω => ?_)
  have h := ((hLift hstand n (Bs ω) (hfix ω) (xs ω) (R ω) k (hcl ω)).1 (g ω) (hdom ω)).1 i
  rw [Measure.restrict_univ] at h
  have hd : 0 < d := Fin.pos i
  exact h.locallyIntegrable (by exact_mod_cast (show 1 ≤ 4 * d by omega))

/-- **The lift is a measurable random field**, for a measurable generation `k ω`. -/
theorem hasMeasVersion_lift {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    (hLift : LiftSpec κ p kit.lift) (hstand : κ.Standing p) {n : ℕ}
    {Bs : Ω → Set (Label d)} (hBs : Measurable[mΩ, ballsSigma] Bs)
    {xs : Ω → PDE.Vec d} (hxs : Measurable xs) {R : Ω → ℝ} (hR : Measurable R)
    {k : Ω → ℕ} (hk : Measurable k) {g : Ω → PDE.Vec d → ℝ} (hg : MeasField g)
    (hfix : ∀ ω, IsFixedObstacleBalls p n (Bs ω))
    (hcl : ∀ ω, ClearHyp p n (Bs ω) (xs ω) (R ω) (k ω))
    (hdom : ∀ ω, ClearDomain (obstacleSet (Bs ω)) (xs ω) (R ω) (g ω)) :
    HasMeasVersion volume (fun ω x => kit.lift (Bs ω) (xs ω) (R ω) (k ω) (g ω) x) := by
  refine HasMeasVersion.of_param_cover (T := fun m => k ⁻¹' {m})
    (fun m => hk (measurableSet_singleton m)) (fun ω => ⟨k ω, rfl⟩) fun m => ?_
  have hmem : ∀ ω : (k ⁻¹' {m} : Set Ω), k ω.1 = m := fun ω => ω.2
  have h := measVecField_lift_fixed (Ω := (k ⁻¹' {m} : Set Ω)) hLift hstand (n := n) (k := m)
    (Bs := fun ω => Bs ω.1) (hBs.comp measurable_subtype_coe) (xs := fun ω => xs ω.1)
    (hxs.comp measurable_subtype_coe) (R := fun ω => R ω.1) (hR.comp measurable_subtype_coe)
    (g := fun ω => g ω.1) (MeasField.restrictParam hg _) (fun ω => hfix ω.1)
    (fun ω => by simpa [hmem ω] using hcl ω.1) (fun ω => hdom ω.1)
  refine h.hasMeasVersion.congr fun ω => Filter.Eventually.of_forall fun x => ?_
  simp only [hmem ω]

end IsotropicDrift.Proofs.UpdateMeasPatch

end
