/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrPremisesA.TileDatum
public import IsotropicDrift.Proofs.ContrPremisesA.EnvLaw
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.Probability.Independence.Basic

/-!
# Identical law and independence of the centred stage data

`p.contraction.step`, Step 3(a) (Section 10): the centred data of the stage
coefficients `a_n^{∂Q}` on cubes of side `R ≥ r_n` at integer centers have identical law, by
stationarity and (H1) with the covariance of Definition `d.face`; and those on cubes at
`ℓ^∞`-distance `64 R` are independent, by (A3), as their windows `Q^{(15 r_n)}` are at distance
at least `64 R - 30 r_n > 3^{m_n}`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- The centred datum of the stage coefficient of the cube of side `R` centred at `y`. -/
@[expose] noncomputable def tileDatum (p : ConstructionParams d) (run : Run d) (n : ℕ)
    (y : PDE.Vec d) (R : ℝ) (ω : Realization d) :=
  centeredCoefficientDatum y R (tileCoeff p run n y R ω)

/-- Integer translation moves the datum: the datum of the cube centred at `y + z` is the
datum of the cube centred at `y` for the translated realization. -/
theorem tileDatum_shift {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hInd : InductionHypothesis p kit P X run n) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (z : Fin d → ℤ) (R : ℝ) :
    tileDatum p run n (latticePoint z) R ω = tileDatum p run n 0 R (ω.shift z) := by
  have hc := tileCoeff_shift hInd hω z 0 R
  have hfun : (fun x => tileCoeff p run n (latticePoint z) R ω (latticePoint z + x)) =
      fun x => tileCoeff p run n 0 R (ω.shift z) (0 + x) := by
    funext x
    simp only [hc, zero_add, add_comm x]
  unfold tileDatum centeredCoefficientDatum
  rw [hfun]

/-- Identical law of the centred stage data at integer centers (stationarity and (H1)). -/
theorem identDistrib_tileDatum {Ω : Type*} [MeasurableSpace Ω] {p : ConstructionParams d}
    {kit : Kit d} {P : Measure Ω} {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n)
    (hLam : 1 ≤ p.Lam)
    (hwidth : ∀ H, IsAdmissibleHierarchy p.S n H → ∀ β ∈ H,
      p.K.rSep * β.radius ≤ p.S.r n ∧ β.radius ≤ p.S.r n)
    (hlocal : ∀ H, IsAdmissibleHierarchy p.S n H → ∀ (Pend : Set (PendingEntry d))
      (V : Set (PDE.Vec d)), ∀ u ∈ V, (u ∈ pendingMaterial (holeSet H) Pend ↔
        u ∈ pendingMaterial (holeSet (labelsMeeting (thicken (3 * p.S.r n) V) H))
          (pendingMeeting (thicken (3 * p.S.r n) V) Pend)))
    (hpend : ∀ {Ω : Type} [MeasurableSpace Ω]
      (H : Ω → Set (Label d)) (Q : Ω → Set (PendingEntry d)),
      (∀ ω, IsAdmissibleHierarchy p.S n (H ω)) → (∀ ω, (H ω).Finite) →
      (∀ E : Set (Label d), MeasurableSet E → Measurable fun ω => (H ω ∩ E).encard) →
      (∀ E : Set (PendingEntry d), MeasurableSet E → Measurable fun ω => (Q ω ∩ E).encard) →
      MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ pendingMaterial (holeSet (H q.1)) (Q q.1)})
    (hEnv : IsRandomEnvironment a bs) (hSt : Stationarity P a bs)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {R : ℝ} (hR : 0 < R) (w : Fin d → ℤ) :
    IdentDistrib (fun ω => tileDatum p run n (latticePoint w) R (realize a bs ω))
      (fun ω => tileDatum p run n 0 R (realize a bs ω)) P P := by
  obtain ⟨-, Ψ, -, hΨ, -, hΨe⟩ := exists_tile_datum_factors hRun hInd hLam hwidth hlocal hpend
    (0 : PDE.Vec d) hR
  have h := identDistrib_shift_of_univ_factor hEnv hSt hReal hΨ
    (T := fun ω => tileDatum p run n 0 R ω) (fun ω => hΨe ω) w
  have hae : (fun ω => tileDatum p run n (latticePoint w) R (realize a bs ω)) =ᵐ[P]
      fun ω => tileDatum p run n 0 R ((realize a bs ω).shift w) :=
    hReal.mono fun ω hω => tileDatum_shift hInd hω w R
  exact (IdentDistrib.of_ae_eq (h.aemeasurable_fst.congr hae.symm) hae).trans h

/-- Independence of the centred stage data on separated cubes (A3). -/
theorem indepFun_tileDatum {Ω : Type*} [MeasurableSpace Ω] {p : ConstructionParams d}
    {kit : Kit d} {P : Measure Ω} {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n)
    (hLam : 1 ≤ p.Lam)
    (hwidth : ∀ H, IsAdmissibleHierarchy p.S n H → ∀ β ∈ H,
      p.K.rSep * β.radius ≤ p.S.r n ∧ β.radius ≤ p.S.r n)
    (hlocal : ∀ H, IsAdmissibleHierarchy p.S n H → ∀ (Pend : Set (PendingEntry d))
      (V : Set (PDE.Vec d)), ∀ u ∈ V, (u ∈ pendingMaterial (holeSet H) Pend ↔
        u ∈ pendingMaterial (holeSet (labelsMeeting (thicken (3 * p.S.r n) V) H))
          (pendingMeeting (thicken (3 * p.S.r n) V) Pend)))
    (hpend : ∀ {Ω : Type} [MeasurableSpace Ω]
      (H : Ω → Set (Label d)) (Q : Ω → Set (PendingEntry d)),
      (∀ ω, IsAdmissibleHierarchy p.S n (H ω)) → (∀ ω, (H ω).Finite) →
      (∀ E : Set (Label d), MeasurableSet E → Measurable fun ω => (H ω ∩ E).encard) →
      (∀ E : Set (PendingEntry d), MeasurableSet E → Measurable fun ω => (Q ω ∩ E).encard) →
      MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ pendingMaterial (holeSet (H q.1)) (Q q.1)})
    (hIndep : ∀ U V : Set (PDE.Vec d), IsOpen U → IsOpen V →
      (∃ r : ℝ, (3 : ℝ) ^ p.S.m n < r ∧ ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y) →
      Indep (fieldSigma a bs (p.S.m n) U) (fieldSigma a bs (p.S.m n) V) P)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {R : ℝ} (hrR : p.S.r n ≤ R) (y y' : PDE.Vec d)
    (hsep : ∀ x ∈ cube y R, ∀ x' ∈ cube y' R, 64 * R ≤ dist x x') :
    IndepFun (fun ω => tileDatum p run n y R (realize a bs ω))
      (fun ω => tileDatum p run n y' R (realize a bs ω)) P := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hR : 0 < R := hr.trans_le hrR
  obtain ⟨D, -, hDm, -, hDe, -⟩ := exists_tile_datum_factors hRun hInd hLam hwidth hlocal hpend y hR
  obtain ⟨D', -, hDm', -, hDe', -⟩ := exists_tile_datum_factors hRun hInd hLam hwidth hlocal hpend
    y' hR
  have hopen (z : PDE.Vec d) : IsOpen (thicken (15 * p.S.r n) (cube z R)) := by
    have hu : thicken (15 * p.S.r n) (cube z R) =
        cube z R ∪ ⋃ u ∈ cube z R, Metric.ball u (15 * p.S.r n) := by
      ext x
      simp only [thicken, mem_union, mem_ofPred_eq, mem_iUnion, exists_prop, Metric.mem_ball]
    rw [hu]
    exact (Foundations.PoincareForms.isOpen_cube z R).union
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hI := hIndep _ _ (hopen y) (hopen y')
    ⟨64 * R - 30 * p.S.r n, by
      have : (3 : ℝ) ^ p.S.m n = p.S.r n := rfl
      rw [this]
      linarith only [hrR, hr], by
      intro x hx x' hx'
      have key : ∀ (z : PDE.Vec d) (x : PDE.Vec d), x ∈ thicken (15 * p.S.r n) (cube z R) →
          ∃ u ∈ cube z R, dist x u ≤ 15 * p.S.r n := by
        rintro z x (hx | ⟨u, hu, hxu⟩)
        · exact ⟨x, hx, by simp only [dist_self]; linarith only [hr]⟩
        · exact ⟨u, hu, hxu.le⟩
      obtain ⟨u, hu, hxu⟩ := key y x hx
      obtain ⟨u', hu', hxu'⟩ := key y' x' hx'
      have h1 := hsep u hu u' hu'
      have h2 := dist_triangle4 u x x' u'
      rw [dist_comm u x] at h2
      rw [dist_comm x' u'] at h2
      linarith only [h1, h2, hxu, hxu', dist_comm u' x']⟩
  have h2 : IndepFun D D' P :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hDm.comap_le) hDm'.comap_le
  exact h2.congr (hReal.mono fun ω hω => hDe ω hω) (hReal.mono fun ω hω => hDe' ω hω)

end IsotropicDrift.Construction

end
