/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrPremisesA.ChildData
public import IsotropicDrift.Proofs.ContrPremisesA.GluedRep
public import IsotropicDrift.Foundations.ContractionClaim.ChildGrid
import IsotropicDrift.Proofs.Contraction.Subadditivity
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Identical law and independence of the centred data of the children (premise (a))

`p.contraction.step`, Step 3(a) (Section 10): for the glued coefficient `c'` the
centred data of the children `Q_i` of side `R = 3^J ≥ r_n` have identical law and are independent
for children at sup-distance `64 R`. `c'` agrees with the glued stage coefficient on the
realization space, which has full measure; elsewhere it is the identity, so that `c'` is
a coefficient field on every realization.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace IsotropicDrift.Construction

open Foundations Foundations.ContractionClaim

variable {d : ℕ}

/-- The glued stage coefficient of the realization `X ω` on the realization space, and that of
the fixed realization `ω₀` of the realization space elsewhere (a null set), so that `gluedField`
is a coefficient field on every `ω`. -/
@[expose] noncomputable def gluedField (p : ConstructionParams d) (run : Run d) (n : ℕ)
    {ι : Type*} [Fintype ι] (z : ι → PDE.Vec d) (R : ℝ) (ω₀ : Realization d) {Ω : Type*}
    (X : Ω → Realization d) (ω : Ω) : PDE.Vec d → PDE.Mat d :=
  open scoped Classical in
  gluedTileCoeff p run n z R (if InRealizationSpace p.Lam (X ω) then X ω else ω₀)

theorem gluedField_of_mem {p : ConstructionParams d} {run : Run d} {n : ℕ}
    {ι : Type*} [Fintype ι] (z : ι → PDE.Vec d) (R : ℝ) (ω₀ : Realization d) {Ω : Type*}
    (X : Ω → Realization d) {ω : Ω} (h : InRealizationSpace p.Lam (X ω)) :
    gluedField p run n z R ω₀ X ω = gluedTileCoeff p run n z R (X ω) := by
  unfold gluedField
  simp [h]

theorem gluedField_of_notMem {p : ConstructionParams d} {run : Run d} {n : ℕ}
    {ι : Type*} [Fintype ι] (z : ι → PDE.Vec d) (R : ℝ) (ω₀ : Realization d) {Ω : Type*}
    (X : Ω → Realization d) {ω : Ω} (h : ¬ InRealizationSpace p.Lam (X ω)) :
    gluedField p run n z R ω₀ X ω = gluedTileCoeff p run n z R ω₀ := by
  unfold gluedField
  simp [h]

/-- On each child the glued coefficient is the stage coefficient of that child. -/
theorem gluedTileCoeff_eqOn {p : ConstructionParams d} {run : Run d} {n : ℕ}
    {ι : Type*} [Fintype ι] (z : ι → PDE.Vec d) {R : ℝ}
    (hdisj : Pairwise (Function.onFun Disjoint fun i => cube (z i) R)) (ω : Realization d)
    (i : ι) :
    EqOn (gluedTileCoeff p run n z R ω) (tileCoeff p run n (z i) R ω) (cube (z i) R) := by
  classical
  intro x hx
  unfold gluedTileCoeff
  rw [Finset.sum_eq_single i, Set.indicator_of_mem hx]
  · intro k _ hk
    exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hdisj hk) h hx) _
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The datum of a child of the glued coefficient is the datum of the stage tile. -/
theorem centeredCoefficientDatum_gluedTileCoeff {p : ConstructionParams d} {run : Run d}
    {n : ℕ} {ι : Type*} [Fintype ι] (z : ι → PDE.Vec d) {R : ℝ}
    (hdisj : Pairwise (Function.onFun Disjoint fun i => cube (z i) R)) (ω : Realization d)
    (i : ι) :
    centeredCoefficientDatum (z i) R (gluedTileCoeff p run n z R ω) =
      tileDatum p run n (z i) R ω := by
  classical
  have hmem (x : PDE.Vec d) (hx : x ∈ cube (0 : PDE.Vec d) R) : z i + x ∈ cube (z i) R := by
    simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo, Pi.add_apply,
      Pi.zero_apply] at hx ⊢
    exact fun j => ⟨by linarith only [(hx j).1], by linarith only [(hx j).2]⟩
  have hpt (x : PDE.Vec d) (hx : x ∈ cube (0 : PDE.Vec d) R) :
      gluedTileCoeff p run n z R ω (z i + x) = tileCoeff p run n (z i) R ω (z i + x) := by
    unfold gluedTileCoeff
    rw [Finset.sum_eq_single i, Set.indicator_of_mem (hmem x hx)]
    · intro k _ hk
      exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hdisj hk) h (hmem x hx)) _
    · exact fun h => (h (Finset.mem_univ _)).elim
  funext E
  unfold tileDatum centeredCoefficientDatum
  refine Prod.ext ?_ rfl
  ext j l
  simp only [restrictField, Matrix.of_apply]
  exact setIntegral_congr_fun E.2.1 fun x hx => by rw [hpt x (E.2.2.2 hx)]

section Laws

variable {Ω : Type*} [MeasurableSpace Ω] {p : ConstructionParams d} {kit : Kit d}
  {P : Measure Ω} {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
  {run : Run d} {n : ℕ} (ω₀ : Realization d)

private theorem gluedField_datum_ae {R : ℝ} (hR : 0 < R) (q : ℕ)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    (i : Fin d → Fin (2 * q + 1)) :
    (fun ω => centeredCoefficientDatum (childCenter 0 R q i) R
        (gluedField p run n (childCenter 0 R q) R ω₀ (realize a bs) ω)) =ᵐ[P]
      fun ω => tileDatum p run n (childCenter 0 R q i) R (realize a bs ω) := by
  have hdisj := (child_grid_tiles (0 : PDE.Vec d) hR q).2.1
  filter_upwards [hReal] with ω hω
  rw [gluedField_of_mem _ _ ω₀ _ hω]
  exact centeredCoefficientDatum_gluedTileCoeff _ hdisj _ i

/-- Identical law of the centred data of the children of the glued coefficient (premise (a),
by stationarity, (H1) and the covariance of Definition `d.face`). -/
theorem identDistrib_gluedField_datum
    (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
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
    {R : ℝ} {J : ℕ} (hRJ : R = (3 : ℝ) ^ J) (q : ℕ) (i j : Fin d → Fin (2 * q + 1)) :
    IdentDistrib
      (fun ω => centeredCoefficientDatum (childCenter 0 R q i) R
        (gluedField p run n (childCenter 0 R q) R ω₀ (realize a bs) ω))
      (fun ω => centeredCoefficientDatum (childCenter 0 R q j) R
        (gluedField p run n (childCenter 0 R q) R ω₀ (realize a bs) ω))
      P P := by
  subst hRJ
  have hR : 0 < (3 : ℝ) ^ J := by positivity
  have key (k : Fin d → Fin (2 * q + 1)) :
      IdentDistrib
        (fun ω => centeredCoefficientDatum (childCenter 0 ((3 : ℝ) ^ J) q k) ((3 : ℝ) ^ J)
          (gluedField p run n (childCenter 0 ((3 : ℝ) ^ J) q) ((3 : ℝ) ^ J) ω₀ (realize a bs) ω))
        (fun ω => tileDatum p run n 0 ((3 : ℝ) ^ J) (realize a bs ω)) P P := by
    have hc : childCenter (0 : PDE.Vec d) ((3 : ℝ) ^ J) q k =
        latticePoint (DriftLimit.tileCenter 0 J q k) := Proofs.Contraction.childCenter_zero_pow J q k
    have h := identDistrib_tileDatum hRun hInd hLam hwidth hlocal hpend hEnv hSt hReal hR
      (DriftLimit.tileCenter 0 J q k)
    rw [← hc] at h
    have hae := gluedField_datum_ae (run := run) (n := n) ω₀ hR q hReal k
    exact (IdentDistrib.of_ae_eq (h.aemeasurable_fst.congr hae.symm) hae).trans h
  exact (key i).trans (key j).symm

/-- Independence of the centred data of children at sup-distance `64 R` (premise (a), by (A3)). -/
theorem indepFun_gluedField_datum
    (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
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
    {R : ℝ} (hrR : p.S.r n ≤ R) (q : ℕ) (i j : Fin d → Fin (2 * q + 1))
    (hsep : ∀ x ∈ cube (childCenter 0 R q i) R, ∀ y ∈ cube (childCenter 0 R q j) R,
      64 * R ≤ dist x y) :
    IndepFun
      (fun ω => centeredCoefficientDatum (childCenter 0 R q i) R
        (gluedField p run n (childCenter 0 R q) R ω₀ (realize a bs) ω))
      (fun ω => centeredCoefficientDatum (childCenter 0 R q j) R
        (gluedField p run n (childCenter 0 R q) R ω₀ (realize a bs) ω)) P := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hR : 0 < R := hr.trans_le hrR
  have h := indepFun_tileDatum hRun hInd hLam hwidth hlocal hpend hIndep hReal hrR
    (childCenter 0 R q i) (childCenter 0 R q j) hsep
  exact h.congr (gluedField_datum_ae (run := run) (n := n) ω₀ hR q hReal i).symm
    (gluedField_datum_ae (run := run) (n := n) ω₀ hR q hReal j).symm

end Laws

end IsotropicDrift.Construction

end
