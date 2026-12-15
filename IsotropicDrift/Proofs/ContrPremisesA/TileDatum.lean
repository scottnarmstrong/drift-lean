/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrPremisesA.TileCov
public import IsotropicDrift.Foundations.Deficit.ChildLaw
public import IsotropicDrift.Frozen.Defs.FieldSigma
import IsotropicDrift.Proofs.ContrPremisesA.TileRep
import IsotropicDrift.Proofs.ContrPremisesA.Factor
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The centred datum of a stage tile is a local function of the field

`p.contraction.step`, Step 3(a) (Section 10): the centred datum of the coefficient
`a_n^{∂Q}` on a cube `Q` of side `R` is, on the realization space, both an
`F_{m_n}(Q^{(15 r_n)})`-measurable function on the probability space and a measurable function
of the local integrals of the whole realization.
-/

public section

open MeasureTheory Set Matrix

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem tileDatum_mem_cube (y x : PDE.Vec d) {R : ℝ} (hx : x ∈ cube (0 : PDE.Vec d) R) :
    y + x ∈ cube y R := by
  simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo, Pi.add_apply,
    Pi.zero_apply] at hx ⊢
  exact fun i => ⟨by linarith only [(hx i).1], by linarith only [(hx i).2]⟩

/-- On a bounded Borel subset of the centred cube, the representative agrees with the tile
coefficient, translated to the centre. -/
private theorem tileDatum_integral_eq {R : ℝ} (y : PDE.Vec d) (G : PDE.Vec d → PDE.Mat d)
    (c : PDE.Vec d → PDE.Mat d)
    (hae : G =ᵐ[volume.restrict (cube y R)] c) (E : BoundedBorel (cube (0 : PDE.Vec d) R))
    (i j : Fin d) :
    ∫ x in E.1, G (y + x) i j = ∫ x in E.1, c (y + x) i j := by
  have hopen : MeasurableSet (cube y R) :=
    (Foundations.PoincareForms.isOpen_cube y R).measurableSet
  have h1 := (ae_restrict_iff' hopen).mp hae
  have h2 : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), y + x ∈ cube y R → G (y + x) = c (y + x) :=
    (measurePreserving_add_left (volume : Measure (PDE.Vec d)) y).quasiMeasurePreserving.ae h1
  refine setIntegral_congr_ae E.2.1 ?_
  filter_upwards [h2] with x hx hxE
  rw [hx (tileDatum_mem_cube y x (E.2.2.2 hxE))]

/-- The centred datum of the stage tile at `y`: a function of the field in
`F_{m_n}(Q^{(15 r_n)})`, and of the local integrals of the whole realization. -/
theorem exists_tile_datum_factors {Ω : Type*} [MeasurableSpace Ω] {p : ConstructionParams d}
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
    (y : PDE.Vec d) {R : ℝ} (hR : 0 < R) :
    ∃ (D : Ω → (BoundedBorel (cube (0 : PDE.Vec d) R) → PDE.Mat d × (ℕ → PDE.Vec d)))
      (Ψ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) →
        (BoundedBorel (cube (0 : PDE.Vec d) R) → PDE.Mat d × (ℕ → PDE.Vec d))),
      Measurable[fieldSigma a bs (p.S.m n) (thicken (15 * p.S.r n) (cube y R))] D ∧
      Measurable Ψ ∧
      (∀ ω, InRealizationSpace p.Lam (realize a bs ω) →
        D ω = centeredCoefficientDatum y R (tileCoeff p run n y R (realize a bs ω))) ∧
      (∀ ω : RealSpace d p.Lam, Ψ (restrictField Set.univ ω.1.a ω.1.b) =
        centeredCoefficientDatum y R (tileCoeff p run n y R ω.val)) := by
  obtain ⟨G, hGm, hGae⟩ := exists_tile_representative hRun hInd hLam hwidth hlocal hpend y hR
  have hf (E : BoundedBorel (cube (0 : PDE.Vec d) R)) (i j : Fin d) :
      Measurable[realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube y R))]
        (fun ω : RealSpace d p.Lam => ∫ x in E.1, G (ω, y + x) i j) := by
    let : MeasurableSpace (RealSpace d p.Lam) :=
      realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube y R))
    have hq : Measurable (fun q : RealSpace d p.Lam × PDE.Vec d => (q.1, y + q.2)) :=
      measurable_fst.prodMk (measurable_const.add measurable_snd)
    have h : Measurable (fun q : RealSpace d p.Lam × PDE.Vec d => G (q.1, y + q.2) i j) :=
      (hGm.comp hq).eval_matrix
    exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict E.1)).measurable
  choose Xf hXm hXe using fun E i j => exists_fieldSigma_factor (a := a) (bs := bs) (hf E i j)
  choose Φf hΦm hΦe using fun E i j => exists_univ_factor_real (hf E i j)
  have hcd (E : BoundedBorel (cube (0 : PDE.Vec d) R)) (ω : RealSpace d p.Lam) :
      centeredCoefficientDatum y R (tileCoeff p run n y R ω.val) E =
        (Matrix.of fun i j => ∫ x in E.1, G (ω, y + x) i j, fun _ _ => 0) := by
    refine Prod.ext ?_ ?_
    · ext i j
      exact (tileDatum_integral_eq y (fun u => G (ω, u)) _ (hGae ω) E i j).symm
    · funext m i
      exact integral_zero _ _
  refine ⟨fun ω E => (Matrix.of fun i j => Xf E i j ω, fun _ _ => 0),
    fun s E => (Matrix.of fun i j => Φf E i j s, fun _ _ => 0), ?_, ?_, ?_, ?_⟩
  · let : MeasurableSpace Ω := fieldSigma a bs (p.S.m n) (thicken (15 * p.S.r n) (cube y R))
    refine measurable_pi_iff.mpr fun E => Measurable.prodMk ?_ measurable_const
    exact Measurable.of_eval_matrix _ fun i j => hXm E i j
  · refine measurable_pi_iff.mpr fun E => Measurable.prodMk ?_ measurable_const
    exact Measurable.of_eval_matrix _ fun i j => hΦm E i j
  · intro ω hω
    funext E
    rw [hcd E ⟨_, hω⟩]
    refine Prod.ext ?_ rfl
    ext i j
    exact hXe E i j ω hω
  · intro ω
    funext E
    rw [hcd E ω]
    refine Prod.ext ?_ rfl
    ext i j
    exact hΦe E i j ω

end IsotropicDrift.Construction

end
