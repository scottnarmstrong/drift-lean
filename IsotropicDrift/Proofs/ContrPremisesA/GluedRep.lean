/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrPremisesA.TileCov
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
import IsotropicDrift.Proofs.ContrPremisesA.TileRep
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMeas.Functional
import IsotropicDrift.Foundations.CoarseGrainedMeas.Reconstruction
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-!
# The glued stage coefficient and its measurable representative

`p.contraction.step`, Step 3 (Section 10): the glued coefficient `c'`, equal to
`a_n^{∂Q_i}` on each child `Q_i` of a cube `W`, has a representative jointly measurable for
`F_{m_n}(W^{(15 r_n)}) ⊗ Borel`, so the coarse-grained matrix of `c'` is
`F_{m_n}(W^{(15 r_n)})`-measurable.
-/

public section

open MeasureTheory Set Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The glued coefficient: `a_n^{∂Q_i}` on each child cube `Q_i`, and zero elsewhere. -/
@[expose] noncomputable def gluedTileCoeff (p : ConstructionParams d) (run : Run d) (n : ℕ)
    {ι : Type*} [Fintype ι] (z : ι → PDE.Vec d) (R : ℝ) (ω : Realization d) :
    PDE.Vec d → PDE.Mat d :=
  fun x => ∑ i, (cube (z i) R).indicator (tileCoeff p run n (z i) R ω) x

private theorem gluedRep_thicken_mono {s : ℝ} {V W : Set (PDE.Vec d)} (h : V ⊆ W) :
    thicken s V ⊆ thicken s W := by
  rintro u (hu | ⟨y, hy, huy⟩)
  · exact Or.inl (h hu)
  · exact Or.inr ⟨y, h hy, huy⟩

private theorem gluedRep_indicator_apply {X : Type*} (s : Set X) (f : X → PDE.Mat d) (x : X)
    (a b : Fin d) : s.indicator f x a b = s.indicator (fun y => f y a b) x := by
  by_cases hx : x ∈ s <;> simp [hx]

/-- A jointly measurable representative of the glued coefficient. -/
theorem exists_glued_representative {Ω : Type*} [MeasurableSpace Ω] {p : ConstructionParams d}
    {kit : Kit d} {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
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
    {ι : Type*} [Fintype ι] (z : ι → PDE.Vec d) {R : ℝ} (hR : 0 < R)
    {W : Set (PDE.Vec d)} (hsub : ∀ i, cube (z i) R ⊆ W) :
    ∃ G : RealSpace d p.Lam × PDE.Vec d → PDE.Mat d,
      Measurable[(realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) W)).prod
        inferInstance] G ∧
      ∀ ω : RealSpace d p.Lam, (fun y => G (ω, y)) =ᵐ[volume]
        gluedTileCoeff p run n z R ω.val := by
  choose G hGm hGae using fun i => exists_tile_representative hRun hInd hLam hwidth hlocal hpend
    (z i) hR
  refine ⟨fun q => ∑ i, (cube (z i) R).indicator (fun y => G i (q.1, y)) q.2, ?_, fun ω => ?_⟩
  · let : MeasurableSpace (RealSpace d p.Lam × PDE.Vec d) :=
      (realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) W)).prod inferInstance
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [Matrix.sum_apply, gluedRep_indicator_apply]
    refine Finset.measurable_sum _ fun i _ => ?_
    have hle : (realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube (z i) R))).prod
        (inferInstance : MeasurableSpace (PDE.Vec d)) ≤
        (realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) W)).prod inferInstance :=
      sup_le_sup (MeasurableSpace.comap_mono (realSigmaOn_mono_region
        (gluedRep_thicken_mono (hsub i)))) le_rfl
    have hm := ((hGm i).mono hle le_rfl).eval_matrix (i := a) (j := b)
    have hcube : MeasurableSet (cube (z i) R) :=
      (Foundations.PoincareForms.isOpen_cube (z i) R).measurableSet
    exact Measurable.indicator hm (measurable_snd hcube)
  · have hae : ∀ i, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ cube (z i) R →
        G i (ω, x) = tileCoeff p run n (z i) R ω.val x := fun i =>
      (ae_restrict_iff' (Foundations.PoincareForms.isOpen_cube (z i) R).measurableSet).mp
        (hGae i ω)
    filter_upwards [ae_all_iff.2 hae] with x hx
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hxi : x ∈ cube (z i) R
    · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem hxi]
      exact hx i hxi
    · rw [Set.indicator_of_notMem hxi, Set.indicator_of_notMem hxi]

/-- A jointly measurable representative of a field depending on the parameter makes the
coarse-grained matrix measurable. -/
theorem measurable_coarseGrainedMatrix_of_rep {Ω : Type*}
    [MeasurableSpace Ω] {V : Set (PDE.Vec d)} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {c : Ω → PDE.Vec d → PDE.Mat d} (hc : ∀ ω, IsCGData V (c ω))
    {G : Ω × PDE.Vec d → PDE.Mat d} (hG : Measurable G)
    (hae : ∀ ω, (fun x => G (ω, x)) =ᵐ[volume.restrict V] c ω) :
    Measurable (fun ω => coarseGrainedMatrix V (c ω) (hc ω)) := by
  let s (ω : Ω) (E : BoundedBorel V) : PDE.Mat d :=
    Matrix.of fun i j => ∫ x in E.1, G (ω, x) i j
  have hs : Measurable s := by
    refine measurable_pi_iff.mpr fun E => Measurable.of_eval_matrix _ fun i j => ?_
    have h : Measurable (fun z : Ω × PDE.Vec d => G z i j) := hG.eval_matrix
    exact (h.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict E.1)).measurable
  have he : (fun ω => coarseGrainedMatrix V (c ω) (hc ω)) =
      fun ω => Foundations.coarseGrainedFromIntegrals hV hVb (s ω) := by
    funext ω
    obtain ⟨_, _, μ, M, hell⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp (hc ω)
    have hs' : s ω = fun E => Matrix.of fun i j => ∫ x in E.1, c ω x i j := by
      funext E
      ext i j
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset E.2.2.2 (hae ω)] with x hx
      rw [hx]
    rw [hs']
    exact ((Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained _).mp
      (coarseGrainedMatrix_spec (hc ω)).1).unique
      (Foundations.isCoarseGrained_coarseGrainedFromIntegrals hV hVb hell)
  rw [he]
  exact (Foundations.measurable_coarseGrainedFromIntegrals hV hVb).comp hs

end IsotropicDrift.Construction

end
