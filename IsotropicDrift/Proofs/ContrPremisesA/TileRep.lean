/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Construction.Realization
import IsotropicDrift.Foundations.CoarseGrainedMeas.Reconstruction
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.ContrLocality.HoleLocality
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.ContractionStep2.FaceMask
import PDEFoundation.Ambient.CoefficientField
import PDEFoundation.Ambient.EuclideanNorm

/-!
# A jointly measurable representative of the tile coefficient

`p.contraction.step`, Step 1 (Section 10): the coefficient `a_n^{∂V}` of a cube `V`
has a representative `G(ω, x)` on the realization space, jointly measurable for
`F_{m_n}(V^{(15 r_n)}) ⊗ Borel`. The construction is that of `measurable_tileMatrix`
(Proofs/ContrLocality/TileMatrix), whose body builds this representative inline; here it is
exported.
-/

public section

open MeasureTheory Set Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The coefficient of a realization is integrable entrywise on every cube. -/
private theorem tileRep_integrableOn {Lam : ℝ} (hLam : 1 ≤ Lam) {ω : Realization d}
    (hω : InRealizationSpace Lam ω) (x : PDE.Vec d) (R : ℝ) (i j : Fin d) :
    IntegrableOn (fun y => ω.a y i j) (cube x R) := by
  have hμ : volume.restrict (cube x R) ≤ (volume : Measure (PDE.Vec d)) :=
    Measure.restrict_le_self
  have hQ := (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube x R)
  have : IsFiniteMeasure (volume.restrict (cube x R)) :=
    isFiniteMeasure_restrict.2
      (hQ.isBoundedDomain.isBounded.measure_lt_top (μ := volume)).ne
  have hm : AEStronglyMeasurable (fun y => ω.a y i j) (volume.restrict (cube x R)) :=
    (continuous_id.matrix_elem i j).comp_aestronglyMeasurable (hω.1.mono_measure hμ)
  refine Integrable.of_bound hm Lam ?_
  filter_upwards [ae_mono hμ hω.2.1] with y hy
  have he : PDE.IsEllipticMatrix 1 Lam (ω.a y) :=
    ⟨one_pos, hLam, fun ξ => by simpa only [one_mul] using (hy ξ).1, fun ξ => (hy ξ).2⟩
  exact PDE.abs_apply_le_of_isEllipticMatrix he i j

private theorem tileRep_thicken_reach {r : ℝ} (hr : 0 < r) (V : Set (PDE.Vec d)) :
    thicken (12 * r) (thicken (3 * r) V) ⊆ thicken (15 * r) V := by
  intro z hz
  rcases hz with (hz | ⟨y, hy, hzy⟩) | ⟨y, hy | ⟨t, ht, hyt⟩, hzy⟩
  · exact Or.inl hz
  · exact Or.inr ⟨y, hy, by linarith only [hzy, hr]⟩
  · exact Or.inr ⟨y, hy, by linarith only [hzy, hr]⟩
  · exact Or.inr ⟨t, ht, by linarith only [hzy, hyt, dist_triangle z y t]⟩

private theorem tileRep_thicken_mono {a b : ℝ} (h : a ≤ b) (V : Set (PDE.Vec d)) :
    thicken a V ⊆ thicken b V := by
  rintro z (hz | ⟨y, hy, hzy⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨y, hy, hzy.trans_le h⟩

private theorem tileRep_isOpen_thicken {V : Set (PDE.Vec d)} (hV : IsOpen V) (s : ℝ) :
    IsOpen (thicken s V) := by
  have hu : thicken s V = V ∪ ⋃ y ∈ V, Metric.ball y s := by
    ext z
    simp only [thicken, mem_union, mem_ofPred_eq, mem_iUnion, exists_prop, Metric.mem_ball]
  rw [hu]
  exact hV.union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)

private theorem tileRep_isBounded_thicken {V : Set (PDE.Vec d)}
    (hV : Bornology.IsBounded V) (s : ℝ) : Bornology.IsBounded (thicken s V) := by
  obtain ⟨R, hR⟩ := hV.subset_closedBall (0 : PDE.Vec d)
  refine (Metric.isBounded_closedBall (x := (0 : PDE.Vec d)) (r := max R (s + R))).subset ?_
  rintro z (hz | ⟨y, hy, hzy⟩)
  · exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hz)
  · have h := Metric.mem_closedBall.mp (hR hy)
    exact Metric.mem_closedBall.mpr ((dist_triangle z y 0).trans
      ((add_le_add hzy.le h).trans (le_max_right _ _)))

/-- The unmodified tile matrix of a cube `V` is `F_{m_n}(V^{(15 r_n)})`-measurable. The
scale facts used are the locality of the pending material, its joint measurability, and the
smallness of the label radii. -/
theorem exists_tile_representative {Ω : Type*} [MeasurableSpace Ω] {p : ConstructionParams d}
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
    (x : PDE.Vec d) {R : ℝ} (hR : 0 < R) :
    ∃ G : RealSpace d p.Lam × PDE.Vec d → PDE.Mat d,
      Measurable[(realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube x R))).prod
        inferInstance] G ∧
      ∀ ω : RealSpace d p.Lam, (fun y => G (ω, y)) =ᵐ[volume.restrict (cube x R)]
        cubeCoeff p.K (holes p (run.state n ω.val).labels) (run.state n ω.val) ω.val
          (run.sigma n) (cube x R) := by
  classical
  set r := p.S.r n with hrdef
  set V := cube x R with hVdef
  set W := thicken (15 * r) V with hWdef
  set U := thicken (3 * r) V with hUdef
  let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n) W
  have hr : 0 < r := by rw [hrdef]; unfold ScaleParameters.r; positivity
  have hQ := Foundations.PoincareForms.isOpenBoundedConvexDomain_cube x R
  have hV : IsOpen V := hQ.isOpen
  have hVb : Bornology.IsBounded V := hQ.isBoundedDomain.isBounded
  have hU : IsOpen U := tileRep_isOpen_thicken hV _
  have hUb : Bornology.IsBounded U := tileRep_isBounded_thicken hVb _
  have hUW : thicken (12 * r) U ⊆ W := tileRep_thicken_reach hr V
  have hVW : thicken (12 * r) V ⊆ W :=
    tileRep_thicken_mono (by linarith only [hr]) V
  have hsubW : V ⊆ W := fun _ h => Or.inl h
  -- the labels and pending entries near the cube
  let H (ω : RealSpace d p.Lam) := labelsMeeting U (run.state n ω.val).labels
  let Q (ω : RealSpace d p.Lam) := pendingMeeting U (run.state n ω.val).pending
  have hadm (ω : RealSpace d p.Lam) : IsAdmissibleHierarchy p.S n (H ω) :=
    isAdmissibleHierarchy_subset (hInd.h2 ω.val ω.property).1 fun _ h => h.1
  have hfin (ω : RealSpace d p.Lam) : (H ω).Finite := by
    have hbound := tileRep_isBounded_thicken hUb (2 * r)
    refine ((hadm ω).1.2 _ hbound).subset fun β hβ => ⟨hβ, ?_⟩
    obtain ⟨y, hyβ, hyU⟩ := hβ.2
    have h1 : dist β.center y < 2 * r := by
      rw [dist_comm, dist_eq_norm]
      have h2 : PDE.vecEuclideanNorm (y - β.center) < β.radius := hyβ
      exact (PDE.norm_le_vecEuclideanNorm _).trans_lt (h2.trans_le
        ((hwidth _ (hadm ω) β hβ).2.trans (by linarith only [hr])))
    exact Or.inr ⟨y, hyU, h1⟩
  have hstate := hInd.h1_state.1 U hU hUb
  have hHm (E : Set (Label d)) (hE : MeasurableSet E) :
      Measurable fun ω => (H ω ∩ E).encard :=
    (hstate.2.1 E hE).mono (realSigmaOn_mono_region hUW) le_rfl
  have hQm (E : Set (PendingEntry d)) (hE : MeasurableSet E) :
      Measurable fun ω => (Q ω ∩ E).encard :=
    (hstate.2.2 E hE).mono (realSigmaOn_mono_region hUW) le_rfl
  have hMp := hpend H Q hadm hfin hHm hQm
  have hMf := measurableSet_face_mask_of_induction hInd
    (fun ω hω β hβ => (hwidth _ (hInd.h2 ω hω).1 β hβ).1) x hR
  -- representatives of the density, the skew field and the coefficient
  have hvalues : Measurable fun ω : RealSpace d p.Lam =>
      localIntegrals V (run.state n ω.val).fields.values :=
    ((hInd.h1_state.1 V hV hVb).1).mono (realSigmaOn_mono_region hVW) le_rfl
  have hrec {s : RealSpace d p.Lam → BoundedBorel V → ℝ}
      (hs : ∀ E, Measurable fun ω => s ω E) :
      Measurable fun z : RealSpace d p.Lam × PDE.Vec d =>
        Foundations.recoverScalar hV.measurableSet (s z.1) z.2 :=
    (Foundations.measurable_recoverScalar hV.measurableSet).comp
      (((measurable_pi_iff.mpr hs).comp measurable_fst).prodMk measurable_snd)
  have hval (o : Option (Fin d × Fin d)) := hrec (s := fun ω E =>
      localIntegrals V (run.state n ω.val).fields.values E o) fun E =>
    (measurable_pi_apply o).comp ((measurable_pi_apply E).comp hvalues)
  have ha (i j : Fin d) := hrec (s := fun ω E => ∫ y in E.1, ω.val.a y i j) fun E => by
    let E' : BoundedBorel W := ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.trans hsubW⟩
    have hgen : Measurable fun ω : RealSpace d p.Lam => fun F : BoundedBorel W =>
        ((restrictField W ω.val.a ω.val.b F).1,
          fun k : Fin (p.S.m n + 1) => (restrictField W ω.val.a ω.val.b F).2 k) :=
      (comap_measurable (fun ω : Realization d => fun F : BoundedBorel W =>
        ((restrictField W ω.a ω.b F).1,
          fun k : Fin (p.S.m n + 1) => (restrictField W ω.a ω.b F).2 k))).comp
        (comap_measurable (Subtype.val : RealSpace d p.Lam → Realization d))
    have h := measurable_fst.comp ((measurable_pi_apply E').comp hgen)
    exact h.eval_matrix (i := i) (j := j)
  let F (z : RealSpace d p.Lam × PDE.Vec d) : PDE.Mat d :=
    Foundations.recoverScalar hV.measurableSet
        (fun E => localIntegrals V (run.state n z.1.val).fields.values E none) z.2 •
      (Matrix.of fun i j => Foundations.recoverScalar hV.measurableSet
        (fun E => ∫ y in E.1, z.1.val.a y i j) z.2) -
    Matrix.of fun i j => Foundations.recoverScalar hV.measurableSet
      (fun E => localIntegrals V (run.state n z.1.val).fields.values E (some (i, j))) z.2
  have hF : Measurable F := by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [F, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact ((hval none).mul (ha i j)).sub (hval (some (i, j)))
  let scalar : PDE.Mat d := run.sigma n • (1 : PDE.Mat d)
  let Mf : Set (RealSpace d p.Lam × PDE.Vec d) := {z | z.2 ∈
    ⋃ β ∈ (run.state n z.1.val).labels,
      ⋃ (_ : (eBall β.center (p.K.rSep * β.radius) ∩ frontier V).Nonempty),
        V ∩ eBall β.center (4 * (cRad d * β.radius))}
  let Mp : Set (RealSpace d p.Lam × PDE.Vec d) :=
    {q | q.2 ∈ pendingMaterial (holeSet (H q.1)) (Q q.1)}
  let G (z : RealSpace d p.Lam × PDE.Vec d) : PDE.Mat d :=
    if z ∈ Mf then scalar else if z ∈ Mp then scalar else F z
  have hG : Measurable G :=
    Measurable.ite hMf measurable_const (Measurable.ite hMp measurable_const hF)
  refine ⟨G, hG, fun ω => ?_⟩
  obtain ⟨hρ, hh, _⟩ := hRun.state_representative n le_rfl ω.val
  have hρae : (fun y => Foundations.recoverScalar hV.measurableSet
        (fun E => localIntegrals V (run.state n ω.val).fields.values E none) y)
      =ᵐ[volume.restrict V] (run.state n ω.val).fields.rho :=
    Foundations.recoverScalar_integrals_ae hV
      ((hρ.continuousOn.integrableOn_compact hVb.isCompact_closure).mono_set subset_closure)
  have hhae : ∀ᵐ y ∂volume.restrict V, ∀ i j : Fin d,
      Foundations.recoverScalar hV.measurableSet
        (fun E => localIntegrals V (run.state n ω.val).fields.values E (some (i, j))) y =
        (run.state n ω.val).fields.h y i j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    have hc : Continuous fun y => (run.state n ω.val).fields.h y i j :=
      hh.matrix_elem i j
    exact Foundations.recoverScalar_integrals_ae hV
      ((hc.continuousOn.integrableOn_compact hVb.isCompact_closure).mono_set subset_closure)
  have haae : ∀ᵐ y ∂volume.restrict V, ∀ i j : Fin d,
      Foundations.recoverScalar hV.measurableSet (fun E => ∫ y in E.1, ω.val.a y i j) y =
        ω.val.a y i j :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => Foundations.recoverScalar_integrals_ae hV
      (tileRep_integrableOn hLam ω.property x R i j)
  filter_upwards [ae_restrict_mem hV.measurableSet, hρae, hhae, haae] with y hy h1 h2 h3
  have hFy : F (ω, y) = (run.state n ω.val).coeff ω.val y := by
    ext i j
    simp only [F, State.coeff, gaugedCoeff, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, h1, h2 i j, h3 i j]
  have hpy : (ω, y) ∈ Mp ↔ y ∈ pendingMaterial (holes p (run.state n ω.val).labels)
      (run.state n ω.val).pending :=
    (hlocal _ (hInd.h2 ω.val ω.property).1 _ V y hy).symm
  change G (ω, y) = cubeCoeff p.K (holes p (run.state n ω.val).labels) (run.state n ω.val)
    ω.val (run.sigma n) V y
  unfold cubeCoeff faceModified
  refine if_congr Iff.rfl rfl ?_
  exact if_congr hpy rfl hFy

end IsotropicDrift.Construction

end
