/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Clearing.AnnularOperator
public import IsotropicDrift.Foundations.Extension.Density
import IsotropicDrift.Proofs.Clearing.AnnulusRegularity
import IsotropicDrift.Proofs.Clearing.AnnularPadding
import IsotropicDrift.Proofs.Clearing.CanonicalCutoff
import IsotropicDrift.Proofs.Clearing.FormulaAlgebra
import IsotropicDrift.Proofs.Clearing.MeasurableData
import IsotropicDrift.Proofs.Clearing.MeasurablePieces
import IsotropicDrift.Proofs.Clearing.MeasurableTuple
import IsotropicDrift.Proofs.Clearing.RemovalRelabel
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-! # The annular lift is a jointly Borel function of the data

On each of countably many Borel sets of configurations the processed balls and
their dates are fixed, and the local Neumann solutions depend measurably on the
balls, the annulus and the datum (Section 8). -/

public section

open PDE Set MeasureTheory Filter IsotropicDrift.Foundations
open IsotropicDrift.Foundations.Clearing IsotropicDrift.Foundations.Poincare
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {X : Type*} [MeasurableSpace X]

private theorem measurable_euclideanSqDist_pair {c : X → Vec d} (hc : Measurable c) :
    Measurable fun z : X × Vec d => euclideanSqDist z.2 (c z.1) := by
  unfold euclideanSqDist vecNormSq vecDot
  have h (i : Fin d) : Measurable fun z : X × Vec d => (z.2 - c z.1) i :=
    (measurable_pi_apply i).comp (measurable_snd.sub (hc.comp measurable_fst))
  exact Finset.measurable_sum _ fun i _ => (h i).mul (h i)

private theorem measurableSet_pair_closedBall {c : X → Vec d} {r : X → ℝ}
    (hc : Measurable c) (hr : Measurable r) :
    MeasurableSet {z : X × Vec d | z.2 ∈ euclideanClosedBall (c z.1) (r z.1)} :=
  measurableSet_le (measurable_euclideanSqDist_pair hc)
    ((hr.comp measurable_fst).pow_const 2)

private theorem measurableSet_pair_ball {c : X → Vec d} {r : X → ℝ}
    (hc : Measurable c) (hr : Measurable r) :
    MeasurableSet {z : X × Vec d | z.2 ∈ euclideanBall (c z.1) (r z.1)} :=
  measurableSet_lt (measurable_euclideanSqDist_pair hc)
    ((hr.comp measurable_fst).pow_const 2)

private theorem measurable_cutoff_pair {c : X → Vec d} {r R : X → ℝ}
    (hc : Measurable c) (hr : Measurable r) (hR : Measurable R) :
    Measurable fun z : X × Vec d => canonicalBallCutoff (c z.1) (r z.1) (R z.1) z.2 := by
  have hs : Measurable fun z : X × Vec d => ballCutoffMidRadius (r z.1) (R z.1) := by
    unfold ballCutoffMidRadius
    exact ((hr.comp measurable_fst).add (hR.comp measurable_fst)).div_const 2
  have harg : Measurable fun z : X × Vec d =>
      ballCutoffArgument (c z.1) (r z.1) (ballCutoffMidRadius (r z.1) (R z.1)) z.2 := by
    unfold ballCutoffArgument
    exact ((hs.pow_const 2).sub (measurable_euclideanSqDist_pair hc)).div
      ((hs.pow_const 2).sub ((hr.comp measurable_fst).pow_const 2))
  exact smoothTransitionProfile.smooth.continuous.measurable.comp harg

private theorem measurable_of_countable_subtype_cover {Q Y : Type*} [Countable Q]
    [MeasurableSpace Y] {Φ : X → Y} (S : Q → Set X) (hS : ∀ q, MeasurableSet (S q))
    (hcover : ∀ a, ∃ q, a ∈ S q) (h : ∀ q, Measurable fun a : S q => Φ a.val) :
    Measurable Φ := by
  intro t ht
  have he : Φ ⁻¹' t = ⋃ q, Subtype.val '' ((fun a : S q => Φ a.val) ⁻¹' t) := by
    ext a
    simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · intro ha
      obtain ⟨q, hq⟩ := hcover a
      exact ⟨q, hq, ha⟩
    · rintro ⟨q, _, ha⟩
      exact ha
  rw [he]
  exact MeasurableSet.iUnion fun q => (hS q).subtype_image (h q ht)

/-- The crescent of a processed ball written in a fixed index set. -/
private def pieceCrescent {I : Type*} (c : I → Vec d) (ρ : I → ℝ) (Jd : I → ℕ) (P : Set I)
    (i : P) : Set (Vec d) :=
  euclideanBall (c i.val) (2 * ρ i.val) \ (euclideanClosedBall (c i.val) (ρ i.val) ∪
    ((⋃ l : {l : I // l ∉ P}, euclideanClosedBall (c l.val) (ρ l.val)) ∪
      ⋃ l : {l : P // Jd i.val < Jd l.val},
        euclideanClosedBall (c l.val.val) (ρ l.val.val)))

private theorem annularCrescent_eq_pieceCrescent {I : Type*} {F : Finset (Label d)}
    {x : Vec d} {R : ℝ} {k : ℕ} (e : I ≃ F) (Jd : I → ℕ) (P : Set I)
    (heg : ∀ i, Jd i = (e i).val.generation)
    (heP : ∀ i, i ∈ P ↔ e i ∈ annularProcessed F x R k) (i : P) :
    annularCrescent ((e.subtypeEquiv heP) i) =
      pieceCrescent (fun l => (e l).val.center) (fun l => (e l).val.radius) Jd P i := by
  ext y
  have hO : (y ∈ ⋃ l : {l : F // l ∉ annularProcessed F x R k},
        euclideanClosedBall l.val.val.center l.val.val.radius) ↔
      y ∈ ⋃ l : {l : I // l ∉ P}, euclideanClosedBall (e l.val).val.center
        (e l.val).val.radius := by
    rw [mem_iUnion, mem_iUnion]
    constructor
    · rintro ⟨⟨l, hl⟩, hy⟩
      obtain ⟨m, rfl⟩ := e.surjective l
      exact ⟨⟨m, mt (heP m).mp hl⟩, hy⟩
    · rintro ⟨⟨m, hm⟩, hy⟩
      exact ⟨⟨e m, mt (heP m).mpr hm⟩, hy⟩
  have hOld : (y ∈ ⋃ l : {l : annularProcessed F x R k //
          (annularDate ((e.subtypeEquiv heP) i)).val < (annularDate l).val},
        euclideanClosedBall l.val.val.val.center l.val.val.val.radius) ↔
      y ∈ ⋃ l : {l : P // Jd i.val < Jd l.val},
        euclideanClosedBall (e l.val.val).val.center (e l.val.val).val.radius := by
    rw [mem_iUnion, mem_iUnion]
    constructor
    · rintro ⟨⟨⟨l, hl⟩, hlt⟩, hy⟩
      obtain ⟨m, rfl⟩ := e.surjective l
      refine ⟨⟨⟨m, (heP m).mpr hl⟩, ?_⟩, hy⟩
      change Jd i.val < Jd m
      rw [heg, heg]
      exact hlt
    · rintro ⟨⟨⟨m, hm⟩, hlt⟩, hy⟩
      refine ⟨⟨⟨e m, (heP m).mp hm⟩, ?_⟩, hy⟩
      change (e i.val).val.generation < (e m).val.generation
      rw [← heg, ← heg]
      exact hlt
  exact and_congr Iff.rfl (not_congr (or_congr Iff.rfl (or_congr hO hOld)))

/-- The crescent equations and the final current over the processed balls of an
encounter list. -/
private def HasAnnularTuple (F : Finset (Label d)) (x : Vec d) (R : ℝ) (k : ℕ)
    (f : Vec d → ℝ) (G L : Vec d → Vec d) : Prop :=
  letI : Fintype (annularProcessed F x R k) := Fintype.ofFinite _
  ∃ h : annularProcessed F x R k → Vec d → Vec d,
    IsRemovalTuple annularDate annularCrescent (fun i => annularCutoff i.val.val) f G h ∧
    L = incomingCurrent (fun i => (annularDate i).val)
      (fun i => annularCutoff i.val.val) G h 8 k

private theorem exists_pieceTuple {I : Type*} {F : Finset (Label d)}
    {x : Vec d} {R : ℝ} {k : ℕ} (e : I ≃ F) (c : I → Vec d) (ρ : I → ℝ) (Jd : I → ℕ)
    (P : Set I) [Fintype P] (hec : ∀ i, (e i).val.center = c i)
    (her : ∀ i, (e i).val.radius = ρ i) (heg : ∀ i, Jd i = (e i).val.generation)
    (heP : ∀ i, i ∈ P ↔ e i ∈ annularProcessed F x R k)
    (hin : ∀ i : annularProcessed F x R k,
      Extension.HasLocalInwardDirections (annularCrescent i))
    (date : P → Fin k) (hdate : ∀ i, (date i).val = Jd i.val)
    {f : Vec d → ℝ} {G L : Vec d → Vec d} (hL : HasAnnularTuple F x R k f G L) :
    ∃ h' : P → Vec d → Vec d,
      IsRemovalTuple date (pieceCrescent c ρ Jd P)
        (fun i => canonicalBallCutoff (c i.val) (9 * ρ i.val / 8) (3 * ρ i.val / 2)) f G h' ∧
      L = incomingCurrent (fun i => (date i).val)
        (fun i => canonicalBallCutoff (c i.val) (9 * ρ i.val / 8) (3 * ρ i.val / 2))
        G h' 8 k ∧
      (∀ i, IsOpen (pieceCrescent c ρ Jd P i)) ∧
      (∀ i, Extension.HasLocalInwardDirections (pieceCrescent c ρ Jd P i)) := by
  classical
  let : Fintype (annularProcessed F x R k) := Fintype.ofFinite _
  let eP : P ≃ annularProcessed F x R k := e.subtypeEquiv heP
  have hd' : (fun i => annularDate (eP i)) = date :=
    funext fun i => Fin.ext (((hdate i).trans (heg i.val)).symm)
  have hζ' : (fun i => annularCutoff (eP i).val.val) =
      fun i : P => canonicalBallCutoff (c i.val) (9 * ρ i.val / 8) (3 * ρ i.val / 2) := by
    funext i
    change canonicalBallCutoff (e i.val).val.center
      (9 * (e i.val).val.radius / 8) (3 * (e i.val).val.radius / 2) = _
    rw [hec, her]
  have hW : (fun i => annularCrescent (eP i)) = pieceCrescent c ρ Jd P := by
    funext i
    have h := annularCrescent_eq_pieceCrescent e Jd P heg heP i
    rw [show (fun l => (e l).val.center) = c from funext hec,
      show (fun l => (e l).val.radius) = ρ from funext her] at h
    exact h
  obtain ⟨h, hT, hLe⟩ := hL
  have hT' := removalTuple_reindex eP hT
  rw [hd', hW, hζ'] at hT'
  refine ⟨fun i => h (eP i), hT', ?_, fun i => ?_, fun i => ?_⟩
  · have hinc := incomingCurrent_reindex eP (fun i => (annularDate i).val)
      (fun i => annularCutoff i.val.val) G h 8 k
    have hdn : (fun i => (annularDate (eP i)).val) = fun i => (date i).val :=
      funext fun i => congrArg Fin.val (congrFun hd' i)
    rw [hdn, hζ'] at hinc
    rw [hinc]
    exact hLe
  · rw [← congrFun hW i]
    exact isOpen_annularCrescent _
  · rw [← congrFun hW i]
    exact hin (eP i)

private theorem measurableSet_pair_pieceCrescent {Y I : Type*} [MeasurableSpace Y] [Finite I]
    {c : Y → I → Vec d} {ρ : Y → I → ℝ} (hcm : ∀ i, Measurable fun a => c a i)
    (hρm : ∀ i, Measurable fun a => ρ a i) (Jd : I → ℕ) (P : Set I) (i : P) :
    MeasurableSet {z : Y × Vec d | z.2 ∈ pieceCrescent (c z.1) (ρ z.1) Jd P i} := by
  have hD (l : I) : MeasurableSet
      {z : Y × Vec d | z.2 ∈ euclideanClosedBall (c z.1 l) (ρ z.1 l)} :=
    measurableSet_pair_closedBall (hcm l) (hρm l)
  have hO : MeasurableSet {z : Y × Vec d |
      z.2 ∈ ⋃ l : {l : I // l ∉ P}, euclideanClosedBall (c z.1 l.val) (ρ z.1 l.val)} := by
    simp only [mem_iUnion, ofPred_exists]
    exact MeasurableSet.iUnion fun l => hD l.val
  have hOld : MeasurableSet {z : Y × Vec d |
      z.2 ∈ ⋃ l : {l : P // Jd i.val < Jd l.val},
        euclideanClosedBall (c z.1 l.val.val) (ρ z.1 l.val.val)} := by
    simp only [mem_iUnion, ofPred_exists]
    exact MeasurableSet.iUnion fun l => hD l.val.val
  exact (measurableSet_pair_ball (hcm i.val) ((hρm i.val).const_mul 2)).diff
    ((hD i.val).union (hO.union hOld))

/-- On a piece with a fixed index set, the local integrals of the formula are
measurable. -/
private theorem measurable_clearing_lift_piece {Y I : Type*} [MeasurableSpace Y] [Finite I]
    (hd : 0 < d) (k : ℕ) (Jd : I → ℕ) (P : Set I) (c : Y → I → Vec d) (ρ : Y → I → ℝ)
    (hcm : ∀ i, Measurable fun a => c a i) (hρm : ∀ i, Measurable fun a => ρ a i)
    (hρp : ∀ a i, 0 < ρ a i) (x : Y → Vec d) (R : Y → ℝ) (F : Y → Finset (Label d))
    (e : ∀ a, I ≃ F a) (hec : ∀ a i, ((e a) i).val.center = c a i)
    (her : ∀ a i, ((e a) i).val.radius = ρ a i)
    (heg : ∀ a i, Jd i = ((e a) i).val.generation)
    (heP : ∀ a i, i ∈ P ↔ e a i ∈ annularProcessed (F a) (x a) (R a) k)
    (hin : ∀ a, ∀ i : annularProcessed (F a) (x a) (R a) k,
      Extension.HasLocalInwardDirections (annularCrescent i))
    (f : Y → Vec d → ℝ) {Fr : Y × Vec d → ℝ} (hFr : Measurable Fr)
    (hFf : ∀ a, (fun y => Fr (a, y)) =ᵐ[volume] f a)
    (G : Y → Vec d → Vec d) {J : Y × Vec d → Vec d} (hJ : Measurable J)
    (hJG : ∀ a, (fun y => J (a, y)) =ᵐ[volume] G a)
    (L : Y → Vec d → Vec d)
    (hL : ∀ a, HasAnnularTuple (F a) (x a) (R a) k (f a) (G a) (L a))
    (E : BoundedBorel (univ : Set (Vec d))) (n : Fin d) :
    Measurable fun a => ∫ y in E.val, L a y n := by
  classical
  rcases isEmpty_or_nonempty Y with hempty | ⟨⟨a₀⟩⟩
  · exact measurable_of_empty _
  let : Fintype I := Fintype.ofFinite I
  let : Fintype P := Fintype.ofFinite P
  have hdate (i : P) : Jd i.val < k := by
    have h := ((heP a₀ i.val).mp i.property).2.1
    rw [heg a₀]
    exact h
  let date (i : P) : Fin k := ⟨Jd i.val, hdate i⟩
  let ζ (a : Y) (i : P) : Vec d → ℝ :=
    canonicalBallCutoff (c a i.val) (9 * ρ a i.val / 8) (3 * ρ a i.val / 2)
  have htuple (a : Y) := exists_pieceTuple (e a) (c a) (ρ a) Jd P (hec a) (her a) (heg a)
    (heP a) (hin a) date (fun _ => rfl) (hL a)
  choose h' hT' hLe' hWo hWin using htuple
  have hζm (i : P) : Measurable fun z : Y × Vec d => ζ z.1 i z.2 :=
    measurable_cutoff_pair (c := fun a => c a i.val) (r := fun a => 9 * ρ a i.val / 8)
      (R := fun a => 3 * ρ a i.val / 2) (hcm i.val) (((hρm i.val).const_mul 9).div_const 8)
      (((hρm i.val).const_mul 3).div_const 2)
  have hζd (a : Y) (i : P) : Differentiable ℝ (ζ a i) :=
    (canonical_removal_cutoff (c a i.val) (hρp a i.val)).1.differentiable (by simp)
  have hbdd (a : Y) (i : P) : Bornology.IsBounded (pieceCrescent (c a) (ρ a) Jd P i) :=
    (Metric.isBounded_ball.subset (euclideanBall_subset_supBall
      (mul_pos two_pos (hρp a i.val)))).subset sdiff_subset
  obtain ⟨H, hH, hHe⟩ := measurable_clearing_removal_current hd date
    (fun a => pieceCrescent (c a) (ρ a) Jd P) hWo hbdd hWin
    (fun i => measurableSet_pair_pieceCrescent hcm hρm Jd P i) ζ hζd hζm f hFr hFf G hJ hJG
    h' hT'
  have hval : (fun a : Y => ∫ y in E.val, L a y n) =
      fun a : Y => ∫ y in E.val, H (a, y) n := by
    funext a
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hHe a] with y hy
    rw [hy, hLe' a]
  rw [hval]
  have hHn : StronglyMeasurable fun z : Y × Vec d => H z n :=
    ((measurable_pi_apply n).comp hH).stronglyMeasurable
  exact (hHn.integral_prod_right' (ν := volume.restrict E.val)).measurable

/-- The local integrals of the annular lift are measurable in a parameter on
which the balls, the annulus and the integrals of the datum depend
measurably. -/
theorem measurable_clearing_lift_integral (hd : 3 ≤ d)
    (Bs : X → Set (Label d)) (hBs : Measurable[inferInstance, ballsSigma] Bs)
    (x : X → Vec d) (hx : Measurable x) (R : X → ℝ) (hR : Measurable R)
    (hRp : ∀ a, 0 < R a) (k : ℕ) (g : X → Vec d → ℝ)
    (hg : ∀ E : BoundedBorel (univ : Set (Vec d)), Measurable fun a => ∫ y in E.val, g a y)
    (hgLp : ∀ a, MemLp (g a) (2 * d : ℕ)
      (volume.restrict (clearA (x a) (R a) \ obstacleSet (Bs a))))
    (hloc : ∀ a, LocallyFinite (fun β : Bs a => eBall β.val.center β.val.radius))
    (hpos : ∀ a β, β ∈ Bs a → 0 < β.radius)
    (hfin : ∀ a, (labelsMeeting (clearAplus (x a) (R a)) (Bs a)).Finite)
    (hin : ∀ a (F : Finset (Label d)),
      (↑F : Set (Label d)) = labelsMeeting (clearAplus (x a) (R a)) (Bs a) →
      ∀ i : annularProcessed F (x a) (R a) k,
        Extension.HasLocalInwardDirections (annularCrescent i))
    (hex : ∀ a (F : Finset (Label d)),
      (↑F : Set (Label d)) = labelsMeeting (clearAplus (x a) (R a)) (Bs a) →
      ∃ G, HasAnnularCurrentFormula F (x a) (R a) k
        ((clearA (x a) (R a) \ obstacleSet (Bs a)).indicator (g a)) G)
    (E : BoundedBorel (univ : Set (Vec d))) (n : Fin d) :
    Measurable fun a => ∫ y in E.val, annularCurrentOfFormula
      (annularEncounterList (Bs a) (x a) (R a)) (x a) (R a) k
      ((clearA (x a) (R a) \ obstacleSet (Bs a)).indicator (g a)) y n := by
  classical
  have hd₀ : 0 < d := by omega
  let A (a : X) := clearA (x a) (R a)
  let f (a : X) : Vec d → ℝ := (A a \ obstacleSet (Bs a)).indicator (g a)
  let Fl (a : X) := annularEncounterList (Bs a) (x a) (R a)
  let L (a : X) := annularCurrentOfFormula (Fl a) (x a) (R a) k (f a)
  have hFl (a : X) : (↑(Fl a) : Set (Label d)) =
      labelsMeeting (clearAplus (x a) (R a)) (Bs a) := by
    have h := annularEncounterList_eq (hfin a).toFinset (hfin a).coe_toFinset
    change (↑(annularEncounterList (Bs a) (x a) (R a)) : Set (Label d)) = _
    rw [h, (hfin a).coe_toFinset]
  have hL (a : X) : HasAnnularCurrentFormula (Fl a) (x a) (R a) k (f a) (L a) :=
    annularCurrentOfFormula_spec (hex a (Fl a) (hFl a))
  change Measurable fun a => ∫ y in E.val, L a y n
  obtain ⟨hfLp, hfclass, Fr, hFr, hFf⟩ := exists_clearing_measurable_datum hd Bs hBs x hx R hR
    hRp g hg hgLp hloc hpos
  have hseed (a : X) : ∃ (u : H1Function (A a))
      (h : annularProcessed (Fl a) (x a) (R a) k → Vec d → Vec d),
      Neumann.IsWeakSolution u (f a) 0 ∧
      IsRemovalTuple annularDate annularCrescent (fun i => annularCutoff i.val.val) (f a)
        ((A a).indicator u.grad) h ∧
      L a = incomingCurrent (fun i => (annularDate i).val) (fun i => annularCutoff i.val.val)
        ((A a).indicator u.grad) h 8 k := by
    let : Fintype (annularProcessed (Fl a) (x a) (R a) k) := Fintype.ofFinite _
    obtain ⟨u, h, hu, hT, he⟩ := hL a
    refine ⟨u, h, hu, ?_, ?_⟩
    · convert hT
    · convert he
  choose u h hu hT hLe using hseed
  obtain ⟨J, hJ, hJG⟩ := exists_clearing_measurable_seed hd₀ x hx R hR hRp f hfLp
    (hfclass hfLp) u hu
  obtain ⟨Q, _, I, _, Jd, P, S, lab, hS, hScover, hlab, hpiece⟩ :=
    exists_clearing_configuration_pieces Bs hBs x hx R hR hRp k hloc hpos Fl hFl
  refine measurable_of_countable_subtype_cover S hS hScover fun q => ?_
  choose e he hgen hP using fun a : S q => hpiece q a.val a.property
  have hsub : Measurable fun z : S q × Vec d => (z.1.val, z.2) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hρp (a : S q) (i : I q) : 0 < (lab q i a.val).radius := by
    rw [← he]
    have hmem : ((e a) i).val ∈ (↑(Fl a.val) : Set (Label d)) := ((e a) i).property
    rw [hFl] at hmem
    exact hpos _ _ hmem.1
  exact measurable_clearing_lift_piece (Y := S q) (I := I q) hd₀ k (Jd q) (P q) (fun a i => (lab q i a.val).center)
    (fun a i => (lab q i a.val).radius)
    (fun i => (hlab q i).1.comp measurable_subtype_coe)
    (fun i => (hlab q i).2.comp measurable_subtype_coe) hρp (fun a => x a.val)
    (fun a => R a.val) (fun a => Fl a.val) e (fun a i => congrArg Label.center (he a i))
    (fun a i => congrArg Label.radius (he a i)) hgen hP
    (fun a => hin a.val (Fl a.val) (hFl a.val)) (fun a => f a.val)
    (Fr := fun z => Fr (z.1.val, z.2)) (hFr.comp hsub) (fun a => hFf a.val)
    (fun a => (A a.val).indicator (u a.val).grad) (J := fun z => J (z.1.val, z.2))
    (hJ.comp hsub) (fun a => hJG a.val) (fun a => L a.val)
    (fun a => ⟨h a.val, by convert hT a.val, by convert hLe a.val⟩) E n

end IsotropicDrift.Construction
