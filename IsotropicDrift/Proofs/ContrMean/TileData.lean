/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
import IsotropicDrift.Proofs.ContrLocality.HoleLocality
import IsotropicDrift.Proofs.ContrLocality.PendingMeasurable
import IsotropicDrift.Proofs.ContrLocality.TileMatrix
import IsotropicDrift.Proofs.ContrLocality.Transport
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.RunExists.LabelWidth
import IsotropicDrift.Foundations.RunObligations.CubeCoeff
import IsotropicDrift.Foundations.RunObligations.HoleCovariance
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # The stage tile matrices as random variables (Section 10)

For a cube `Q` of side `R`, the coarse-grained matrix `A(Q; a_n^{∂Q})` is
`F_{m_n}(Q^{(15 r_n)})`-measurable; it factors through the local integrals of the realization, and
integer translations move the cube and the realization together. -/

public section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace IsotropicDrift.Construction.ContrMean

variable {d : ℕ}

/-- The stage coefficient `a_n^{∂Q}` on the cube `Q` of side `R` centred at `x`. -/
@[expose] noncomputable def stageCoeff (p : ConstructionParams d) (run : Run d) (n : ℕ)
    (x : PDE.Vec d) (R : ℝ) (ω : Realization d) : PDE.Vec d → PDE.Mat d :=
  cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n) (cube x R)

/-- A matrix function on the realization space which is `F_m(W)`-measurable factors through an
`F_m(W)`-measurable function on the probability space. -/
theorem exists_fieldSigma_matrix {Ω : Type*} {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {Lam : ℝ} {m : ℕ} {W : Set (PDE.Vec d)}
    {f : RealSpace d Lam → Mat2 d}
    (hf : ∀ i j, Measurable[realSigmaOn Lam m W] fun ω => f ω i j) :
    ∃ X : Ω → Mat2 d, (∀ i j, Measurable[fieldSigma a bs m W] fun ω => X ω i j) ∧
      ∀ (ω : Ω) (h : InRealizationSpace Lam (realize a bs ω)), X ω = f ⟨realize a bs ω, h⟩ := by
  let T (ω : Realization d) (E : BoundedBorel W) : PDE.Mat d × (Fin (m + 1) → PDE.Vec d) :=
    ((restrictField W ω.a ω.b E).1, fun k : Fin (m + 1) => (restrictField W ω.a ω.b E).2 k)
  have hcomap : realSigmaOn (d := d) Lam m W =
      MeasurableSpace.comap (T ∘ (Subtype.val : RealSpace d Lam → Realization d))
        inferInstance := by
    unfold realSigmaOn realSigma
    rw [MeasurableSpace.comap_comp]
  have hentry (i j : Fin d ⊕ Fin d) : ∃ g : (BoundedBorel W →
      PDE.Mat d × (Fin (m + 1) → PDE.Vec d)) → ℝ, Measurable g ∧
      (fun ω : RealSpace d Lam => f ω i j) = g ∘ (T ∘ Subtype.val) := by
    have h := hf i j
    rw [hcomap] at h
    exact h.exists_eq_measurable_comp
  choose g hg hfg using hentry
  refine ⟨fun ω => Matrix.of fun i j => g i j (T (realize a bs ω)), fun i j => ?_,
    fun ω h => ?_⟩
  · have hT : Measurable[fieldSigma a bs m W] fun ω => T (realize a bs ω) :=
      comap_measurable _
    exact (hg i j).comp hT
  · ext i j
    exact (congrFun (hfg i j) ⟨realize a bs ω, h⟩).symm

/-- A matrix function on the realization space which is `F_m(W)`-measurable factors measurably
through the local integrals of the whole realization. -/
theorem exists_univ_factor {Lam : ℝ} {m : ℕ} {W : Set (PDE.Vec d)}
    {f : RealSpace d Lam → Mat2 d}
    (hf : ∀ i j, Measurable[realSigmaOn Lam m W] fun ω => f ω i j) :
    ∃ Φ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) → Mat2 d,
      (∀ i j, Measurable fun s => Φ s i j) ∧
        ∀ ω : RealSpace d Lam, Φ (restrictField Set.univ ω.1.a ω.1.b) = f ω := by
  let res (s : BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d))
      (E : BoundedBorel W) : PDE.Mat d × (Fin (m + 1) → PDE.Vec d) :=
    ((s ⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩).1,
      fun k => (s ⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩).2 k)
  have hres : Measurable res := by
    refine Measurable.of_eval fun E => Measurable.prodMk (measurable_pi_apply _).fst ?_
    exact Measurable.of_eval fun k => (measurable_pi_apply k.val).comp
      (measurable_pi_apply (⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩ :
        BoundedBorel (Set.univ : Set (PDE.Vec d)))).snd
  let T (ω : RealSpace d Lam) := res (restrictField Set.univ ω.1.a ω.1.b)
  have hcomap : realSigmaOn Lam m W = MeasurableSpace.comap T inferInstance := by
    unfold realSigmaOn realSigma
    rw [MeasurableSpace.comap_comp]
    rfl
  have hentry (i j : Fin d ⊕ Fin d) : ∃ g : (BoundedBorel W →
      PDE.Mat d × (Fin (m + 1) → PDE.Vec d)) → ℝ, Measurable g ∧
      (fun ω : RealSpace d Lam => f ω i j) = g ∘ T := by
    have h := hf i j
    rw [hcomap] at h
    exact h.exists_eq_measurable_comp
  choose g hg hfg using hentry
  refine ⟨fun s => Matrix.of fun i j => g i j (res s), fun i j => (hg i j).comp hres,
    fun ω => ?_⟩
  ext i j
  exact (congrFun (hfg i j) ω).symm

/-- Under the induction hypothesis every label of a realization of the realization space has
generation at most `n`. -/
theorem stage_generation_le {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hInd : InductionHypothesis p kit P X run n) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) : ∀ β ∈ (run.state n ω).labels, β.generation ≤ n :=
  fun β hβ => ((hInd.h2 ω hω).1.1.1 β hβ).2.2

/-- The cube coefficient reads only the values `(ρ, h, 𝒫, ℋ)` of the state. -/
private theorem stageCoeff_congr_sameValues (K : DimensionalConstants d) (D : Set (Hole d))
    {st st' : State d} (h : st.SameValues st') (ω : Realization d) (σ : ℝ)
    (Q : Set (PDE.Vec d)) : cubeCoeff K D st ω σ Q = cubeCoeff K D st' ω σ Q := by
  obtain ⟨hρ, hh, hl, hp⟩ := h
  unfold cubeCoeff State.coeff
  rw [hρ, hh, hl, hp]

private theorem cube_shift_image (x : PDE.Vec d) (R : ℝ) (z : Fin d → ℤ) :
    (fun u : PDE.Vec d => u - latticePoint z) '' cube (x + latticePoint z) R = cube x R := by
  have hmem (u : PDE.Vec d) : u + latticePoint z ∈ cube (x + latticePoint z) R ↔
      u ∈ cube x R := by
    simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo, Pi.add_apply]
    exact forall_congr' fun i => ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
      fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine (hmem _).mp ?_
    rwa [sub_add_cancel]
  · intro hu
    exact ⟨u + latticePoint z, (hmem u).mpr hu, add_sub_cancel_right u _⟩

/-- Integer translations move the realization and the cube of the stage coefficient together
(Section 10, (H1)). -/
theorem stageCoeff_shift {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hInd : InductionHypothesis p kit P X run n) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (z : Fin d → ℤ) (x : PDE.Vec d) (R : ℝ) :
    stageCoeff p run n x R (ω.shift z) =
      fun u => stageCoeff p run n (x + latticePoint z) R ω (u + latticePoint z) := by
  have hS := hInd.h1_state.2.1 z ω
  let e : PDE.Vec d ≃ₜ PDE.Vec d := Homeomorph.addRight (-latticePoint z)
  have he (u v : PDE.Vec d) :
      PDE.vecEuclideanNorm (e u - e v) = PDE.vecEuclideanNorm (u - v) :=
    congrArg PDE.vecEuclideanNorm (add_sub_add_right_eq_sub u v (-latticePoint z))
  have hholes : holes p (run.state n (ω.shift z)).labels =
      (fun h : Hole d => (⟨(· - latticePoint z) '' h.carrier,
        h.rootCenter - latticePoint z, h.rootRadius⟩ : Hole d)) ''
        holes p (run.state n ω).labels := by
    have hl : (run.state n (ω.shift z)).labels =
        mapLabel e '' (run.state n ω).labels := hS.2.2.1
    have heq : (fun u : PDE.Vec d => u - latticePoint z) = e :=
      funext fun u => sub_eq_add_neg _ _
    have hroot (h : Hole d) : h.rootCenter - latticePoint z = e h.rootCenter :=
      sub_eq_add_neg _ _
    unfold holes
    rw [hl, holeSet_image e he _ n (stage_generation_le hInd hω), heq]
    simp only [hroot]
  have h := cubeCoeff_shift p.K (holes p (run.state n ω).labels) (run.state n ω) ω
    (run.sigma n) (cube (x + latticePoint z) R) z
  rw [← hholes, cube_shift_image, ← stageCoeff_congr_sameValues _ _ hS] at h
  exact h

/-- A coarse-grained matrix of the translated cube for `ω` is a coarse-grained matrix of the cube
for the translated realization. -/
theorem isCoarseGrainedMatrix_shift {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
    (hLam : 1 ≤ p.Lam) {ω : Realization d} (hω : InRealizationSpace p.Lam ω)
    (z : Fin d → ℤ) (x : PDE.Vec d) (R : ℝ) {M : Mat2 d}
    (hM : IsCoarseGrainedMatrix (cube (x + latticePoint z) R)
      (stageCoeff p run n (x + latticePoint z) R ω) M) :
    IsCoarseGrainedMatrix (cube x R) (stageCoeff p run n x R (ω.shift z)) M := by
  have hData : IsCGData (cube (x + latticePoint z) R)
      (stageCoeff p run n (x + latticePoint z) R ω) :=
    isCGData_cubeCoeff_of_induction hRun hInd hLam hω _ R
  have h := cgData_translate (-latticePoint z) ⟨hData, hM⟩
  have hV : PDE.translateSet (-latticePoint z) (cube (x + latticePoint z) R) = cube x R := by
    rw [← cube_shift_image x R z]
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, sub_eq_add_neg _ _⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, sub_eq_add_neg _ _⟩
  have hc : (fun u => stageCoeff p run n (x + latticePoint z) R ω (u - -latticePoint z)) =
      stageCoeff p run n x R (ω.shift z) := by
    rw [stageCoeff_shift hInd hω z x R]
    simp only [sub_neg_eq_add]
  rw [hV, hc] at h
  exact h.2

/-- For a large base scale every stage tile matrix is measurable in the window of reach
`15 r_n` (Section 10). -/
theorem stage_tile_measurable (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ), 1 ≤ Lam →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Realization d)
        (kit : Kit d) (run : Run d) (n : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ hData : (∀ ω : RealSpace d Lam, IsCGData (cube x R) (stageCoeff p run n x R ω.val)),
      Measurable[realSigmaOn Lam (S.m n) (thicken (15 * S.r n) (cube x R))]
        (fun ω : RealSpace d Lam => coarseGrainedMatrix (cube x R)
          (stageCoeff p run n x R ω.val) (hData ω)) := by
  have hscales := ForHierarchyScales.and (existsrun_label_width (d := d))
    (ForHierarchyScales.and (pendingMaterial_local hd)
      (measurableSet_mem_pendingMaterial.{0} hd))
  refine ForHierarchyScales.mono hscales ?_
  intro K α S ⟨hwidth, hlocal, hpend⟩ E η Lam hLam Ω _ P X kit run n p hRun hInd x R hR hData
  exact measurable_tileMatrix hRun hInd hLam (hwidth n) (hlocal n)
    (fun H Q => hpend n H Q) x hR hData

/-- The stage tile matrix of a cube of side `R`: an `F_{m_n}(Q^{(15 r_n)})`-measurable version on
the probability space, and a measurable function of the local integrals of the realization. -/
theorem exists_tile_field {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hmeas : ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ hData : (∀ ω : RealSpace d p.Lam, IsCGData (cube x R) (stageCoeff p run n x R ω.val)),
      Measurable[realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube x R))]
        (fun ω : RealSpace d p.Lam => coarseGrainedMatrix (cube x R)
          (stageCoeff p run n x R ω.val) (hData ω)))
    (x : PDE.Vec d) {R : ℝ} (hR : 0 < R) :
    ∃ (Y : Ω → Mat2 d)
      (Φ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) → Mat2 d),
      (∀ i j, Measurable[fieldSigma a bs (p.S.m n) (thicken (15 * p.S.r n) (cube x R))]
        fun ω => Y ω i j) ∧
      (∀ i j, Measurable fun s => Φ s i j) ∧
      (∀ ω, InRealizationSpace p.Lam (realize a bs ω) →
        IsCoarseGrainedMatrix (cube x R) (stageCoeff p run n x R (realize a bs ω)) (Y ω)) ∧
      (∀ ω : RealSpace d p.Lam, IsCoarseGrainedMatrix (cube x R)
        (stageCoeff p run n x R ω.val) (Φ (restrictField Set.univ ω.1.a ω.1.b))) := by
  have hData (ω : RealSpace d p.Lam) : IsCGData (cube x R) (stageCoeff p run n x R ω.val) :=
    isCGData_cubeCoeff_of_induction hRun hInd hLam ω.property x R
  let f (ω : RealSpace d p.Lam) : Mat2 d :=
    coarseGrainedMatrix (cube x R) (stageCoeff p run n x R ω.val) (hData ω)
  have hfm := hmeas x R hR hData
  have hf (i j : Fin d ⊕ Fin d) : Measurable[realSigmaOn p.Lam (p.S.m n)
      (thicken (15 * p.S.r n) (cube x R))] fun ω => f ω i j := by
    let : MeasurableSpace (RealSpace d p.Lam) :=
      realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube x R))
    exact hfm.eval_matrix (i := i) (j := j)
  have hspec (ω : RealSpace d p.Lam) :
      IsCoarseGrainedMatrix (cube x R) (stageCoeff p run n x R ω.val) (f ω) :=
    (coarseGrainedMatrix_spec (hData ω)).1
  obtain ⟨Y, hY, hYf⟩ := exists_fieldSigma_matrix (a := a) (bs := bs) hf
  obtain ⟨Φ, hΦ, hΦf⟩ := exists_univ_factor hf
  refine ⟨Y, Φ, hY, hΦ, fun ω hω => ?_, fun ω => ?_⟩
  · rw [hYf ω hω]
    exact hspec ⟨_, hω⟩
  · rw [hΦf ω]
    exact hspec ω

end IsotropicDrift.Construction.ContrMean

end
