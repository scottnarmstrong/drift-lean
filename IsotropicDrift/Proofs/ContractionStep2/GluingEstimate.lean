/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.ContractionStep2.Contrast
import IsotropicDrift.Proofs.ContractionStep2.Endpoint
import IsotropicDrift.Proofs.ContractionStep2.FacePairs
import IsotropicDrift.Proofs.ContractionStep2.GaugeComparison
import IsotropicDrift.Proofs.ContractionStep2.MarkedGeometry
import IsotropicDrift.Proofs.ContractionStep2.Pasting
import IsotropicDrift.Proofs.ContractionStep2.StripScales
import IsotropicDrift.Proofs.ContractionStep2.Strips
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.Deficit.ZeroExtension
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import Mathlib.Topology.MetricSpace.Thickening

/-! # The sensitivity estimate for gluing stage cubes (Section 10) -/

public section

open PDE Filter Set MeasureTheory Matrix Metric
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem labelCountFive_mono {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {I H : Set (Label d)} (hI : I ⊆ H) (hcount : LabelCountFive S H) :
    LabelCountFive S I := by
  intro k y
  have hs : {β ∈ I | β.generation = k ∧ β.center ∈ cube y (S.r k)} ⊆
      {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)} :=
    fun _ h => ⟨hI h.1, h.2⟩
  exact (Set.encard_le_encard hs).trans (hcount k y)

private theorem load_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (p q : Vec d) : 0 ≤ loadEnergy σ p q := by
  change 0 ≤ Sum.elim p q ⬝ᵥ Foundations.bSigma σ *ᵥ Sum.elim p q
  rw [dotProduct_bSigma_mulVec]
  exact add_nonneg
    (mul_nonneg hσ (vecNormSq_nonneg p)) (mul_nonneg (inv_nonneg.mpr hσ) (vecNormSq_nonneg q))

/-- The comparison of the actual parent stage coefficient with the coefficient
pasted from the children, with the exponent and reference form in (Section 10). -/
theorem gluing_comparison_of_inputs (hd : 3 ≤ d)
    (hFacesE : ∃ C : ℝ, ForFacePairs d fun _ _ _ Q _ _ _ a => ∀ (p q : PDE.Vec d) (A : Mat2 d),
        IsCoarseGrainedMatrix Q a A →
        dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) ≤
          C * (PDE.vecNormSq p + PDE.vecNormSq q))
    (hFacesG : ∃ C : ℝ, ForFacePairs d fun _ _ S Q IQ _ K₂ a => LabelCountFive S IQ →
        ∀ (p q : PDE.Vec d) (A : Mat2 d), IsCoarseGrainedMatrix Q a A →
        ∀ (φ : PDE.H10Function Q) (g : PDE.Vec d → PDE.Vec d), IsSolZero Q g →
        cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) =
          1 / 2 * dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) →
        ∀ u v : PDE.H1Function Q,
        (∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x) →
        (∀ᵐ x ∂volume.restrict Q, q + g x =
          PDE.matVecMul (a x) (u.grad x) - PDE.matVecMul (a x).transpose (v.grad x)) →
        VecMemLp (4 * d : ℕ) (Q \ K₂) u.grad ∧
        VecMemLp (4 * d : ℕ) (Q \ K₂) v.grad ∧
        avgLpNorm (4 * d : ℕ) Q ((Q \ K₂).indicator fun x =>
            Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x))) ≤
          ENNReal.ofReal (C * Real.sqrt (PDE.vecNormSq p + PDE.vecNormSq q)))
    (hSens : EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      EventuallyScales (K := K) (α := α) fun S _ =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (x₀ : PDE.Vec d) (R σ : ℝ), 0 < R → 0 < σ →
      ∀ F : Set (PDE.Vec d), IsClosed F → F ⊆ closure (cube x₀ R) →
      ∀ aplus aminus : PDE.Vec d → PDE.Mat d,
        IsCGData (cube x₀ R) aplus → IsCGData (cube x₀ R) aminus →
      ∀ Im Iu : Finset (Label d), (Im : Set (Label d)) ⊆ H → (Iu : Set (Label d)) ⊆ H →
      -- (S1)
      (∀ β ∈ Im, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ F ∩ cube x₀ R) →
      (∀ β ∈ Iu, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ cube x₀ R \ F) →
      -- (S2)
      ∀ (M : ℝ) (Kplus Kminus : Set (PDE.Vec d)), 1 ≤ M → IsClosed Kplus → IsClosed Kminus →
        Kplus ⊆ (⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
          closedEBall β.center (6 * (cRad d * β.radius))) →
        Kminus ⊆ (⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
          closedEBall β.center (6 * (cRad d * β.radius))) →
      ∀ Aplus Aminus : Mat2 d, IsCoarseGrainedMatrix (cube x₀ R) aplus Aplus →
        IsCoarseGrainedMatrix (cube x₀ R) aminus Aminus →
        LoewnerLE Aplus (M • bSigma σ) → LoewnerLE Aminus (M • bSigma σ) →
        (∀ᵐ x ∂volume.restrict (cube x₀ R \ Kplus), matOpNorm (aplus x) ≤ 2) →
        (∀ᵐ x ∂volume.restrict (cube x₀ R \ Kminus), matOpNorm (aminus x) ≤ 2) →
        (∀ (c : PDE.Vec d → PDE.Mat d) (Kc : Set (PDE.Vec d)),
          (c = aplus ∧ Kc = Kplus) ∨ (c = aminus ∧ Kc = Kminus) →
          ∀ (p q : PDE.Vec d) (u v : PDE.H1Function (cube x₀ R)),
            IsCGPotentials (cube x₀ R) c p q u v →
            avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) (cube x₀ R) ((cube x₀ R \ Kc).indicator fun x =>
                Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x) +
                  PDE.vecNormSq (u.grad x + v.grad x) +
                  PDE.vecNormSq (PDE.matVecMul (c x) (u.grad x) -
                    PDE.matVecMul (c x).transpose (v.grad x)))) ≤
              ENNReal.ofReal (M * Real.sqrt (loadEnergy σ p q))) →
      -- (S3)
      ∀ lamStar : ℝ, 0 < lamStar → lamStar ≤ 1 →
        (∀ᵐ x ∂volume.restrict (cube x₀ R \ F), ∀ ξ : PDE.Vec d,
          lamStar * PDE.vecNormSq ξ ≤
              PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (aplus x)) ξ) ∧
            lamStar * PDE.vecNormSq ξ ≤
              PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (aminus x)) ξ)) →
      ∀ (χ : PDE.Vec d → ℝ) (Dχ : PDE.Vec d → PDE.Vec d) (j : PDE.Vec d → PDE.Mat d)
        (Dj : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        IsW1pLocOn (cube x₀ R \ F) (2 * d : ℕ) χ Dχ →
        (∀ i k, IsW1pLocOn (cube x₀ R \ F) (2 * d : ℕ) (fun x => j x i k) (Dj i k)) →
        (∀ᵐ x ∂volume.restrict (cube x₀ R \ F),
          0 < χ x ∧ (j x).transpose = -j x ∧ aplus x = χ x • aminus x - j x) →
      ∀ G : PDE.Vec d → PDE.Vec d,
        (G = fun x k => PDE.matVecMul (aminus x).transpose (Dχ x) k - ∑ i, Dj i k x i) →
        MemLp (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ) (volume.restrict (cube x₀ R \ F)) →
        MemLp (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
          (volume.restrict (cube x₀ R \ F)) →
      -- conclusion `e.lemmaS`
      ∀ p q : PDE.Vec d,
        ENNReal.ofReal |dotProduct (vec2 p q) (Matrix.mulVec (Aplus - Aminus) (vec2 p q))| ≤
          ENNReal.ofReal (E.cDepth ^ (n + 1) * M ^ 2 * loadEnergy σ p q) *
            (ENNReal.ofReal
                (((volume F).toReal / (volume (cube x₀ R)).toReal) ^ (1 - 1 / (2 * (d : ℝ)))) +
              avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) (cube x₀ R)
                (((cube x₀ R \ F) \ ⋃ β ∈ Iu,
                    closedEBall β.center (6 * (cRad d * β.radius))).indicator
                  fun x => matOpNorm (aplus x - aminus x)) +
              ENNReal.ofReal lamStar⁻¹ *
                (eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ)
                    (volume.restrict (cube x₀ R \ F)) +
                  eLpNorm (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
                    (volume.restrict (cube x₀ R \ F)))))
    (hMark : ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ seed : Set (PDE.Vec d), IsClosed seed →
      let F := markedClosure H n seed
      let M := markedLabels H n seed
      IsClosed F ∧ seed ⊆ F ∧
      (∀ x ∈ F, eucInfDist x seed ≤ ENNReal.ofReal (36 * ∑ k ∈ Finset.Icc 9 n, markedMaxRadius H k)) ∧
      (∀ β ∈ H \ M, ENNReal.ofReal (23 * (cRad d * β.radius)) < eucInfDist β.center F) ∧
      (∀ β ∈ M, closedEBall β.center (12 * (cRad d * β.radius)) ⊆ F) ∧
      ∀ (x : PDE.Vec d) (R : ℝ), 0 < R → ∀ I : Finset (Label d), (I : Set (Label d)) ⊆ H →
        let W := cube x R
        (∀ β ∈ I, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W) →
        (∀ β ∈ (I : Set (Label d)) ∩ M,
          closedEBall β.center (9 * (cRad d * β.radius)) ⊆ (F ∩ closure W) ∩ W) ∧
        (∀ β ∈ (I : Set (Label d)) \ M,
          closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W \ (F ∩ closure W))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω, InRealizationSpace p.Lam ω →
      ∀ (y : Vec d) (L R : ℝ), 0 < L → p.S.r n ≤ R →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → Vec d),
        (∀ i, cube (z i) R ⊆ cube y L) →
        Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)) →
        volume (cube y L \ ⋃ i, cube (z i) R) = 0 →
        let W := cube y L
        let st := run.state n ω
        let a := cubeCoeff p.K (holes p st.labels) st ω (run.sigma n) W
        ∃ (c : Vec d → Mat d) (A B : Mat2 d),
          (∀ i, EqOn (cubeCoeff p.K (holes p st.labels) st ω (run.sigma n) (cube (z i) R))
            c (cube (z i) R)) ∧
          IsCGData W a ∧ IsCGData W c ∧
          IsCoarseGrainedMatrix W a A ∧ IsCoarseGrainedMatrix W c B ∧
          ∀ v : Vec2 d, |v ⬝ᵥ (A - B) *ᵥ v| ≤
            p.S.r n ^ (-(1.6 * p.K.tau p.α)) * (v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v) := by
  classical
  obtain ⟨CE, hFaceE⟩ := hFacesE
  obtain ⟨CG, hFaceG⟩ := hFacesG
  let M := 1 + 2 * max 0 CE + 10 * max 0 CG
  have hM : 1 ≤ M := by
    dsimp only [M]
    linarith only [le_max_left 0 CE, le_max_left 0 CG]
  have hME : 2 * max 0 CE ≤ M := by
    dsimp only [M]
    linarith only [le_max_left 0 CG]
  have hMG : 10 * max 0 CG ≤ M := by
    dsimp only [M]
    linarith only [le_max_left 0 CE]
  change ForHierarchyScales d _ at hFaceE hFaceG
  have hGeom := (((hFaceE.and hFaceG).and hMark).and (nominal_face_pair hd)).and (removed_subset_holes hd)
  intro κ
  unfold ForHierarchyScales at hGeom
  unfold EventuallyDim at hGeom hSens ⊢
  filter_upwards [hGeom, hSens] with γA hGeom hSens
  filter_upwards [hGeom, hSens] with cEff hGeom hSens
  filter_upwards [hGeom, hSens] with rSep hGeom hSens
  filter_upwards [hGeom, hSens] with cShell hGeom hSens
  filter_upwards [hGeom, hSens] with cB hGeom hSens
  filter_upwards [hGeom, hSens] with cCap hGeom hSens
  filter_upwards [hGeom, hSens] with cDep hGeom hSens
  filter_upwards [hGeom, hSens] with c0 hGeom hSens
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize hGeom K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize hSens K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  obtain ⟨m₁, hm₁⟩ := eventually_hierarchy_strip_width K hα
  obtain ⟨m₂, hm₂⟩ := eventually_gluing_volume_error K hd hα E.cDepth M (4 * (d : ℝ))
    E.one_le_cDepth (by positivity)
  have ht := K.tau_pos hα
  obtain ⟨m₃, hm₃⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 8 (s := 1.95 * K.tau α)
    (by positivity)
  unfold EventuallyScales at hGeom hSens ⊢
  filter_upwards [hGeom, hSens, eventually_ge_atTop m₁, eventually_ge_atTop m₂, eventually_ge_atTop m₃]
    with m hGeom hSens hm₁' hm₂' hm₃'
  have hLt : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η < K.c0 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds K.c0_pos)
  filter_upwards [hGeom, hSens, hLt] with η hGeom hSens hη
  intro S hm Lam hLam hLamη Ω _ P _ a bs _ _ _ _ _ kit _ run n hRun hInd ω hω
    y L R hL hR ι _ _ z hsub hdisj hfull W st aW
  obtain ⟨⟨⟨⟨hFaceE, hFaceG⟩, hMark⟩, hPair⟩, hRemoved⟩ := hGeom S hm
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  let Q : ι → Set (Vec d) := fun i => cube (z i) R
  let H := st.labels
  let σ := run.sigma n
  let r := S.r n
  let b := r ^ (1 - 1.95 * K.tau α)
  let cQ := fun i => cubeCoeff K (holes p H) st ω σ (Q i)
  let c := fun x => ∑ i, (Q i).indicator (cQ i) x
  have hLam' : Lam ≤ 1 + K.c0 := hLamη.trans (add_le_add_right hη.le _)
  have hσ : 1 / 2 ≤ σ ∧ σ ≤ 2 := by
    have hh := abs_le.mp hInd.h3_sigma
    change 1 / 2 ≤ run.sigma n ∧ run.sigma n ≤ 2
    exact ⟨by linarith only [hh.1, K.cEff_le], by linarith only [hh.2, K.cEff_le]⟩
  have hσ₀ : 0 < σ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hσ.1
  have hH := (hInd.h2 ω hω).1
  obtain ⟨hwidth, hbudget⟩ := hm₁ S (hm ▸ hm₁') n H hH
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  have hb : 0 < b := Real.rpow_pos_of_pos hr _
  have hpow : b * r ^ (1.95 * K.tau α) = r := by
    dsimp only [b]
    rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_one]
  have hrb : 0 < R - 4 * b := by
    have hh := mul_le_mul_of_nonneg_left (hm₃ S (hm ▸ hm₃') n) hb.le
    change b * 8 ≤ b * r ^ (1.95 * K.tau α) at hh
    rw [hpow] at hh
    linarith only [hh, hR, hb]
  let IPlus := {β ∈ H | eBall β.center (K.rSep * β.radius) ⊆ W}
  let IMinus := {β ∈ H | ∃ i, eBall β.center (K.rSep * β.radius) ⊆ Q i}
  have hIPlus : IPlus ⊆ H := fun _ h => h.1
  have hIMinus : IMinus ⊆ IPlus := fun β h =>
    ⟨h.1, let ⟨i, hi⟩ := h.2; hi.trans (hsub i)⟩
  have hdetPlus : ∀ β ∈ IPlus, eBall β.center (K.rSep * β.radius) ⊆ W := fun _ h => h.2
  have hdetMinus : ∀ β ∈ IMinus, eBall β.center (K.rSep * β.radius) ⊆ W :=
    fun β h => hdetPlus β (hIMinus h)
  let K₁Plus := closure (fixedObstacle 2.05 (nominalList IPlus))
  let K₂Plus := closure (fixedObstacle 2.50 (nominalList IPlus))
  let K₁Minus := closure (fixedObstacle 2.05 (nominalList IMinus))
  let K₂Minus := closure (fixedObstacle 2.50 (nominalList IMinus))
  obtain ⟨hFin, hK₁Plus, hnestPlus, hK₂Plus, h9⟩ := hPair n H hH y L IPlus hIPlus hdetPlus
  obtain ⟨_, hK₁Minus, hnestMinus, hK₂Minus, _⟩ := hPair n H hH y L IMinus (hIMinus.trans hIPlus) hdetMinus
  let I := hFin.toFinset
  have hI : (I : Set (Label d)) = IPlus := hFin.coe_toFinset
  have hW := PoincareForms.isOpenBoundedConvexDomain_cube y L
  have hopen (i : ι) : IsOpen (Q i) := PoincareForms.isOpen_cube _ _
  have hDataPlus : IsCGData W aW := isCGData_cubeCoeff_of_induction hRun hInd hLam hω y L
  have hDataQ (i : ι) : IsCGData (Q i) (cQ i) :=
    isCGData_cubeCoeff_of_induction hRun hInd hLam hω (z i) R
  have hDataMinus : IsCGData W c := isCGData_sum_indicator_of_tiling hW.isOpen
    hW.isBoundedDomain.isBounded hsub hdisj hfull cQ hDataQ
  let A := coarseGrainedMatrix W aW hDataPlus
  let B := coarseGrainedMatrix W c hDataMinus
  have hA := (coarseGrainedMatrix_spec hDataPlus).1
  have hB := (coarseGrainedMatrix_spec hDataMinus).1
  have hNearPlus : IsNearIdentityOff K.cEff W K₁Plus aW :=
    cubeCoeff_nearIdentityOff_of_induction hRun hInd hLam hLam' hω y L K₁Plus isClosed_closure
      (hRemoved n H hH).1 fun β hβ hdet x hx =>
        hK₁Plus (mem_iUnion₂.mpr ⟨β, ⟨hβ, hdet⟩, hx⟩)
  have hNearQ (i : ι) : IsNearIdentityOff K.cEff (Q i) K₁Minus (cQ i) :=
    cubeCoeff_nearIdentityOff_of_induction hRun hInd hLam hLam' hω (z i) R K₁Minus isClosed_closure
      (hRemoved n H hH).1 fun β hβ hdet x hx =>
        hK₁Minus (mem_iUnion₂.mpr ⟨β, ⟨hβ, i, hdet⟩, hx⟩)
  have hNearMinus : IsNearIdentityOff K.cEff W K₁Minus c :=
    isNearIdentityOff_sum_indicator_of_tiling isClosed_closure hopen hsub hdisj hfull cQ hNearQ hDataMinus
  have hrad : (1 : ℝ) ≤ 2 * cRad d := by
    unfold cRad
    have hp : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    linarith only [hp]
  have hRadii (J : Set (Label d)) (hJ : J ⊆ H) (β : Label d) (hβ : β ∈ J) :
      β.radius ≤ β.radius ∧ β.radius ≤ 2 * cRad d * β.radius :=
    ⟨le_rfl, le_mul_of_one_le_left (hH.1.1 β (hJ hβ)).1.le hrad⟩
  have hCountPlus := labelCountFive_mono hIPlus (hInd.h2 ω hω).2
  have hCountMinus := labelCountFive_mono (hIMinus.trans hIPlus) (hInd.h2 ω hω).2
  have hc : 2 * K.cEff ≤ 1 := by linarith only [K.cEff_le]
  have eplus := hFaceE n H hH y L hL IPlus hIPlus hdetPlus Label.radius (hRadii IPlus hIPlus)
    2.05 2.50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) aW hNearPlus
  have eminus := hFaceE n H hH y L hL IMinus (hIMinus.trans hIPlus) hdetMinus Label.radius (hRadii IMinus (hIMinus.trans hIPlus))
    2.05 2.50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c hNearMinus
  have gplus := hFaceG n H hH y L hL IPlus hIPlus hdetPlus Label.radius (hRadii IPlus hIPlus)
    2.05 2.50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) aW hNearPlus hCountPlus
  have gminus := hFaceG n H hH y L hL IMinus (hIMinus.trans hIPlus) hdetMinus Label.radius (hRadii IMinus (hIMinus.trans hIPlus))
    2.05 2.50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c hNearMinus hCountMinus
  obtain ⟨haM, hna, hga⟩ := gauge_endpoint_of_faces_bounds hc isClosed_closure hnestPlus hσ.1 hσ.2
    (le_max_left 0 CE) (le_max_left 0 CG) hME hMG hDataPlus hNearPlus hA
    (fun p q => (eplus p q A hA).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))))
    (fun p q φ g hg he u v hφ hg' => ((gplus p q A hA φ g hg he u v hφ hg').2.2).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))))
  obtain ⟨hbM, hnb, hgb⟩ := gauge_endpoint_of_faces_bounds hc isClosed_closure hnestMinus hσ.1 hσ.2
    (le_max_left 0 CE) (le_max_left 0 CG) hME hMG hDataMinus hNearMinus hB
    (fun p q => (eminus p q B hB).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))))
    (fun p q φ g hg he u v hφ hg' => ((gminus p q B hB φ g hg he u v hφ hg').2.2).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))))
  let seed := cthickening b (⋃ i, frontier (Q i))
  let F := markedClosure H n seed ∩ closure W
  obtain ⟨hF, hseed, hFsub, hV, Im, Iu, hpart, hm', hu'⟩ := marked_closure_tiling_strip y z hL hb.le hrb
    hsub hdisj hfull n I (hI ▸ hIPlus) hbudget (fun β hβ => h9 β (by rw [← hI]; exact hβ)) (hMark n H hH)
  have hparts : (Im : Set (Label d)) ∪ Iu = IPlus := hpart.trans hI
  have hmH : (Im : Set (Label d)) ⊆ H := fun β hβ => hIPlus (hparts ▸ Or.inl hβ)
  have huH : (Iu : Set (Label d)) ⊆ H := fun β hβ => hIPlus (hparts ▸ Or.inr hβ)
  have heq : EqOn aW c (W \ F) := cubeCoeff_eqOn_pasted_off_strip K (holes p H) st ω σ b hb.le
    hW.isOpen hopen hsub hdisj hfull (fun β hβ => (hH.1.1 β hβ).1) hwidth hseed
  have hGa := hSens S hm n H hH y L σ hL hσ₀ F hF hFsub aW c hDataPlus hDataMinus Im Iu hmH huH
    hm' hu' M K₂Plus K₂Minus hM isClosed_closure isClosed_closure
    (hparts ▸ hK₂Plus) (hparts ▸ (hK₂Minus.trans (iUnion_mono fun β => iUnion_mono' fun hβ =>
      ⟨hIMinus hβ, le_rfl⟩))) A B hA hB haM hbM hna hnb (by
        rintro a K (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hga
        · exact hgb)
  have hcmp := gauge_comparison_of_eqOn hDataPlus hDataMinus hF heq Iu hGa
  refine ⟨c, A, B, fun i x hx => (glued_apply_of_mem hdisj cQ hx).symm, hDataPlus, hDataMinus, hA, hB, ?_⟩
  let f := (volume F).toReal / (volume W).toReal
  have hf : 0 ≤ f := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hnorm : f ≤ 4 * (d : ℝ) * r ^ (-(1.95 * K.tau α)) := by
    refine hV.trans ?_
    have he : b = r * r ^ (-(1.95 * K.tau α)) := by
      dsimp only [b]
      conv_rhs => lhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr, sub_eq_add_neg]
    rw [he, ← mul_assoc, mul_right_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (hr.trans_le hR)).mpr hR)
  have herr := hm₂ S (hm ▸ hm₂') n f hf hnorm
  intro v
  rw [← Sum.elim_comp_inl_inr v]
  let p' := v ∘ Sum.inl
  let q' := v ∘ Sum.inr
  have hd₀ := load_nonneg hσ₀.le p' q'
  have hnon : 0 ≤ E.cDepth ^ (n + 1) * M ^ 2 :=
    mul_nonneg (pow_nonneg (zero_le_one.trans E.one_le_cDepth) _) (sq_nonneg M)
  have hh := hcmp p' q'
  rw [← ENNReal.ofReal_mul (mul_nonneg hnon hd₀)] at hh
  have hh' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  calc
    _ ≤ _ := hh'
    _ = (E.cDepth ^ (n + 1) * M ^ 2 * f ^ (1 - 1 / (2 * (d : ℝ)))) * loadEnergy σ p' q' := by
      dsimp only [f]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right herr hd₀

end IsotropicDrift.Construction
