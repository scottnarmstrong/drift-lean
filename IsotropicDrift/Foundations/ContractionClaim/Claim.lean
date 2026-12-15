/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.GluedFields
public import IsotropicDrift.Foundations.ContractionClaim.ChildGrid
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Foundations.LABlocks.OpNorm
public import PDEFoundation.PDE.HarmonicDerivativeBounds
import IsotropicDrift.Foundations.ContractionClaim.ExpectedReadout
import IsotropicDrift.Foundations.ContractionClaim.CenteredMean
import IsotropicDrift.Foundations.ContractionClaim.CenteredCurrent
import IsotropicDrift.Foundations.ContractionClaim.AnnealedMean
import IsotropicDrift.Foundations.ContractionClaim.ChildCount
import IsotropicDrift.Foundations.ContractionClaim.Fluctuation
import IsotropicDrift.Foundations.ContractionClaim.PairExpectation
import IsotropicDrift.Foundations.ContractionClaim.ContractionAlgebra
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import PDEFoundation.Ambient.Basis

/-! # The contraction Claim

The paper, Section 10, with the two use
sites in the paper. The approximation in Section 8
is an explicit premise, as are the radius and coverage data at Section 10.
The coefficient expectations in (a) are finite entrywise expectations.
-/

public section

open MeasureTheory ProbabilityTheory Matrix PDE Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator ContDiff

namespace IsotropicDrift.Foundations.ContractionClaim

open PoincareForms

private theorem smallness_controls_contrast {d : ℕ} {C κ θ ξ₁ : ℝ}
    (hC : 1 ≤ C) (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hξ₁ : 0 ≤ ξ₁)
    (hsmall : C * ((κ ^ 2 + θ ^ min (1 / 2 : ℝ) (2 / (d : ℝ))) + ξ₁) ≤ 1 / 4) :
    κ ≤ 1 / 2 ∧ θ ∈ Icc (0 : ℝ) 1 := by
  let δ := θ ^ min (1 / 2 : ℝ) (2 / (d : ℝ))
  have hδ : 0 ≤ δ := Real.rpow_nonneg hθ _
  have hξ : 0 ≤ κ ^ 2 + δ + ξ₁ := add_nonneg (add_nonneg (sq_nonneg _) hδ) hξ₁
  have h := (le_mul_of_one_le_left hξ hC).trans hsmall
  change κ ^ 2 + δ + ξ₁ ≤ 1 / 4 at h
  refine ⟨(sq_le_sq₀ hκ (by norm_num)).1 (by linarith only [h, hδ, hξ₁]), hθ, ?_⟩
  by_contra! ht
  have ho : 1 ≤ δ := Real.one_le_rpow ht.le (by positivity)
  linarith only [h, ho, sq_nonneg κ, hξ₁]

/-- Conditional form of the Claim (Section 10). The dimensional constant Cₕ
is the uniform constant in the explicit harmonic input (Section 8 and
Section 10). The current premises are at the reference cube. The gradient and
Hessian of g are its actual derivatives. -/
theorem contraction_claim (d : ℕ) (hd : 3 ≤ d) (Cₕ : ℝ) (hCₕ : 0 ≤ Cₕ) :
    ∃ (C₁ : ℝ) (k m : ℕ), ∃ hodd : (3 : ℕ) ^ k = 2 * m + 1,
    1 ≤ C₁ ∧ 2080 * Real.sqrt d ≤ (3 : ℝ) ^ k ∧
    C₁ * ((3 : ℝ) ^ k)⁻¹ ^ 2 ≤ 1 / 4 ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ (w : Vec d) (R : ℝ) (hR : 1 ≤ R) (σ : ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 →
    ∀ (transposed : Bool) (cEff κ θ ξ₁ : ℝ), 0 < κ → κ ≤ 2 * cEff → 0 ≤ θ → 0 ≤ ξ₁ →
    let L := (3 : ℝ) ^ k
    let ℓ := L * R
    let s := ℓ / 16
    let W := cube w ℓ
    let z := childCenter w R m
    let Q := fun i => cube (z i) R
    let i₀ : Fin d → Fin (2 * m + 1) := fun _ => ⟨0, by omega⟩
    let hsub : ∀ i, Q i ⊆ W := by
      simpa only [Q, z, W, ℓ, L, ← hodd, Nat.cast_pow, Nat.cast_ofNat] using
        (child_grid_tiles w (zero_lt_one.trans_le hR) m).1
    ∀ (c : Ω → Vec d → Mat d) (hc : ∀ u, IsCGData W (c u)),
    let A := fun u => coarseGrainedMatrix W (c u) (hc u)
    let cQ := fun i u => IsCGData.restrict_domain (hc u) (isOpen_cube _ _) (hsub i)
    let B := fun i u => coarseGrainedMatrix (Q i) (c u) (cQ i u)
    let datum := fun i u => centeredCoefficientDatum (z i) R (c u)
    (∀ i, IdentDistrib (datum i) (datum i₀) μ μ) →
    (∀ i j, (∀ x ∈ Q i, ∀ y ∈ Q j, 64 * R ≤ dist x y) → IndepFun (datum i) (datum j) μ) →
    (∀ i j, Integrable (fun u => A u i j) μ) →
    (∀ i j, Integrable (fun u => B i₀ u i j) μ) →
    (∀ O : Mat d, Homogenization.IsSignedPermutationMatrix O →
      diagBlock Oᵀ * expectedMatrix A μ * diagBlock O = expectedMatrix A μ) →
    (∀ O : Mat d, Homogenization.IsSignedPermutationMatrix O →
      diagBlock Oᵀ * expectedMatrix (B i₀) μ * diagBlock O = expectedMatrix (B i₀) μ) →
    (∀ u, ∃ Bs : Set (Label d),
      (∃ (params : Construction.ConstructionParams d) (n : ℕ), Construction.IsFixedObstacleBalls params n Bs) ∧
      let K := Construction.obstacleSet Bs
      let U₂ := eBall w (ℓ / 8)
      let U₁ := eBall w (ℓ / 10)
      (∀ᵐ x ∂volume.restrict W, x ∉ K → MatOpNormLE (c u x - 1) κ) ∧
      (∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ U₂).Nonempty →
        β.radius ≤ Construction.etaExt d * s) ∧
      volume.real (U₁ ∩ (⋃ β ∈ {β ∈ Bs | (closure (eBall β.center β.radius) ∩ U₂).Nonempty},
        eBall β.center (1.5 * β.radius))) ≤ θ * volume.real U₁ ∧
      volume.real (euclideanBall w s ∩ K) ≤ θ * volume.real (euclideanBall w (1.6 * s)) ∧
      ∀ (v : H1Function W),
        (∀ ψ : H10Function W,
          ∫ x in W, vecDot ((deficitCoefficient transposed (c u) x)ᵀ *ᵥ v.grad x) (ψ.grad x) = 0) →
        let N := Real.sqrt (integralAverage (euclideanBall w (4 * s))
          (Kᶜ.indicator fun x => vecEuclideanNorm (v.grad x) ^ 2))
        ∃ g : Vec d → ℝ,
          ContDiffOn ℝ (⊤ : ℕ∞) g (euclideanBall w (1.55 * s)) ∧
          (∀ x ∈ euclideanBall w (1.55 * s), euclideanCoordLaplacian g x = 0) ∧
          (∀ x ∈ euclideanBall w (1.51 * s), vecEuclideanNorm (classicalGradient g x) ≤ Cₕ * N) ∧
          (∀ x ∈ euclideanBall w s, ∀ v₀ : Vec d,
            vecEuclideanNorm (fderiv ℝ (classicalGradient g) x v₀) ≤
              Cₕ * s⁻¹ * N * vecEuclideanNorm v₀) ∧
          Real.sqrt (integralAverage (euclideanBall w (1.45 * s)) (fun x =>
            Kᶜ.indicator (fun y => vecEuclideanNorm (v.grad y - classicalGradient g y) ^ 2) x +
            K.indicator (fun y => vecEuclideanNorm (CFC.sqrt (symmPart (c u y)) *ᵥ v.grad y) ^ 2) x)) ≤
            Cₕ * (κ + θ ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) * N) →
    (∀ u i (a : Vec d), ∃ J : Vec d → Vec d,
      IsSolenoidalZero (cube 0 R) (fun x => J x - a) ∧
      (⨍ x in cube 0 R, vecEuclideanNorm (ellipticNormalizer (c u (z i + x)) *ᵥ J x - a) ^ 2) ≤
        ξ₁ * vecEuclideanNorm a ^ 2) →
    let ξ := κ ^ 2 + θ ^ min (1 / 2 : ℝ) (2 / (d : ℝ))
    C₁ * (ξ + ξ₁) ≤ 1 / 4 →
    ∃ aW bW mW aR bR mR : ℝ,
      expectedMatrix A μ = scalarBlocks aW bW mW ∧
      expectedMatrix (B i₀) μ = scalarBlocks aR bR mR ∧
      let D := deficit aR bR mR σ (deficitSign transposed)
      let E := deficit aW bW mW σ (deficitSign transposed)
      let T := deficitT aR bR σ
      let ν := 1 / (4 * C₁)
      E ≤ (1 - 2 * ν) * D + 2 * (T - D) ^ 2 := by
  classical
  have hd' : 0 < d := by omega
  obtain ⟨c₀, hc₀, hcount⟩ := exists_child_volume_fraction d
  obtain ⟨C, hC, hfluct⟩ := exists_paired_fluctuation_bound d hd' Cₕ hCₕ c₀ hc₀
  let C₁ := C + 2
  have hC₁ : 1 ≤ C₁ := by dsimp only [C₁]; linarith only [hC]
  obtain ⟨k, hscale, _, hsmallK⟩ := exists_scale d hC₁
  obtain ⟨m, hodd⟩ : Odd ((3 : ℕ) ^ k) := (show Odd (3 : ℕ) by decide).pow
  refine ⟨C₁, k, m, hodd, hC₁, hscale, hsmallK, ?_⟩
  intro Ω _ μ _ w R hR σ hσ transposed cEff κ θ ξ₁ hκ _ hθ hξ₁ L ℓ s W z Q i₀
    hsub c hc A cQ B datum hlaw hind hIW hIR hOW hOR hObs hCur ξ hsmall
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hσp : 0 < σ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hσ.1
  have hLp : 0 < L := by positivity
  have hℓp : 0 < ℓ := mul_pos hLp hRp
  have hs : 0 < s := div_pos hℓp (by norm_num)
  let a : Fin d := ⟨0, hd'⟩
  let p := basisVec a
  have hp : vecEuclideanNorm p = 1 := vecEuclideanNorm_basisVec a
  let q := σ • p
  let cι := fun u => deficitCoefficient transposed (c u)
  have hQopen (i) : IsOpen (Q i) := isOpen_cube (z i) R
  have hℓeq : ℓ = ((2 * m + 1 : ℕ) : ℝ) * R := by
    dsimp only [ℓ, L]
    rw [← hodd, Nat.cast_pow, Nat.cast_ofNat]
  have hgrid := child_grid_tiles w hRp m
  dsimp only at hgrid
  have hdisj : Pairwise (Function.onFun Disjoint Q) := hgrid.2.1
  have hfull : volume (W \ ⋃ i, Q i) = 0 := by
    change volume (cube w ℓ \ ⋃ i, Q i) = 0
    rw [hℓeq]
    exact hgrid.2.2
  have hKscale : κ ≤ 1 / 2 ∧ θ ∈ Icc (0 : ℝ) 1 :=
    smallness_controls_contrast (d := d) hC₁ hκ.le hθ hξ₁ hsmall
  obtain ⟨aW, bW, mW, aR, bR, mR, hAW, hBR, φ, g, φi, gi, hmin, hmini, hgap⟩ :=
    expected_glued_balanced_field (ν := μ) k hR hσ p hp w z i₀ transposed c
      hsub hdisj hfull hc hlaw hind hIW hIR hOW hOR
  refine ⟨aW, bW, mW, aR, bR, mR, hAW, hBR, ?_⟩
  let D := deficit aR bR mR σ (deficitSign transposed)
  let E := deficit aW bW mW σ (deficitSign transposed)
  let T := deficitT aR bR σ
  let Yi := fun i u x => weightedAdjointGradient (cι u x) (p + (φi i u).grad x) (q + gi i u x)
  let Y := fun u x => ∑ i, (Q i).indicator (Yi i u) x
  let Y' := fun u x => weightedAdjointGradient (cι u x) (p + (φ u).grad x) (q + g u x)
  let M := fun i u => vectorIntegralAverage (Q i) (Y u)
  let Ei := fun i u => integralAverage (Q i) (fun x => vecEuclideanNorm (Y u x) ^ 2)
  let Ew := fun u => integralAverage W (fun x => vecEuclideanNorm (Y' u x) ^ 2)
  let Gap := fun u => integralAverage W (fun x => vecEuclideanNorm (Y u x - Y' u x) ^ 2)
  have hAE (i) : IdentDistrib (B i) (B i₀) μ μ :=
    identDistrib_coarseGrainedMatrix_of_centered_law hRp (cQ i) (cQ i₀) (hlaw i)
  have hIB (i) (j l) : Integrable (fun u => B i u j l) μ :=
    ((hAE i).comp (measurable_id.eval_matrix (i := j) (j := l))).integrable_iff.mpr (hIR j l)
  have hBm (i) : expectedMatrix (B i) μ = scalarBlocks aR bR mR := by
    rw [← hBR]
    ext j l
    exact ((hAE i).comp (measurable_id.eval_matrix (i := j) (j := l))).integral_eq
  have hEll (u : Ω) : ∃ η Λ : ℝ, EllipticOn W (c u) η Λ :=
    (isCGData_iff_exists_ellipticOn.mp (hc u)).2.2
  have hEllι (u : Ω) : ∃ η Λ : ℝ, EllipticOn W (cι u) η Λ := by
    obtain ⟨η, Λ, he⟩ := hEll u
    obtain ⟨Λ', h'⟩ := he.deficitCoefficient transposed
    exact ⟨η, Λ', h'⟩
  have hAco (u) : IsCoarseGrained W (c u) (A u) :=
    (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (hc u)).1
  have hBco (i u) : IsCoarseGrained (Q i) (c u) (B i u) :=
    (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (cQ i u)).1
  obtain ⟨Aι, hAι, hIAι, _⟩ := exists_deficitCoefficient_matrix hAco hIW hAW transposed
  choose Bι hBι hIBι _ using fun i => exists_deficitCoefficient_matrix (hBco i) (hIB i) (hBm i) transposed
  have hdom := isOpenBoundedConvexDomain_cube w ℓ
  have hGapI : Integrable Gap μ := integrable_glued_weighted_gap hdom.isOpen hdom.isBoundedDomain.isBounded
    hQopen hsub hdisj hfull cι hEllι Aι Bι hAι hBι hIAι hIBι p q φ g φi gi hmin hmini
  have hGapEq : (∫ u, Gap u ∂μ) = σ / 2 * (D - E) := by
    have hh := hgap
    dsimp only at hh
    simp only [setAverage_eq, smul_eq_mul, Measure.real] at hh
    change (2 / σ) * (∫ u, Gap u ∂μ) = D - E at hh
    apply (mul_right_inj' (show 2 / σ ≠ 0 by positivity)).mp
    rw [hh]
    field_simp
  have hED : E ≤ D := by
    have hg₀ : 0 ≤ ∫ u, Gap u ∂μ := integral_nonneg fun u =>
      integralAverage_nonneg hdom.isOpen.measurableSet (fun _ _ => sq_nonneg _)
    rw [hGapEq] at hg₀
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hg₀ (half_pos hσp))
  obtain ⟨hEwI, hEw, _, v, hsolv, hYv, _, _⟩ :=
    expected_minimizer_readout (ν := μ) w hℓp hσp p hp transposed c hc hIW hAW φ g hmin
  have hread (i) := expected_minimizer_readout (ν := μ) (z i) hRp hσp p hp transposed
    c (cQ i) (hIB i) (hBm i) (φi i) (gi i) (hmini i)
  have hYsame (i) (u) : Y u =ᵐ[volume.restrict (Q i)] Yi i u := by
    filter_upwards [ae_restrict_mem (hQopen i).measurableSet] with x hx
    exact glued_fields_apply hdisj (fun j => Yi j u) i hx
  have hEiEq (i) (u) : Ei i u =
      integralAverage (Q i) (fun x => vecEuclideanNorm (Yi i u x) ^ 2) :=
    integralAverage_congr_ae ((hYsame i u).mono fun _ hx => congrArg (fun a => vecEuclideanNorm a ^ 2) hx)
  have hEiI (i) : Integrable (Ei i) μ := by
    rw [funext (hEiEq i)]
    exact (hread i).1
  have hEiv (i) : (∫ u, Ei i u ∂μ) = σ / 2 * D := by
    rw [integral_congr_ae (Filter.Eventually.of_forall (hEiEq i))]
    exact (hread i).2.1
  have hYi (i) (u) : MemVectorL2On (Q i) (Yi i u) := by
    let : IsFiniteMeasure (volume.restrict (Q i)) := isFiniteMeasure_restrict.2 (volume_cube_lt_top _ hRp).ne
    obtain ⟨η, Λ, he⟩ := hEllι u
    have hm := Measure.restrict_mono (hsub i) (le_rfl : (volume : Measure (Vec d)) ≤ volume)
    have he' : EllipticOn (Q i) (cι u) η Λ :=
      ⟨he.aestronglyMeasurable.mono_measure hm, he.pos, he.bound.filter_mono (ae_mono hm),
        he.elliptic.filter_mono (ae_mono hm)⟩
    exact memVectorL2On_weightedAdjointGradient he'
      (fun j => (memLp_const (p j)).add ((φi i u).gradMemL2 j))
      (fun j => (memLp_const (q j)).add ((hmini i u).1.1 j))
  have hYmem (u) : MemVectorL2On W (Y u) :=
    memVectorL2On_glued_fields (fun i => (hQopen i).measurableSet) hsub (fun i => hYi i u)
  obtain ⟨F, hF, hFe⟩ := exists_measurable_centered_child_mean hRp p q transposed
  have hM (i) : M i = F ∘ datum i := by
    funext u
    exact (vector_mean_congr (hYsame i u)).trans
      (hFe (z i) (c u) (cQ i u) (φi i u) (gi i u) (hmini i u).1 (hmini i u).2).symm
  have hMlaw (i) : IdentDistrib (M i) (M i₀) μ μ := by
    rw [hM i, hM i₀]
    exact (hlaw i).comp hF
  obtain ⟨I, hI, hcountI⟩ := hcount w z hRp hℓp
    (by
      have h := mul_le_mul_of_nonneg_right hscale hRp.le
      change _ ≤ ℓ at h
      nlinarith only [h, mul_nonneg (Real.sqrt_nonneg d) hRp.le]) hfull
  have hIn : I.Nonempty :=
    Finset.card_pos.1 (Nat.cast_pos.1 (pos_of_mul_pos_left
      ((mul_pos hc₀ (pow_pos hℓp d)).trans_le hcountI) (pow_nonneg hRp.le _)))
  have hscale₀ : 2080 ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    rw [← hodd, Nat.cast_pow, Nat.cast_ofNat]
    exact (le_mul_of_one_le_right (by norm_num) (Real.one_le_sqrt.2 (by exact_mod_cast hd'))).trans hscale
  have hpairs (i) (hi : i ∈ I) :
      ∃ j, z j = z i + (65 * R) • basisVec a ∧ Q j ⊆ euclideanBall w s ∧
        ∀ x ∈ Q i, ∀ y ∈ Q j, 64 * R ≤ dist x y ∧ vecEuclideanNorm (x - y) ≤ (65 + Real.sqrt d) * R := by
    exact (by
      rw [show s = ((2 * m + 1 : ℕ) : ℝ) * R / 16 by dsimp only [s]; rw [hℓeq]]
      apply exists_separated_child w hRp m a hscale₀ i
      rw [← hℓeq]
      exact (hI i).1 hi)
  let j := fun i => if hi : i ∈ I then Classical.choose (hpairs i hi) else i
  have hj (i) (hi : i ∈ I) := Classical.choose_spec (hpairs i hi)
  have hj' (i) (hi : i ∈ I) :
      z (j i) = z i + (65 * R) • basisVec a ∧ Q (j i) ⊆ euclideanBall w s ∧
        ∀ x ∈ Q i, ∀ y ∈ Q (j i), 64 * R ≤ dist x y ∧
          vecEuclideanNorm (x - y) ≤ (65 + Real.sqrt d) * R := by
    simpa only [j, dite_eq_left hi] using hj i hi
  have hjinj : Set.InjOn j (↑I : Set (Fin d → Fin (2 * m + 1))) := by
    intro i hi l hl he
    have hez := congrArg z he
    rw [(hj' i hi).1, (hj' l hl).1] at hez
    have hcent := add_right_cancel hez
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (center_mem_cube (z i) hRp)
      (hcent ▸ center_mem_cube (z i) hRp)
  have hMi (i) (hi : i ∈ I) : IndepFun (M i) (M (j i)) μ := by
    rw [hM i, hM (j i)]
    exact (hind i (j i) (fun x hx y hy => ((hj' i hi).2.2 x hx y hy).1)).comp hF hF
  obtain ⟨hPairI, hVar⟩ := expected_average_pairs Q hQopen
    (fun i => volume_cube_pos (z i) hRp) (fun i => volume_cube_lt_top (z i) hRp)
    I hIn j i₀ Y (fun i u => fun l =>
      (hYmem u l).mono_measure (Measure.restrict_mono (hsub i) le_rfl))
    hEiI (fun i => (hEiv i).trans (hEiv i₀).symm) hMlaw hMi
  let P := fun u => (∑ i ∈ I, ∫ xy, vecEuclideanNorm (Y u xy.1 - Y u xy.2) ^ 2
    ∂(normalizedVolumeOn (Q i)).prod (normalizedVolumeOn (Q (j i)))) / (I.card : ℝ)
  have hPair (u) : P u ≤ C * (Gap u + (ξ + L⁻¹ ^ 2) * Ew u) := by
    obtain ⟨Bs, _, hclose, _, _, hfrac, hharm⟩ := hObs u
    let K := Construction.obstacleSet Bs
    have hK : MeasurableSet K := isClosed_closure.measurableSet
    obtain ⟨H, hHm, hHl, hHg, _, hHe⟩ := hharm (v u) (hsolv u)
    obtain ⟨η, Λ, he⟩ := hEll u
    have happrox : Real.sqrt (integralAverage (euclideanBall w (1.45 * s)) (fun x =>
        Kᶜ.indicator (fun y => vecEuclideanNorm ((v u).grad y - classicalGradient H y) ^ 2) x +
        K.indicator (fun y => vecEuclideanNorm (Y' u y) ^ 2) x)) ≤
        Cₕ * (κ + θ ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) *
          Real.sqrt (integralAverage (euclideanBall w (4 * s))
            (Kᶜ.indicator fun x => vecEuclideanNorm ((v u).grad x) ^ 2)) := by
      refine le_of_eq_of_le (congrArg Real.sqrt ?_) hHe
      apply integralAverage_congr_ae
      have hB : euclideanBall w (1.45 * s) ⊆ W := by
        change _ ⊆ cube w ℓ
        rw [cube_eq_metric_ball w hℓp]
        intro x hx
        rw [Metric.mem_ball, dist_eq_norm]
        exact (norm_le_vecEuclideanNorm _).trans_lt
          (((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 1.45 * s)).1 hx).trans
            (by dsimp only [s]; linarith only [hℓp]))
      filter_upwards [(hYv u).filter_mono (ae_mono (Measure.restrict_mono hB le_rfl))] with x hx
      change Y' u x = _ at hx
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, indicator_of_mem hxK, hx]
      · rw [indicator_of_notMem hxK, indicator_of_notMem hxK]
    exact hfluct I w hRp hLp hcountI z (z ∘ j) (fun i _ l _ hn => hdisj hn)
      (fun i hi l hl hn => hdisj (fun he => hn (hjinj hi hl he)))
      (fun i hi => ((hI i).1 hi).trans (euclideanBall_mono (by positivity)
        (show ℓ / 32 ≤ s from (show ℓ / 32 ≤ ℓ / 16 by linarith only [hℓp]))))
      (fun i hi => (hj' i hi).2.1)
      (fun i hi x hx y hy => ((hj' i hi).2.2 x hx y hy).2)
      K hK hκ.le hKscale.1 hKscale.2 hfrac (c u) he hclose (v u) (Y u) (Y' u)
      (hYmem u) (hYv u) H hHm hHl hHg happrox
  change Integrable Ew μ at hEwI
  change (∫ u, Ew u ∂μ) = σ / 2 * E at hEw
  have hPE : (∫ u, P u ∂μ) ≤ ∫ u, C * (Gap u + (ξ + L⁻¹ ^ 2) * Ew u) ∂μ :=
    integral_mono hPairI ((hGapI.add (hEwI.const_mul _)).const_mul C) hPair
  rw [integral_const_mul, integral_add hGapI (hEwI.const_mul _), integral_const_mul, hGapEq, hEw] at hPE
  obtain ⟨v₀, _, hYv₀, hG₀, hGMean⟩ := (hread i₀).2.2.2
  have hM₀ : Integrable (M i₀) μ :=
    integrable_vector_mean_of_energy (hQopen i₀) (volume_cube_pos _ hRp) (volume_cube_lt_top _ hRp)
      (fun u l => (hYmem u l).mono_measure (Measure.restrict_mono (hsub i₀) le_rfl))
      (hMlaw i₀).aemeasurable_fst (hEiI i₀)
  have hcurrent (u) : vecEuclideanNorm (M i₀ u - vectorIntegralAverage (Q i₀) (v₀ u).grad) ≤
      Real.sqrt ξ₁ * Real.sqrt (Ei i₀ u) := by
    have hYv' := (hYsame i₀ u).trans (hYv₀ u)
    have h := vecEuclideanNorm_weighted_mean_sub_le_of_centered_current hRp hξ₁
      (z i₀) (c u) (cQ i₀ u) (v₀ u) (hCur u i₀)
    rw [show M i₀ u = _ from vector_mean_congr hYv',
      show Ei i₀ u = _ from integralAverage_congr_ae
        (hYv'.mono fun _ hx => congrArg (fun a => vecEuclideanNorm a ^ 2) hx)]
    exact h
  have hm := expected_weighted_mean_sq_le hp hξ₁ hM₀ hG₀ (hEiI i₀)
    (fun _ => integralAverage_nonneg (hQopen i₀).measurableSet (fun _ _ => sq_nonneg _))
    (Filter.Eventually.of_forall hcurrent) (hEiv i₀) hGMean
  change (∫ u, Ei i₀ u ∂μ) = 1 / 2 * (∫ u, P u ∂μ) +
    vecEuclideanNorm (∫ u, M i₀ u ∂μ) ^ 2 at hVar
  rw [hEiv i₀] at hVar
  have hξ₀ : 0 ≤ ξ := add_nonneg (sq_nonneg _) (Real.rpow_nonneg hθ _)
  exact contraction_of_paired_bounds hC hσ.1 (hread i₀).2.2.1 hED hξ₀ hξ₁ hPE hm hVar hsmall hsmallK

end IsotropicDrift.Foundations.ContractionClaim

end
