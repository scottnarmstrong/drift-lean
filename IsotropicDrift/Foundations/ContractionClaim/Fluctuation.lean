/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.ParentApproximation
public import IsotropicDrift.Foundations.ContractionClaim.PairAverage
import IsotropicDrift.Foundations.ContractionClaim.ChildCount
import IsotropicDrift.Foundations.ContractionClaim.HarmonicIncrement
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # The paired-child fluctuation before expectation

The paper, Section 10.
The constant is uniform in the power of three, the side lengths and
the realization. The approximation is applied on each realization.
-/

public section

open MeasureTheory PDE Matrix Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator ContDiff

namespace IsotropicDrift.Foundations.ContractionClaim

open PoincareForms

private theorem inner_ball_subset_cube {d : ℕ} (w : Vec d) {ℓ s : ℝ} (hℓ : 0 < ℓ)
    (hs : 0 < s) (ht : s ≤ ℓ / 2) :
    euclideanBall w s ⊆ cube w ℓ := by
  rw [cube_eq_metric_ball w hℓ]
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm _).trans_lt
    (((mem_euclideanBall_iff_vecEuclideanNorm_lt hs).1 hx).trans_le ht)

/-- The spatial fluctuation estimate that is averaged over realizations in
the paper. The two indexed families consist of paired children contained in the
receiving ball, and their occupation of the parent is bounded below by c₀. -/
theorem exists_paired_fluctuation_bound (d : ℕ) (hd : 0 < d)
    (Cₕ : ℝ) (hCₕ : 0 ≤ Cₕ) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {ι : Type*} (I : Finset ι) (w : Vec d) {R L : ℝ}, 0 < R → 0 < L →
    let ℓ := L * R
    let s := ℓ / 16
    let W := cube w ℓ
    let B := euclideanBall w s
    let B₀ := euclideanBall w (4 * s)
    let B₁ := euclideanBall w (1.45 * s)
    let B₂ := euclideanBall w (1.51 * s)
    let B₃ := euclideanBall w (1.55 * s)
    c₀ * ℓ ^ d ≤ (I.card : ℝ) * R ^ d →
    ∀ z z' : ι → Vec d,
    let Q := fun i => cube (z i) R
    let Q' := fun i => cube (z' i) R
    (↑I : Set ι).PairwiseDisjoint Q → (↑I : Set ι).PairwiseDisjoint Q' →
    (∀ i ∈ I, Q i ⊆ B) → (∀ i ∈ I, Q' i ⊆ B) →
    (∀ i ∈ I, ∀ x ∈ Q i, ∀ y ∈ Q' i, vecEuclideanNorm (x - y) ≤ (65 + Real.sqrt d) * R) →
    ∀ (K : Set (Vec d)), MeasurableSet K →
    ∀ {κ θ : ℝ}, 0 ≤ κ → κ ≤ 1 / 2 → θ ∈ Icc (0 : ℝ) 1 →
    volume.real (B ∩ K) ≤ θ * volume.real (euclideanBall w (1.6 * s)) →
    ∀ (c : Vec d → Mat d) {μ M : ℝ}, EllipticOn W c μ M →
    (∀ᵐ x ∂volume.restrict W, x ∉ K → MatOpNormLE (c x - 1) κ) →
    ∀ (v : H1Function W) (Y A : Vec d → Vec d), MemVectorL2On W Y →
    (A =ᵐ[volume.restrict W] fun x => CFC.sqrt (symmPart (c x)) *ᵥ v.grad x) →
    ∀ (g : Vec d → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) g B₃ →
    (∀ x ∈ B₃, euclideanCoordLaplacian g x = 0) →
    let N := Real.sqrt (integralAverage B₀ (Kᶜ.indicator fun x => vecEuclideanNorm (v.grad x) ^ 2))
    (∀ x ∈ B₂, vecEuclideanNorm (classicalGradient g x) ≤ Cₕ * N) →
    Real.sqrt (integralAverage B₁ (fun x =>
      Kᶜ.indicator (fun y => vecEuclideanNorm (v.grad y - classicalGradient g y) ^ 2) x +
      K.indicator (fun y => vecEuclideanNorm (A y) ^ 2) x)) ≤
      Cₕ * (κ + θ ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) * N →
    ((∑ i ∈ I, ∫ xy, vecEuclideanNorm (Y xy.1 - Y xy.2) ^ 2
      ∂(normalizedVolumeOn (Q i)).prod (normalizedVolumeOn (Q' i))) / I.card) ≤
      C * (integralAverage W (fun x => vecEuclideanNorm (Y x - A x) ^ 2) +
        (κ ^ 2 + θ ^ min (1 / 2 : ℝ) (2 / (d : ℝ)) + L⁻¹ ^ 2) *
          integralAverage W (fun x => vecEuclideanNorm (A x) ^ 2)) := by
  obtain ⟨C₀, hC₀, hexterior⟩ := exterior_energy_le_parent_energy d
  obtain ⟨Cₐ, hCₐ, happrox⟩ := weighted_parent_approximation d Cₕ
  obtain ⟨Cᵢ, hCᵢ, hincr⟩ := exists_harmonic_gradient_increment_bound d hd
  let D := 16 * Real.sqrt Cᵢ * Cₕ * (65 + Real.sqrt d)
  have hD : 0 ≤ D := by positivity
  let C := 1 + 10 / c₀ + (10 / c₀ * Cₐ + 5 * D ^ 2) * C₀
  have hC : 1 ≤ C := by
    dsimp only [C]
    exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C, hC, ?_⟩
  intro ι I w R L hR hL ℓ s W B B₀ B₁ B₂ B₃ hcount z z' Q Q' hdisj hdisj'
    hQ hQ' hdist K hK κ θ hκ₀ hκ hθ hfrac c μ M hc hclose v Y A hY hA g hg hharm N hgrad herr
  have hℓ : 0 < ℓ := mul_pos hL hR
  have hs : 0 < s := by dsimp only [s]; positivity
  have hBW : B ⊆ W := inner_ball_subset_cube w hℓ hs (by dsimp only [s]; linarith only [hℓ])
  have hB₀W : B₀ ⊆ W :=
    inner_ball_subset_cube w hℓ (by positivity) (by dsimp only [s]; linarith only [hℓ])
  have hB₁₀ : B₁ ⊆ B₀ := euclideanBall_mono (by positivity) (by linarith only [hs])
  have hB₂ : B ⊆ B₂ := euclideanBall_mono hs.le (by linarith only [hs])
  have hB₃ : B ⊆ B₃ := euclideanBall_mono hs.le (by linarith only [hs])
  let Z := fun x => CFC.sqrt (symmPart (c x)) *ᵥ v.grad x
  have hAmem : MemVectorL2On W A := fun i =>
    (memVectorL2On_sqrt_symmPart_mulVec hc v.gradMemL2 i).ae_eq
      (hA.symm.mono fun x hx => congrFun hx i)
  have hEb : (integralAverage W (fun x => vecEuclideanNorm (Z x) ^ 2)) =
      integralAverage W (fun x => vecEuclideanNorm (A x) ^ 2) := by
    unfold integralAverage
    rw [integral_congr_ae (hA.symm.mono fun x hx => congrArg (fun a => vecEuclideanNorm a ^ 2) hx)]
  have hN : N ^ 2 ≤ C₀ * integralAverage W (fun x => vecEuclideanNorm (A x) ^ 2) := by
    have he := hexterior w hℓ K hK c hc hκ hclose v
    rw [hEb] at he
    change Real.sqrt _ ^ 2 ≤ _
    rw [Real.sq_sqrt (integralAverage_nonneg (isOpen_euclideanBall w (4 * s)).measurableSet
      (fun x _ => indicator_nonneg (fun _ _ => sq_nonneg _) x))]
    have h₀ : 4 * s = ℓ / 4 := by dsimp only [s]; ring
    rwa [h₀]
  have hmono := Measure.restrict_mono hB₀W (le_rfl : (volume : Measure (Vec d)) ≤ volume)
  have hEll : EllipticOn B₀ c μ M := ⟨hc.aestronglyMeasurable.mono_measure hmono, hc.pos,
    Filter.Eventually.filter_mono (ae_mono hmono) hc.bound,
    Filter.Eventually.filter_mono (ae_mono hmono) hc.elliptic⟩
  have hclose₀ := Filter.Eventually.filter_mono (ae_mono hmono) hclose
  have hvm : MemVectorL2On B₀ v.grad := fun i => (v.gradMemL2 i).mono_measure hmono
  have hcongr (U : Set (Vec d)) (hUW : U ⊆ W) (F : Vec d → Vec d → ℝ) :
      integralAverage U (fun x => F x (A x)) = integralAverage U (fun x => F x (Z x)) := by
    rw [integralAverage, integralAverage]
    congr 1
    apply integral_congr_ae
    filter_upwards [hA.filter_mono (ae_mono (Measure.restrict_mono hUW le_rfl))] with x hx
    rw [hx]
  have heR :
      integralAverage B₁ (fun x =>
        Kᶜ.indicator (fun y => vecEuclideanNorm (v.grad y - classicalGradient g y) ^ 2) x +
          K.indicator (fun y => vecEuclideanNorm (A y) ^ 2) x) =
      integralAverage B₁ (fun x =>
        Kᶜ.indicator (fun y => vecEuclideanNorm (v.grad y - classicalGradient g y) ^ 2) x +
          K.indicator (fun y => vecEuclideanNorm (Z y) ^ 2) x) := by
    apply integralAverage_congr_ae
    filter_upwards [hA.filter_mono (ae_mono
      (Measure.restrict_mono (hB₁₀.trans hB₀W) le_rfl))] with x hx
    by_cases h : x ∈ K
    · rw [indicator_of_mem h, indicator_of_mem h, hx]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  rw [heR] at herr
  have he := happrox w hs K hK hκ₀ hκ hθ hfrac c hEll hclose₀ _ hvm g hg hharm hgrad herr
  have heL := hcongr B hBW (fun x a => vecEuclideanNorm (a - classicalGradient g x) ^ 2)
  rw [← heL] at he
  have hvolW : volume.real W = ℓ ^ d := by
    rw [Measure.real, volume_cube w hℓ, ENNReal.toReal_ofReal (pow_nonneg hℓ.le _)]
  have hvolB : 0 < volume.real B := volume_euclideanBall_toReal_pos w hs
  have hvolQ (i : ι) : volume.real (Q i) = R ^ d := by
    rw [Measure.real, volume_cube _ hR, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  have hvolQ' (i : ι) : volume.real (Q' i) = R ^ d := by
    rw [Measure.real, volume_cube _ hR, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  have hI : I.Nonempty := by
    have hcpos := (mul_pos hc₀ (pow_pos hℓ d)).trans_le hcount
    exact Finset.card_pos.1 (Nat.cast_pos.1 (pos_of_mul_pos_left hcpos (pow_nonneg hR.le _)))
  have hcard : (0 : ℝ) < I.card := Nat.cast_pos.2 hI.card_pos
  have hratioW : volume.real W / (R ^ d * I.card) ≤ c₀⁻¹ := by
    apply (div_le_iff₀ (mul_pos (pow_pos hR _) hcard)).2
    rw [hvolW, inv_mul_eq_div]
    exact (le_div_iff₀ hc₀).2 (by rwa [mul_comm _ c₀, mul_comm (R ^ d) (I.card : ℝ)])
  have hratioB : volume.real B / (R ^ d * I.card) ≤ c₀⁻¹ :=
    (div_le_div_of_nonneg_right (measureReal_mono hBW (volume_cube_lt_top w hℓ).ne)
      (by positivity)).trans hratioW
  have hiG : MemVectorL2On B (classicalGradient g) := by
    intro i
    let : IsFiniteMeasure (volume.restrict B) :=
      isFiniteMeasure_restrict.2 (volume_euclideanBall_lt_top' w hs).ne
    have hi := (contDiffOn_euclideanCoordDeriv_and_harmonic (isOpen_euclideanBall w (1.55 * s))
      hg hharm i).1
    apply MemLp.of_bound ((hi.continuousOn.mono hB₃).aestronglyMeasurable
      (isOpen_euclideanBall w s).measurableSet) (Cₕ * N)
    filter_upwards [ae_restrict_mem (isOpen_euclideanBall w s).measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_vecEuclideanNorm _ i).trans (hgrad x (hB₂ hx))
  have hmid (i : ι) (hi : i ∈ I) (x : Vec d) (hx : x ∈ Q i) (y : Vec d) (hy : y ∈ Q' i) :
      vecEuclideanNorm (classicalGradient g x - classicalGradient g y) ≤ D * L⁻¹ * N := by
    have h := hincr w hs (show 0 ≤ Cₕ * N from mul_nonneg hCₕ (Real.sqrt_nonneg _))
      g hg hharm hgrad x (hQ i hi hx) y (hQ' i hi hy)
    rw [← vecEuclideanNorm_sq, ← vecEuclideanNorm_sq] at h
    have hsqrt := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (vecEuclideanNorm_nonneg _), Real.sqrt_mul (by positivity : 0 ≤ Cᵢ * (Cₕ * N / s) ^ 2),
      Real.sqrt_mul hCᵢ, Real.sqrt_sq (by positivity : 0 ≤ Cₕ * N / s),
      Real.sqrt_sq (vecEuclideanNorm_nonneg _)] at hsqrt
    refine hsqrt.trans ((mul_le_mul_of_nonneg_left (hdist i hi x hx y hy) (by positivity)).trans_eq ?_)
    dsimp only [D, s, ℓ]
    field_simp
  have havg := average_pair_sq_le I (pow_pos hR _) hI hBW
    (hvolW.trans_ne (pow_pos hℓ d).ne') hvolB.ne'
    (fun i _ => (isOpen_cube (z i) R).measurableSet)
    (fun i _ => (isOpen_cube (z' i) R).measurableSet) hdisj hdisj' hQ hQ'
    (fun i _ => hvolQ i) (fun i _ => hvolQ' i)
    (memLp_pi_iff.2 hY) (memLp_pi_iff.2 hAmem) (memLp_pi_iff.2 hiG) hmid
  let H₀ := integralAverage W (fun x => vecEuclideanNorm (Y x - A x) ^ 2)
  let H₁ := integralAverage B (fun x => vecEuclideanNorm (A x - classicalGradient g x) ^ 2)
  let A₀ := integralAverage W (fun x => vecEuclideanNorm (A x) ^ 2)
  let ξ := κ ^ 2 + θ ^ min (1 / 2 : ℝ) (2 / (d : ℝ))
  have hH₀ : 0 ≤ H₀ := integralAverage_nonneg (isOpen_cube w ℓ).measurableSet (fun _ _ => sq_nonneg _)
  have hH₁ : 0 ≤ H₁ := integralAverage_nonneg (isOpen_euclideanBall w s).measurableSet (fun _ _ => sq_nonneg _)
  have hA₀ : 0 ≤ A₀ := integralAverage_nonneg (isOpen_cube w ℓ).measurableSet (fun _ _ => sq_nonneg _)
  have hξ : 0 ≤ ξ := add_nonneg (sq_nonneg _) (Real.rpow_nonneg hθ.1 _)
  have hH₀' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratioW (by norm_num : (0 : ℝ) ≤ 2)) hH₀
  have hH₁' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratioB (by norm_num : (0 : ℝ) ≤ 2)) hH₁
  have hApprox : H₁ ≤ Cₐ * ξ * (C₀ * A₀) :=
    he.trans (mul_le_mul_of_nonneg_left hN (mul_nonneg hCₐ hξ))
  change _ ≤ C * (H₀ + (ξ + L⁻¹ ^ 2) * A₀)
  refine havg.trans ?_
  calc
    _ ≤ 5 * (2 * c₀⁻¹ * H₀ + 2 * c₀⁻¹ * (Cₐ * ξ * (C₀ * A₀)) +
        D ^ 2 * L⁻¹ ^ 2 * (C₀ * A₀)) := by
      have hs := mul_le_mul_of_nonneg_left hApprox (by positivity : 0 ≤ 2 * c₀⁻¹)
      have hlast := mul_le_mul_of_nonneg_left hN (mul_nonneg (sq_nonneg D) (sq_nonneg L⁻¹))
      rw [← mul_pow, ← mul_pow] at hlast
      nlinarith only [hH₀', hH₁', hs, hlast]
    _ = (10 / c₀) * H₀ + (10 / c₀ * Cₐ * C₀) * (ξ * A₀) +
        (5 * D ^ 2 * C₀) * (L⁻¹ ^ 2 * A₀) := by ring
    _ ≤ C * H₀ + C * (ξ * A₀) + C * (L⁻¹ ^ 2 * A₀) := by
      have hfirst : 10 / c₀ ≤ C := by
        dsimp only [C]
        linarith only [show 0 ≤ (10 / c₀ * Cₐ + 5 * D ^ 2) * C₀ by positivity]
      have hsecond : 10 / c₀ * Cₐ * C₀ ≤ C := by
        dsimp only [C]
        rw [add_mul]
        linarith only [show 0 ≤ 10 / c₀ by positivity, show 0 ≤ 5 * D ^ 2 * C₀ by positivity]
      have hthird : 5 * D ^ 2 * C₀ ≤ C := by
        dsimp only [C]
        rw [add_mul]
        linarith only [show 0 ≤ 10 / c₀ by positivity, show 0 ≤ 10 / c₀ * Cₐ * C₀ by positivity]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hfirst hH₀)
        (mul_le_mul_of_nonneg_right hsecond (mul_nonneg hξ hA₀)))
        (mul_le_mul_of_nonneg_right hthird (mul_nonneg (sq_nonneg _) hA₀))
    _ = _ := by ring

end IsotropicDrift.Foundations.ContractionClaim

end
