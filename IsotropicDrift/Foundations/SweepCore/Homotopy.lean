/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.WeakDivergence
public import IsotropicDrift.Foundations.Bogovskii.RoundSkewOperator
public import IsotropicDrift.Foundations.NeumannForms.InwardDivergenceRound
public import IsotropicDrift.Construction.KitSweep
import IsotropicDrift.Foundations.SweepCore.ZeroExtension

/-!
# Sobolev skew potentials on the sweep balls

The radial homotopies in Section 8 give solutions of the column divergence
equation in the Sobolev notation of Section 8. In the outward case the
solution has zero boundary values and preserves strictly interior compact
support.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE Bogovskii NeumannForms IsotropicDrift.Construction

variable {d : ℕ}

private theorem twoDim_exp_eq :
    ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) := by
  exact_mod_cast (ENNReal.ofReal_natCast (2 * d))

private theorem one_le_twoDim (hd : 2 ≤ d) : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
  exact_mod_cast (show 1 ≤ 2 * d by omega)

private theorem isW1pMat_of_reps {U : Set (Vec d)} {p : ℝ≥0∞}
    {H : Vec d → Mat d} {D : Fin d → Fin d → Vec d → Vec d}
    (u : Fin d → Fin d → W1pFunction U p)
    (hu : ∀ i j, (u i j).toFun =ᵐ[volume.restrict U] fun x => H x i j)
    (hD : ∀ i j, (u i j).grad =ᵐ[volume.restrict U] D i j) :
    IsW1pMat p U H D := by
  refine ⟨fun i j => (memLp_congr_ae (hu i j)).mp (u i j).memLp, ?_, fun i j k =>
    (memLp_congr_ae ((hD i j).mono fun _ hx => congrFun hx k)).mp ((u i j).gradMemLp k)⟩
  intro i j k φ hφ hφc hφs
  calc
    (∫ x in U, H x i j * fderiv ℝ φ x (basisVec k)) =
        ∫ x in U, u i j x * fderiv ℝ φ x (basisVec k) :=
      integral_congr_ae ((hu i j).mono fun _ hx => congrArg (fun t => t * _) hx.symm)
    _ = -(∫ x in U, (u i j).grad x k * φ x) :=
      (u i j).hasWeakGradient k φ hφ hφc hφs
    _ = _ := congrArg Neg.neg (integral_congr_ae
      ((hD i j).mono fun x hx => congrArg (fun F : Vec d => F k * φ x) hx))

/-- The actual inward kernel gives a skew Sobolev solution of column divergence
on the ball, by the weak homotopy identity at Section 8. -/
theorem inwardHomotopy_sobolev_div (hd : 2 ≤ d)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall 0 1) (hθ₁ : (∫ x, θ x) = 1)
    (c : Vec d) {R : ℝ} (hR : 0 < R) {J : Vec d → Vec d}
    (hJ : VecMemLp (2 * d : ℕ) (euclideanBall c R) J)
    (hsol : IsDivFreeOn (euclideanBall c R) J) :
    let U := euclideanBall c R
    let H := inwardHomotopy c R (scaledRoundDensity c R θ) J
    ∃ DH : Fin d → Fin d → Vec d → Vec d,
      IsW1pMat (2 * d : ℕ) U H DH ∧ (∀ x, IsSkew (H x)) ∧
        colDiv DH =ᵐ[volume.restrict U] J := by
  intro U H
  have hJ' : VecMemLp (ENNReal.ofReal (2 * (d : ℝ))) U J := by rwa [twoDim_exp_eq]
  obtain ⟨_, _, hs⟩ := exists_inwardI_sobolev hd hθ hθc hθs
  obtain ⟨u, hu, _⟩ := hs c hR hJ'
  have hH : IsW1pMat (2 * d : ℕ) U H (fun i j => (u i j).grad) := by
    rw [← twoDim_exp_eq]
    exact isW1pMat_of_reps u hu fun _ _ => Filter.EventuallyEq.rfl
  refine ⟨_, hH, ?_, colDiv_ae_eq_of_test (isOpen_euclideanBall c R) (one_le_twoDim hd) hH hJ ?_⟩
  · intro x
    ext i j
    change H x j i = - H x i j
    unfold H inwardHomotopy
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (neg_sub _ _).symm)
  · intro j φ
    exact inwardHomotopy_divergence hd hθ hθc hθs hθ₁ c hR hJ' hsol.2
      φ.contDiff φ.hasCompactSupport φ.tsupport_subset j

/-- The actual outward kernel gives a continuous skew solution of column
divergence with zero Sobolev boundary values, by Section 8. -/
theorem roundHomotopy_sobolev_div (hd : 2 ≤ d)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall 0 1) (hθ₁ : (∫ x, θ x) = 1)
    (c : Vec d) {R : ℝ} (hR : 0 < R) {J : Vec d → Vec d}
    (hJ : VecMemLp (2 * d : ℕ) (euclideanBall c R) J)
    (hsol : DeRham.is_solenoidal ((euclideanBall c R).indicator J)) :
    let U := euclideanBall c R
    let H := roundHomotopy c R (scaledRoundDensity c R θ) J
    Continuous H ∧ ∃ DH : Fin d → Fin d → Vec d → Vec d,
      IsW1pMat (2 * d : ℕ) U H DH ∧ IsW10pMat (2 * d : ℕ) U H DH ∧
      (∀ x, IsSkew (H x)) ∧ colDiv DH =ᵐ[volume.restrict U] J := by
  intro U H
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq : (d : ℝ) < 2 * d := by linarith only [hd₀]
  have hJ' : VecMemLp (ENNReal.ofReal (2 * (d : ℝ))) U J := by rwa [twoDim_exp_eq]
  obtain ⟨_, _, hs⟩ := exists_scaledRoundSkewOperator hd hq hθ hθc hθs hθ₁
  obtain ⟨hcont, hzero', hweak, u, hua, hu, _⟩ := hs c hR hJ'
  have hzero : ∀ x ∉ U, H x = 0 := hzero'
  have hgr (i j : Fin d) : (u i j).grad =ᵐ[volume.restrict U]
      (fun i j => U.indicator (u i j).grad) i j := by
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c R)] with x hx
    simp only [indicator_of_mem hx]
  have hH : IsW1pMat (2 * d : ℕ) U H (fun i j => U.indicator (u i j).grad) := by
    rw [← twoDim_exp_eq]
    exact isW1pMat_of_reps u hu hgr
  refine ⟨hcont, _, hH, ?_, ?_,
    colDiv_ae_eq_of_test (isOpen_euclideanBall c R) (one_le_twoDim hd) hH hJ ?_⟩
  · intro i j
    have hmem : MemLp (fun x => H x i j) (2 * d : ℕ) (volume.restrict U) := hH.1 i j
    have : Fact (1 ≤ ((2 * d : ℕ) : ℝ≥0∞)) := ⟨one_le_twoDim hd⟩
    refine isW10pOn_indicator_grad (isOpen_euclideanBall c R) ?_
      (fun x hx => congrArg (fun M : Mat d => M i j) (hzero x hx)) hmem
    rw [← twoDim_exp_eq]
    exact ⟨u i j, hua i j, hu i j, Filter.EventuallyEq.rfl⟩
  · intro x
    ext i j
    exact roundHomotopy_apply_swap c R _ J x i j
  · intro j φ
    let ψ : WeakTestFunction (univ : Set (Vec d)) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
    have heq : (∫ x, U.indicator J x j * ψ x) = -(∫ x, ∑ i, H x i j * ψ.partialDeriv i x) :=
      hweak hsol j ψ
    have hleft : (∫ x, U.indicator J x j * ψ x) = ∫ x in U, J x j * φ x := by
      rw [← integral_indicator (show MeasurableSet U from measurableSet_euclideanBall c R)]
      congr 1
      funext x
      by_cases hx : x ∈ U <;> simp [hx, ψ]
    have hright : (∫ x, ∑ i, H x i j * ψ.partialDeriv i x) =
        ∑ i, ∫ x in U, H x i j * φ.partialDeriv i x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
        rw [hzero x hx]
        simp)]
      apply integral_finsetSum
      intro i _
      have hDcont : Continuous (φ.partialDeriv i) :=
        ((φ.contDiff.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
      have hDc : HasCompactSupport (φ.partialDeriv i) := φ.hasCompactSupport.fderiv_apply ℝ
          (basisVec i)
      change Integrable (fun x => H x i j * φ.partialDeriv i x) (volume.restrict U)
      simpa only [smul_eq_mul] using
        ((hH.1 i j).locallyIntegrable (one_le_twoDim hd)).integrable_smul_right_of_hasCompactSupport
            hDcont hDc
    rw [hleft, hright] at heq
    linarith only [heq]

/-- A current that vanishes a.e. off an interior compact set gives a
pointwise compactly supported outward potential, as in Section 8. -/
theorem roundHomotopy_hasCompactSupport_inside {c : Vec d} {R : ℝ}
    {θ : Vec d → ℝ} (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ euclideanBall c R)
    {J : Vec d → Vec d} {S : Set (Vec d)} (hSc : IsCompact S) (hSU : S ⊆ euclideanBall c R)
    (hJ : ∀ᵐ x ∂volume, x ∉ S → J x = 0) :
    HasCompactSupport (roundHomotopy c R θ J) ∧
      tsupport (roundHomotopy c R θ J) ⊆ euclideanBall c R := by
  let G := S.indicator J
  have hG : tsupport G ⊆ S := by
    apply closure_minimal _ hSc.isClosed
    intro x hx
    by_contra hxS
    exact hx (indicator_of_notMem hxS _)
  have hJae : J =ᵐ[volume] G := hJ.mono fun x hx => by
    by_cases hxS : x ∈ S
    · exact (indicator_of_mem hxS J).symm
    · exact (hx hxS).trans (indicator_of_notMem hxS J).symm
  have hEq : roundHomotopy c R θ J = roundHomotopy c R θ G := by
    funext x
    ext i j
    unfold roundHomotopy
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hJae] with y hy
    rw [hy]
  rw [hEq]
  exact roundHomotopy_compactSupport_inside hθc
    (HasCompactSupport.of_support_subset_isCompact hSc (subset_closure.trans hG)) hθs (hG.trans hSU)

end IsotropicDrift.Foundations.SweepCore
