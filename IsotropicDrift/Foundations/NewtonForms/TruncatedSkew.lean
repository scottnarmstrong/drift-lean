/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
import IsotropicDrift.Foundations.CZ.NewtonSkew
import IsotropicDrift.Foundations.CZ.TruncatedNewton
import IsotropicDrift.Foundations.NewtonForms.KernelDuality
import IsotropicDrift.Foundations.NewtonForms.KernelNorms
import IsotropicDrift.Foundations.NewtonForms.TruncatedKernel

/-! # The truncated skew potential of a current

Section 11, Definition `d.update`(iii):
`(j)_{ij} = ∂ⱼΓ_S * J_i - ∂ᵢΓ_S * J_j`. This file proves

* skew symmetry;
* the column divergence identity (`e.upd.divj`)
  `∇·j = J - Φ_S * J + ∇Γ_S * (∇·J)`, with `(∇·j)_j = ∑ᵢ ∂ᵢ j_{ij}`, in the weak
  sense, for every locally integrable `J` with locally integrable weak
  divergence;
* `j_{ij} ∈ W^{1,p}` on balls with the Calderón–Zygmund gradient bound
  (`p ≥ 2`; the paper uses `p = 2d`), as used to place `∇j_ν` in `L^{2d}_loc`;
* the pointwise bound `|j_{ij}(x)| ≤ C S^{1-d/p} ‖J‖_{L^p(B_S(x))}` for `p > d`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Convolution

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

/-- The truncated skew potential `(∂ⱼΓ_S * J_i - ∂ᵢΓ_S * J_j)_{ij}`. -/
@[expose] noncomputable def truncatedSkewPotential (S : ℝ) (J : Vec d → Vec d) (x : Vec d) :
    Mat d :=
  fun i j =>
    (∫ y, euclideanCoordDeriv j (truncatedFundamental (radialMollifier S)) (x - y) * J y i) -
      ∫ y, euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) (x - y) * J y j

/-- The truncated skew potential is skew symmetric. -/
theorem truncatedSkewPotential_swap (S : ℝ) (J : Vec d → Vec d) (x : Vec d) (i j : Fin d) :
    truncatedSkewPotential S J x j i = -truncatedSkewPotential S J x i j :=
  (neg_sub _ _).symm

/-- The column divergence of the truncated skew potential, tested against a smooth
compactly supported function: `∇·j = J - Φ_S * J + ∇Γ_S * (∇·J)`. -/
theorem integral_truncatedSkewPotential_column (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    {J : Vec d → Vec d} {g : Vec d → ℝ}
    (hJ : ∀ i, LocallyIntegrable (fun x => J x i) volume)
    (hg : LocallyIntegrable g volume)
    (hdiv : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      (∫ x, vecDot (J x) (classicalGradient χ x)) = -∫ x, g x * χ x)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (j : Fin d) :
    (∫ x, ∑ i, truncatedSkewPotential S J x i j * euclideanCoordDeriv i ψ x) =
      -∫ x, (J x j - (∫ y, radialMollifier S (x - y) * J y j) +
        ∫ y, euclideanCoordDeriv j (truncatedFundamental (radialMollifier S)) (x - y) * g y) *
          ψ x := by
  let K : Fin d → Vec d → ℝ := fun k =>
    euclideanCoordDeriv k (truncatedFundamental (radialMollifier S))
  have hK (k : Fin d) : Integrable (K k) volume := CZ.integrable_truncated_newton_gradient hd hS k
  have hKs (k : Fin d) : ∀ z ∉ euclideanClosedBall (0 : Vec d) S, K k z = 0 :=
    fun z hz => CZ.truncated_newton_gradient_eq_zero_off_ball hd hS k hz
  have hD (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i ψ) :=
    contDiff_euclideanCoordDeriv hψ i
  have hDc (i : Fin d) : HasCompactSupport (euclideanCoordDeriv i ψ) :=
    hasCompactSupport_euclideanCoordDeriv hψc i
  have hpair (k i : Fin d) (F : Vec d → ℝ) (hF : LocallyIntegrable F volume) :
      (∫ x, (∫ y, K k (x - y) * F y) * euclideanCoordDeriv i ψ x) =
        -∫ y, F y * truncatedNewtonAdjoint S
          (euclideanCoordDeriv k (euclideanCoordDeriv i ψ)) y := by
    rw [integral_kernel_convolution_mul (hK k) (hKs k) hF (hD i).continuous (hDc i),
      ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change F y * (∫ x, K k (x - y) * euclideanCoordDeriv i ψ x) = _
    rw [show (∫ x, K k (x - y) * euclideanCoordDeriv i ψ x) =
      -truncatedNewtonAdjoint S (euclideanCoordDeriv k (euclideanCoordDeriv i ψ)) y from
      integral_coordDeriv_truncatedNewton_sub_mul hd hS (hD i) (hDc i) k y, mul_neg]
  let χ : Vec d → ℝ := truncatedNewtonAdjoint S (euclideanCoordDeriv j ψ)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_truncatedNewtonAdjoint hd hS (hD j) (hDc j)
  have hχc : HasCompactSupport χ := hasCompactSupport_truncatedNewtonAdjoint hd hS (hDc j)
  -- the mixed adjoint terms are derivatives of one test function
  have hmix (i : Fin d) :
      truncatedNewtonAdjoint S (euclideanCoordDeriv j (euclideanCoordDeriv i ψ)) =
        euclideanCoordDeriv i χ := by
    rw [coordDeriv_truncatedNewtonAdjoint hd hS (hD j) (hDc j) i]
    exact congrArg _ (euclideanCoordSecondDeriv_comm_fun hψ i j)
  have hDD (i k : Fin d) :
      ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv k (euclideanCoordDeriv i ψ)) :=
    contDiff_euclideanCoordDeriv (hD i) k
  have hDDc (i k : Fin d) :
      HasCompactSupport (euclideanCoordDeriv k (euclideanCoordDeriv i ψ)) :=
    hasCompactSupport_euclideanCoordDeriv (hDc i) k
  have hAint (i k l : Fin d) : Integrable (fun y => J y l * truncatedNewtonAdjoint S
      (euclideanCoordDeriv k (euclideanCoordDeriv i ψ)) y) volume :=
    (hJ l).integrable_smul_right_of_hasCompactSupport
      (contDiff_truncatedNewtonAdjoint hd hS (hDD i k) (hDDc i k)).continuous
      (hasCompactSupport_truncatedNewtonAdjoint hd hS (hDDc i k))
  have hfirst : (∑ i, ∫ y, J y i * truncatedNewtonAdjoint S
        (euclideanCoordDeriv j (euclideanCoordDeriv i ψ)) y) = -∫ y, g y * χ y := by
    rw [← integral_finsetSum _ fun i _ => hAint i j i, ← hdiv χ hχ hχc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmix]
    rfl
  have hsecond : (∑ i, ∫ y, J y j * truncatedNewtonAdjoint S
        (euclideanCoordDeriv i (euclideanCoordDeriv i ψ)) y) =
      -(∫ y, J y j * ψ y) + ∫ x, (∫ y, radialMollifier S (x - y) * J y j) * ψ x := by
    have hlap (y : Vec d) : (∑ i, J y j * truncatedNewtonAdjoint S
          (euclideanCoordDeriv i (euclideanCoordDeriv i ψ)) y) =
        J y j * truncatedNewtonAdjoint S (euclideanCoordLaplacian ψ) y := by
      rw [← Finset.mul_sum]
      congr 1
      have hint (i : Fin d) : Integrable (fun w => truncatedFundamental (radialMollifier S) w *
          euclideanCoordDeriv i (euclideanCoordDeriv i ψ) (w + y)) volume :=
        (integrable_truncatedNewton hd hS).mul_bdd
          (c := ((hDDc i i).exists_bound_of_continuous (hDD i i).continuous).choose)
          ((hDD i i).continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
          (Eventually.of_forall fun w =>
            ((hDDc i i).exists_bound_of_continuous (hDD i i).continuous).choose_spec (w + y))
      unfold truncatedNewtonAdjoint
      rw [← integral_finsetSum _ fun i _ => hint i]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      change (∑ i, truncatedFundamental (radialMollifier S) w *
          euclideanCoordDeriv i (euclideanCoordDeriv i ψ) (w + y)) =
        truncatedFundamental (radialMollifier S) w * euclideanCoordLaplacian ψ (w + y)
      rw [← Finset.mul_sum]
      rfl
    have hmol : Integrable (radialMollifier (d := d) S) volume :=
      (contDiff_radialMollifier d S).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radialMollifier d hS)
    have hmols : ∀ z ∉ euclideanClosedBall (0 : Vec d) S, radialMollifier S z = 0 := by
      intro z hz
      rw [← tsupport_radialMollifier_eq_closedBall d hS] at hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hJψ : Integrable (fun y => J y j * ψ y) volume :=
      (hJ j).integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
    have hF := integral_kernel_convolution_mul hmol hmols (hJ j) hψ.continuous hψc
    have hFi : Integrable (fun y => J y j * ∫ x, radialMollifier S (x - y) * ψ x) volume := by
      have h :=
        (integrable_kernel_data_test hmol hmols (hJ j) hψ.continuous hψc).integral_prod_right
      refine h.congr (Eventually.of_forall fun y => ?_)
      change (∫ x, radialMollifier S (x - y) * J y j * ψ x) =
        J y j * ∫ x, radialMollifier S (x - y) * ψ x
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hJψn : Integrable (fun y => -(J y j * ψ y)) volume := hJψ.neg
    rw [← integral_finsetSum _ fun i _ => hAint i i j, hF, ← integral_neg,
      ← integral_add hJψn hFi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (∑ i, J y j * truncatedNewtonAdjoint S
        (euclideanCoordDeriv i (euclideanCoordDeriv i ψ)) y) =
      -(J y j * ψ y) + J y j * ∫ x, radialMollifier S (x - y) * ψ x
    rw [hlap, truncatedNewtonAdjoint_laplacian hd hS hψ hψc]
    ring
  have hgterm : (∫ x, (∫ y, K j (x - y) * g y) * ψ x) = -∫ y, g y * χ y := by
    rw [integral_kernel_convolution_mul (hK j) (hKs j) hg hψ.continuous hψc, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change g y * (∫ x, K j (x - y) * ψ x) = -(g y * χ y)
    rw [show (∫ x, K j (x - y) * ψ x) = -χ y from
      integral_coordDeriv_truncatedNewton_sub_mul hd hS hψ hψc j y, mul_neg]
  have hI (k i : Fin d) (F : Vec d → ℝ) (hF : LocallyIntegrable F volume) :
      Integrable (fun x => (∫ y, K k (x - y) * F y) * euclideanCoordDeriv i ψ x) volume :=
    integrable_kernel_convolution_mul (hK k) (hKs k) hF (hD i).continuous (hDc i)
  have hLHS : (∫ x, ∑ i, truncatedSkewPotential S J x i j * euclideanCoordDeriv i ψ x) =
      ∑ i, ((∫ x, (∫ y, K j (x - y) * J y i) * euclideanCoordDeriv i ψ x) -
        ∫ x, (∫ y, K i (x - y) * J y j) * euclideanCoordDeriv i ψ x) := by
    have hterm (i : Fin d) : Integrable (fun x =>
        truncatedSkewPotential S J x i j * euclideanCoordDeriv i ψ x) volume := by
      refine ((hI j i _ (hJ i)).sub (hI i i _ (hJ j))).congr (Eventually.of_forall fun x => ?_)
      exact (sub_mul _ _ _).symm
    rw [integral_finsetSum _ fun i _ => hterm i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_sub (hI j i _ (hJ i)) (hI i i _ (hJ j))]
    exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
  have hmolI : Integrable (fun x => (∫ y, radialMollifier S (x - y) * J y j) * ψ x) volume := by
    refine integrable_kernel_convolution_mul
      ((contDiff_radialMollifier d S).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radialMollifier d hS)) (S := S) (fun z hz => ?_) (hJ j)
      hψ.continuous hψc
    rw [← tsupport_radialMollifier_eq_closedBall d hS] at hz
    exact image_eq_zero_of_notMem_tsupport hz
  have hgI : Integrable (fun x => (∫ y, K j (x - y) * g y) * ψ x) volume :=
    integrable_kernel_convolution_mul (hK j) (hKs j) hg hψ.continuous hψc
  have hJψ : Integrable (fun y => J y j * ψ y) volume :=
    (hJ j).integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
  have hRHS : (∫ x, (J x j - (∫ y, radialMollifier S (x - y) * J y j) +
        ∫ y, K j (x - y) * g y) * ψ x) =
      (∫ x, J x j * ψ x) - (∫ x, (∫ y, radialMollifier S (x - y) * J y j) * ψ x) +
        ∫ x, (∫ y, K j (x - y) * g y) * ψ x := by
    have hsub : Integrable (fun x => J x j * ψ x -
        (∫ y, radialMollifier S (x - y) * J y j) * ψ x) volume := hJψ.sub hmolI
    rw [← integral_sub hJψ hmolI, ← integral_add hsub hgI]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  change _ = -∫ x, (J x j - (∫ y, radialMollifier S (x - y) * J y j) +
    ∫ y, K j (x - y) * g y) * ψ x
  rw [hLHS, hRHS, hgterm, Finset.sum_sub_distrib]
  simp_rw [fun i => hpair j i _ (hJ i), fun i => hpair i i _ (hJ j)]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, hfirst, hsecond]
  ring

/-- Each entry of the truncated skew potential is in `W^{1,p}` on a ball, with the
Calderón–Zygmund bound `‖∇j_{ij}‖_{L^p(B_R)} ≤ C(d) p ‖J‖_{L^p(B_{R+S})}`,
uniformly in `S`. -/
theorem exists_truncatedSkewPotential_gradient_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {S R p : ℝ}, 0 < S → 0 < R → 2 ≤ p →
      ∀ (z : Vec d) (i j : Fin d) {J : Vec d → Vec d},
        (∀ k : Fin d, AEStronglyMeasurable (fun x => J x k)
          (volumeOn (euclideanBall z (R + S)))) →
        MemLp (fun x => vecEuclideanNorm (J x)) (ENNReal.ofReal p)
          (volumeOn (euclideanBall z (R + S))) →
        MemW1p (euclideanBall z R) (ENNReal.ofReal p)
            (fun x => truncatedSkewPotential S J x i j) ∧
          ∃ G : Vec d → Vec d,
            HasWeakGradientOn (euclideanBall z R)
              (fun x => truncatedSkewPotential S J x i j) G ∧
            GradMemLpOn (euclideanBall z R) (ENNReal.ofReal p) G ∧
            eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal p)
                (volumeOn (euclideanBall z R)) ≤
              ENNReal.ofReal (C * p) *
                eLpNorm (fun x => vecEuclideanNorm (J x)) (ENNReal.ofReal p)
                  (volumeOn (euclideanBall z (R + S))) := by
  obtain ⟨C, hC, h⟩ := CZ.exists_truncated_newton_skew_entry_gradient_bound d hd
  refine ⟨C, hC, fun {S R p} hS hR hp z i j {J} hJm hJ => ?_⟩
  have heq : (fun x => truncatedSkewPotential S J x i j) =
      (euclideanCoordDeriv j (truncatedFundamental (radialMollifier S))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => J x i) -
        (euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => J x j) := by
    have hconv (k l : Fin d) (x : Vec d) :
        (∫ y, euclideanCoordDeriv k (truncatedFundamental (radialMollifier S)) (x - y) * J y l) =
          (euclideanCoordDeriv k (truncatedFundamental (radialMollifier S))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => J x l) x := by
      change _ = ∫ t, euclideanCoordDeriv k (truncatedFundamental (radialMollifier S)) t *
        J (x - t) l
      rw [← integral_sub_left_eq_self (fun t =>
        euclideanCoordDeriv k (truncatedFundamental (radialMollifier S)) t * J (x - t) l)
        volume x]
      simp only [sub_sub_cancel]
    funext x
    rw [Pi.sub_apply, ← hconv, ← hconv]
    rfl
  rw [heq]
  exact h hS hR hp z i j hJm hJ

/-- The pointwise bound `|j_{ij}(x)| ≤ C(d,p) S^{1-d/p} ‖J‖_{L^p(B_S(x))}` for
`p > d`; the paper uses `p = 2d`, with the power `S^{1/2}`. -/
theorem exists_abs_truncatedSkewPotential_le (d : ℕ) (hd : 3 ≤ d) {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (x : Vec d) {J : Vec d → Vec d},
      (∀ k : Fin d, MemLp (fun y => J y k) (ENNReal.ofReal p) (volumeOn (euclideanBall x S))) →
      ∀ i j : Fin d,
      |truncatedSkewPotential S J x i j| ≤
        C * S ^ (1 - (d : ℝ) / p) *
          ((eLpNorm (fun y => J y i) (ENNReal.ofReal p) (volumeOn (euclideanBall x S))).toReal +
            (eLpNorm (fun y => J y j) (ENNReal.ofReal p)
              (volumeOn (euclideanBall x S))).toReal) := by
  obtain ⟨C, hC, h⟩ := exists_abs_truncatedNewton_gradient_convolution_le d hd hp
  refine ⟨C, hC, fun {S} hS x {J} hJ i j => ?_⟩
  rw [mul_add]
  exact (abs_sub _ _).trans (add_le_add (h hS j x (hJ i)) (h hS i x (hJ j)))

end IsotropicDrift.Foundations.NewtonForms
