/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonForms.NewtonHessian
public import IsotropicDrift.Foundations.NewtonForms.TruncatedSkew
import IsotropicDrift.Foundations.CZ.TruncatedNewton
import IsotropicDrift.Foundations.NewtonForms.FarKernel
import IsotropicDrift.Foundations.NewtonForms.KernelDuality
import PDEFoundation.Sobolev.WeakDerivative.Algebra

/-! # The skew potential of a compactly supported solenoidal field

For a weakly divergence-free field `F` with compact support and components in
`L^p`, `p ≥ 2` (the paper uses `p = 2d`), the matrix field
`j_{ij} = ∂ⱼΓ * F_i - ∂ᵢΓ * F_j` built from the full Newtonian kernel is skew,
has `∇j ∈ L^p` on the whole space with a Calderón–Zygmund bound, and satisfies
`∇·j = F`, with the column convention `(∇·j)_j = ∑ᵢ ∂ᵢ j_{ij}`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

/-- The Newtonian skew potential of a field. -/
@[expose] noncomputable def newtonSkewPotential (F : Vec d → Vec d) (x : Vec d) : Mat d :=
  fun i j => newtonPotentialDeriv j (fun y => F y i) x -
    newtonPotentialDeriv i (fun y => F y j) x

/-- The Newtonian skew potential is skew symmetric. -/
theorem newtonSkewPotential_swap (F : Vec d → Vec d) (x : Vec d) (i j : Fin d) :
    newtonSkewPotential F x j i = -newtonSkewPotential F x i j :=
  (neg_sub _ _).symm

/-- Splitting of the full Newtonian derivative into the truncated convolution and
the smooth far part, at every truncation radius. -/
theorem newtonPotentialDeriv_ae_eq_truncated_add_far (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    (i : Fin d) {F : Vec d → ℝ} (hF : Integrable F volume) :
    newtonPotentialDeriv i F =ᵐ[volume] fun x =>
      (∫ y, euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) (x - y) * F y) +
        ∫ y, euclideanCoordDeriv i (fundamentalPotential (radialMollifier S)) (x - y) *
          F y := by
  have : NeZero d := ⟨by omega⟩
  let P := fundamentalPotential (radialMollifier (d := d) S)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    contDiff_fundamentalPotential hd (contDiff_radialMollifier d S)
      (hasCompactSupport_radialMollifier d hS)
  obtain ⟨B, hB, hfar⟩ := exists_coordDeriv_fundamentalPotential_radialMollifier_le d hd
  have hex : ∀ᵐ x ∂volume, Integrable (fun y =>
      euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) (x - y) * F y)
      volume := by
    have h := (hF.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
      (CZ.integrable_truncated_newton_gradient hd hS i)).prod_right_ae
    filter_upwards [h] with x hx
    refine hx.congr (Eventually.of_forall fun y => ?_)
    exact mul_comm _ _
  filter_upwards [hex] with x hx
  have hQ : Integrable (fun y => euclideanCoordDeriv i P (x - y) * F y) volume := by
    have hm : AEStronglyMeasurable (fun y => euclideanCoordDeriv i P (x - y)) volume :=
      ((contDiff_euclideanCoordDeriv hP i).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
    refine hF.bdd_mul (c := B * S ^ (1 - (d : ℝ))) hm (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact (hfar hS i i (x - y)).1
  have hae : (fun y => -(newtonKernel (x - y) i * F y)) =ᵐ[volume] fun y =>
      euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) (x - y) * F y +
        euclideanCoordDeriv i P (x - y) * F y := by
    filter_upwards [(countable_singleton x).ae_notMem volume] with y hy
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h => hy h.symm
    have hder : euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) (x - y) =
        -newtonKernel (x - y) i - euclideanCoordDeriv i P (x - y) := by
      change fderiv ℝ (fundamental - P) (x - y) (basisVec i) = _
      rw [fderiv_sub (hasFDerivAt_fundamental hd hxy).differentiableAt
        (hP.differentiable (by simp) _), sub_apply]
      change classicalGradient fundamental (x - y) i - _ = _
      rw [classicalGradient_fundamental hd hxy, Pi.neg_apply]
      rfl
    rw [hder]
    ring
  change -(∫ y, newtonKernel (x - y) i * F y) = _
  rw [← integral_neg, integral_congr_ae hae, integral_add hx hQ]

/-- The column divergence of the Newtonian skew potential of a compactly supported
solenoidal field is the field itself: `∇·j = F` in the weak sense. -/
theorem integral_newtonSkewPotential_column (hd : 3 ≤ d) {F : Vec d → Vec d}
    (hF : ∀ i, Integrable (fun x => F x i) volume)
    (hsol : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      (∫ x, vecDot (F x) (classicalGradient χ x)) = 0)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (j : Fin d)
    (hloc : ∀ i, LocallyIntegrable (fun x => newtonSkewPotential F x i j) volume) :
    (∫ x, ∑ i, newtonSkewPotential F x i j * euclideanCoordDeriv i ψ x) =
      -∫ x, F x j * ψ x := by
  obtain ⟨B, hB, hfar⟩ := exists_coordDeriv_fundamentalPotential_radialMollifier_le d hd
  let A : ℝ := radialMollifierNormalizer d * expNegInvGlue 1
  have hA : 0 ≤ A := mul_nonneg (radialMollifierNormalizer_pos d).le (expNegInvGlue.nonneg _)
  let N : Fin d → ℝ := fun i => ∫ y, |F y i|
  have hN (i : Fin d) : 0 ≤ N i := integral_nonneg fun y => abs_nonneg _
  have hD (i : Fin d) : Continuous (euclideanCoordDeriv i ψ) :=
    (contDiff_euclideanCoordDeriv hψ i).continuous
  have hDc (i : Fin d) : HasCompactSupport (euclideanCoordDeriv i ψ) :=
    hasCompactSupport_euclideanCoordDeriv hψc i
  have hDi (i : Fin d) : Integrable (euclideanCoordDeriv i ψ) volume :=
    (hD i).integrable_of_hasCompactSupport (hDc i)
  have hψi : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hLint : Integrable (fun x => ∑ i, newtonSkewPotential F x i j *
      euclideanCoordDeriv i ψ x) volume := by
    refine integrable_finsetSum _ fun i _ => ?_
    exact (hloc i).integrable_smul_right_of_hasCompactSupport (hD i) (hDc i)
  have hRint : Integrable (fun x => F x j * ψ x) volume := by
    obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ.continuous
    exact (hF j).mul_bdd (c := M) hψ.continuous.aestronglyMeasurable
      (Eventually.of_forall hM)
  let L := ∫ x, ∑ i, newtonSkewPotential F x i j * euclideanCoordDeriv i ψ x
  let R := ∫ x, F x j * ψ x
  let e : ℝ → ℝ := fun S =>
    (∑ i, B * S ^ (1 - (d : ℝ)) * (N i + N j) * ∫ x, |euclideanCoordDeriv i ψ x|) +
      A * S ^ (-(d : ℝ)) * N j * ∫ x, |ψ x|
  have hbound : ∀ S : ℝ, 0 < S → |L + R| ≤ e S := by
    intro S hS
    let T := truncatedSkewPotential S F
    let Q : Fin d → Fin d → Vec d → ℝ := fun k l x =>
      ∫ y, euclideanCoordDeriv k (fundamentalPotential (radialMollifier S)) (x - y) * F y l
    let M : Vec d → ℝ := fun x => ∫ y, radialMollifier S (x - y) * F y j
    have hid := integral_truncatedSkewPotential_column hd hS (J := F) (g := fun _ => 0)
      (fun i => (hF i).locallyIntegrable) (locallyIntegrable_const (0 : ℝ))
      (fun χ hχ hχc => by
        rw [hsol χ hχ hχc]
        simp only [zero_mul, integral_zero, neg_zero]) hψ hψc j
    simp only [mul_zero, integral_zero, add_zero] at hid
    have hQ (k l : Fin d) (x : Vec d) : |Q k l x| ≤ B * S ^ (1 - (d : ℝ)) * N l := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hF l).abs.const_mul _)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hfar hS k k (x - y)).1 (abs_nonneg _)
    have hM (x : Vec d) : |M x| ≤ A * S ^ (-(d : ℝ)) * N j := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hF j).abs.const_mul _)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (radialMollifier_le hS (x - y)) (abs_nonneg _)
    have hsplit : ∀ᵐ x ∂volume, ∀ i, newtonSkewPotential F x i j =
        T x i j + (Q j i x - Q i j x) := by
      refine ae_all_iff.mpr fun i => ?_
      filter_upwards [newtonPotentialDeriv_ae_eq_truncated_add_far hd hS j (hF i),
        newtonPotentialDeriv_ae_eq_truncated_add_far hd hS i (hF j)] with x h₁ h₂
      change newtonPotentialDeriv j (fun y => F y i) x -
        newtonPotentialDeriv i (fun y => F y j) x = _
      rw [h₁, h₂]
      change _ = (_ - _) + (_ - _)
      ring
    have hMint : Integrable (fun x => M x * ψ x) volume := by
      refine integrable_kernel_convolution_mul
        ((contDiff_radialMollifier d S).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radialMollifier d hS)) (S := S) (fun z hz => ?_)
        (hF j).locallyIntegrable hψ.continuous hψc
      rw [← tsupport_radialMollifier_eq_closedBall d hS] at hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hQmeas (k l : Fin d) : AEStronglyMeasurable (Q k l) volume := by
      have hP : ContDiff ℝ (⊤ : ℕ∞) (fundamentalPotential (radialMollifier (d := d) S)) :=
        contDiff_fundamentalPotential hd (contDiff_radialMollifier d S)
          (hasCompactSupport_radialMollifier d hS)
      have hc : Continuous fun w : Vec d × Vec d =>
          euclideanCoordDeriv k (fundamentalPotential (radialMollifier S)) (w.1 - w.2) :=
        (contDiff_euclideanCoordDeriv hP k).continuous.comp
          (continuous_fst.sub continuous_snd)
      have h : AEStronglyMeasurable (fun w : Vec d × Vec d =>
          euclideanCoordDeriv k (fundamentalPotential (radialMollifier S)) (w.1 - w.2) *
            F w.2 l) (volume.prod volume) :=
        hc.aestronglyMeasurable.mul (hF l).aestronglyMeasurable.comp_snd
      exact h.integral_prod_right'
    have hEint (i : Fin d) : Integrable
        (fun x => (Q j i x - Q i j x) * euclideanCoordDeriv i ψ x) volume := by
      refine (hDi i).bdd_mul (c := B * S ^ (1 - (d : ℝ)) * (N i + N j))
        ((hQmeas j i).sub (hQmeas i j)) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, mul_add]
      exact (abs_sub _ _).trans (add_le_add (hQ j i x) (hQ i j x))
    have hEsum : Integrable (fun x => ∑ i, (Q j i x - Q i j x) *
        euclideanCoordDeriv i ψ x) volume := integrable_finsetSum _ fun i _ => hEint i
    have hTae : (fun x => ∑ i, T x i j * euclideanCoordDeriv i ψ x) =ᵐ[volume] fun x =>
        (∑ i, newtonSkewPotential F x i j * euclideanCoordDeriv i ψ x) -
          ∑ i, (Q j i x - Q i j x) * euclideanCoordDeriv i ψ x := by
      filter_upwards [hsplit] with x hx
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx i]
      ring
    have hT : (∫ x, ∑ i, T x i j * euclideanCoordDeriv i ψ x) =
        L - ∫ x, ∑ i, (Q j i x - Q i j x) * euclideanCoordDeriv i ψ x := by
      rw [integral_congr_ae hTae, integral_sub hLint hEsum]
    have hrhs : (∫ x, (F x j - M x) * ψ x) = R - ∫ x, M x * ψ x := by
      rw [← integral_sub hRint hMint]
      exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
    change (∫ x, ∑ i, T x i j * euclideanCoordDeriv i ψ x) =
      -∫ x, (F x j - M x) * ψ x at hid
    rw [hT, hrhs] at hid
    have hLR : L + R = (∫ x, ∑ i, (Q j i x - Q i j x) * euclideanCoordDeriv i ψ x) +
        ∫ x, M x * ψ x := by linarith only [hid]
    rw [hLR]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [integral_finsetSum _ fun i _ => hEint i]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hDi i).abs.const_mul _)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_add]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add (hQ j i x) (hQ i j x))) (abs_nonneg _)
    · rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hψi.abs.const_mul _)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  have hlim : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun S : ℝ => S ^ (1 - (d : ℝ))) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (y := (d : ℝ) - 1) (by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
      simpa only [neg_sub] using h
    have h2 : Tendsto (fun S : ℝ => S ^ (-(d : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by exact_mod_cast (show 0 < d by omega))
    have hs : Tendsto (fun S : ℝ => ∑ i, B * S ^ (1 - (d : ℝ)) * (N i + N j) *
        ∫ x, |euclideanCoordDeriv i ψ x|) atTop (𝓝 (∑ _i : Fin d, (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have h := ((h1.const_mul B).mul_const (N i + N j)).mul_const
        (∫ x, |euclideanCoordDeriv i ψ x|)
      simpa only [mul_zero, zero_mul] using h
    have hm := ((h2.const_mul A).mul_const (N j)).mul_const (∫ x, |ψ x|)
    have h := hs.add hm
    simpa only [Finset.sum_const_zero, mul_zero, zero_mul, add_zero] using h
  have h0 : |L + R| ≤ 0 :=
    ge_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono hbound)
  have h := abs_nonpos_iff.mp h0
  change L = -R
  linarith only [h]

/-- The skew potential of a compactly supported solenoidal field with components
in `L^p`, `p ≥ 2`: it is skew, locally integrable, `∇j ∈ L^p(ℝ^d)` with the
bound `C(d) p (‖F_i‖_p + ‖F_j‖_p)`, and `∇·j = F`. -/
theorem exists_newtonSkewPotential_solenoidal (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p : ℝ}, 2 ≤ p → ∀ {F : Vec d → Vec d},
      (∀ i, MemLp (fun x => F x i) (ENNReal.ofReal p) volume) →
      (∀ i, HasCompactSupport (fun x => F x i)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        (∫ x, vecDot (F x) (classicalGradient χ x)) = 0) →
      (∀ i j : Fin d, LocallyIntegrable (fun x => newtonSkewPotential F x i j) volume ∧
        ∃ G : Vec d → Vec d,
          HasWeakGradientOn univ (fun x => newtonSkewPotential F x i j) G ∧
          GradMemLpOn univ (ENNReal.ofReal p) G ∧
          eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * p) *
              (eLpNorm (fun x => F x i) (ENNReal.ofReal p) volume +
                eLpNorm (fun x => F x j) (ENNReal.ofReal p) volume)) ∧
      (∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → ∀ j : Fin d,
        (∫ x, ∑ i, newtonSkewPotential F x i j * euclideanCoordDeriv i ψ x) =
          -∫ x, F x j * ψ x) := by
  obtain ⟨C, hC, h⟩ := exists_newtonPotentialDeriv_weakGradient_bound d hd
  refine ⟨C, hC, fun {p} hp {F} hF hFc hsol => ?_⟩
  have hq : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have hentry (i j : Fin d) :
      LocallyIntegrable (fun x => newtonSkewPotential F x i j) volume ∧
        ∃ G : Vec d → Vec d,
          HasWeakGradientOn univ (fun x => newtonSkewPotential F x i j) G ∧
          GradMemLpOn univ (ENNReal.ofReal p) G ∧
          eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * p) *
              (eLpNorm (fun x => F x i) (ENNReal.ofReal p) volume +
                eLpNorm (fun x => F x j) (ENNReal.ofReal p) volume) := by
    obtain ⟨h₁, G₁, hw₁, hm₁, hn₁⟩ := h hp j (hF i) (hFc i)
    obtain ⟨h₂, G₂, hw₂, hm₂, hn₂⟩ := h hp i (hF j) (hFc j)
    have hu (f : Vec d → ℝ) (hf : LocallyIntegrable f volume) :
        LocallyIntegrable f (volumeOn (univ : Set (Vec d))) := by
      simpa only [volumeOn, Measure.restrict_univ] using hf
    have hGl {G : Vec d → Vec d} (hG : GradMemLpOn univ (ENNReal.ofReal p) G) (k : Fin d) :
        LocallyIntegrable (fun x => G x k) (volumeOn (univ : Set (Vec d))) :=
      MemLp.locallyIntegrable (hG k) hq
    refine ⟨h₁.sub h₂, G₁ - G₂, hw₁.sub hw₂ (hu _ h₁) (hu _ h₂) (hGl hm₁) (hGl hm₂),
      fun k => (hm₁ k).sub (hm₂ k), ?_⟩
    have hmeas {G : Vec d → Vec d} (hG : GradMemLpOn univ (ENNReal.ofReal p) G) :
        AEStronglyMeasurable (fun x => vecEuclideanNorm (G x)) volume := by
      refine (measurable_vecEuclideanNorm.comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun k => ?_)).aestronglyMeasurable
      have h := (hG k).aestronglyMeasurable.aemeasurable
      simpa only [volumeOn, Measure.restrict_univ] using h
    have hm : GradMemLpOn univ (ENNReal.ofReal p) (G₁ - G₂) := fun k => (hm₁ k).sub (hm₂ k)
    have hle : eLpNorm (fun x => vecEuclideanNorm ((G₁ - G₂) x)) (ENNReal.ofReal p) volume ≤
        eLpNorm ((fun x => vecEuclideanNorm (G₁ x)) + fun x => vecEuclideanNorm (G₂ x))
          (ENNReal.ofReal p) volume := by
      refine eLpNorm_mono_real (hmeas hm) fun x => ?_
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Pi.add_apply, Pi.sub_apply,
        sub_eq_add_neg]
      exact (vecEuclideanNorm_add_le _ _).trans_eq (by rw [vecEuclideanNorm_neg])
    refine hle.trans ((eLpNorm_add_le hq).trans ?_)
    rw [mul_add]
    exact add_le_add hn₁ hn₂
  refine ⟨hentry, fun ψ hψ hψc j => ?_⟩
  have hFi (i : Fin d) : Integrable (fun x => F x i) volume := by
    have h := ((hF i).locallyIntegrable hq).integrableOn_isCompact (hFc i).isCompact
    exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp h
  exact integral_newtonSkewPotential_column hd hFi hsol hψ hψc j fun i => (hentry i j).1

end IsotropicDrift.Foundations.NewtonForms
