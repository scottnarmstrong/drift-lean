/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Proofs.LocalFactor.Ball
import IsotropicDrift.Proofs.LocalFactor.Coefficient
import IsotropicDrift.Proofs.LocalFactor.Tools
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.H1.Mean
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Strong convergence of the gradients (Section 15)

Weak solutions `u_n` of `∇·(aᵗ∇u_n) = ∇·F_n` on `B_{2√d}(z)` with `u_n` and `F_n` convergent in
`L²` have gradients which converge in `L²(B_z)`, by the Caccioppoli inequality for differences.
The limit is therefore a weak solution on `B_z`. (The print obtains weak convergence of the
gradients from a uniform energy bound.)
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.LocalFactor

open Foundations Foundations.RoughDrift

variable {d : ℕ}

/-- A smooth cutoff, equal to `1` on `B_z` and compactly supported in the doubled ball. -/
private theorem exists_cutoff (hd : 3 ≤ d) (z : Vec d) :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ eBall z (2 * Real.sqrt d) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ x ∈ eBall z (Real.sqrt d), χ x = 1 := by
  have hr := localFactor_radius_pos hd
  have hs : (0 : ℝ) < 3 / 2 * Real.sqrt d := by positivity
  obtain ⟨χ, hχ, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (localFactor_isOpen_eBall z hs)
    (isClosed_le (localFactor_continuous_dist z)
      (continuous_const (y := Real.sqrt d)))
    (fun x hx => lt_of_le_of_lt (show vecEuclideanNorm (x - z) ≤ Real.sqrt d from hx)
      (by linarith only [hr]))
  have hclos : tsupport χ ⊆ {y : Vec d | vecEuclideanNorm (y - z) ≤ 3 / 2 * Real.sqrt d} := by
    refine closure_minimal ?_ (isClosed_le (localFactor_continuous_dist z) continuous_const)
    rw [hsupp]
    intro y hy
    exact le_of_lt (localFactor_mem_eBall.mp hy)
  have hsub : tsupport χ ⊆ eBall z (2 * Real.sqrt d) := fun y hy =>
    lt_of_le_of_lt (hclos hy) (show 3 / 2 * Real.sqrt d < 2 * Real.sqrt d by
      linarith only [hr])
  refine ⟨χ, hχ, ?_, hsub, fun x => hrange (mem_range_self x), fun x hx =>
    (hone x).mp (le_of_lt hx)⟩
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ)
    ((localFactor_isBounded_eBall z (mul_pos two_pos hr)).subset hsub)

/-- The elementary step of the Caccioppoli inequality. -/
private theorem le_of_quadratic {N f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : 1 / 2 * N ^ 2 ≤ f * N + 2 * g * f + 4 * g * N) : N ≤ 3 * f + 9 * g := by
  by_contra hcon
  have h1 : 3 * f + 9 * g < N := not_le.mp hcon
  have h2 : f + g < N - 2 * f - 8 * g := by linarith only [h1]
  have h3 : (3 * f + 9 * g) * (f + g) < N * (N - 2 * f - 8 * g) :=
    mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  have h4 : 4 * g * f ≤ (3 * f + 9 * g) * (f + g) := by
    nlinarith only [mul_nonneg hf hg, mul_self_nonneg f, mul_self_nonneg g]
  have h5 : N * (N - 2 * f - 8 * g) = N ^ 2 - 2 * f * N - 8 * g * N := by ring
  linarith only [h, h3, h4, h5]

/-- **Caccioppoli inequality for the difference of two solutions.** -/
private theorem caccioppoli (hd : 3 ≤ d) (z : Vec d) {a : CoeffField d}
    (hbound : ∀ᵐ x ∂volume.restrict (eBall z (2 * Real.sqrt d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x).transpose ξ) ≤ 2 * vecEuclideanNorm ξ)
    (hell : ∀ᵐ x ∂volume.restrict (eBall z (2 * Real.sqrt d)), ∀ ξ : Vec d,
      1 / 2 * vecNormSq ξ ≤ vecDot (matVecMul (a x).transpose ξ) ξ)
    (hmeas : ∀ G : Vec d → Vec d, MemVectorL2On (eBall z (2 * Real.sqrt d)) G →
      MemVectorL2On (eBall z (2 * Real.sqrt d)) (fun x => matVecMul (a x).transpose (G x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : H1Function (eBall z (2 * Real.sqrt d))) (F : Vec d → Vec d),
      MemVectorL2On (eBall z (2 * Real.sqrt d)) F →
      (∀ φ : H10Function (eBall z (2 * Real.sqrt d)),
        ∫ x in eBall z (2 * Real.sqrt d),
            vecDot (matVecMul (a x).transpose (w.grad x)) (φ.grad x) =
          ∫ x in eBall z (2 * Real.sqrt d), vecDot (F x) (φ.grad x)) →
      (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2
          (volume.restrict (eBall z (Real.sqrt d)))).toReal ≤
        3 * (eLpNorm (fun x => vecEuclideanNorm (F x)) 2
          (volume.restrict (eBall z (2 * Real.sqrt d)))).toReal +
        C * (eLpNorm w.toFun 2 (volume.restrict (eBall z (2 * Real.sqrt d)))).toReal := by
  have hr := localFactor_radius_pos hd
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχ1⟩ := exists_cutoff hd z
  have hBB : eBall z (Real.sqrt d) ⊆ eBall z (2 * Real.sqrt d) :=
    localFactor_eBall_mono z (by linarith only [hr])
  have hUo : IsOpen (eBall z (2 * Real.sqrt d)) :=
    localFactor_isOpen_eBall z (mul_pos two_pos hr)
  have : IsFiniteMeasure (volumeOn (eBall z (2 * Real.sqrt d))) :=
    isFiniteMeasure_restrict.mpr
      (localFactor_isBounded_eBall z (mul_pos two_pos hr)).measure_lt_top.ne
  -- the cutoff `χ²`
  let η : Vec d → ℝ := fun x => χ x * χ x
  have hηs : ContDiff ℝ (⊤ : ℕ∞) η := hχ.mul hχ
  have hηc : HasCompactSupport η := hχc.mul_left
  have hηU : tsupport η ⊆ eBall z (2 * Real.sqrt d) :=
    (tsupport_mul_subset_left (f := χ) (g := χ)).trans hχs
  obtain ⟨L, hL⟩ := hηs.lipschitzWith_of_hasCompactSupport hηc (by simp)
  have hηL : EucLip (L : ℝ) η := EucLip.of_norm L.coe_nonneg fun x y => by
    rw [← Real.norm_eq_abs]
    exact hL.norm_sub_le x y
  have hηM (x : Vec d) : |η x| ≤ 1 := by
    rw [abs_of_nonneg (mul_self_nonneg _)]
    exact (mul_le_mul (hχ01 x).2 (hχ01 x).2 (hχ01 x).1 zero_le_one).trans_eq (one_mul 1)
  obtain ⟨Lχ, hLχ⟩ := hχ.lipschitzWith_of_hasCompactSupport hχc (by simp)
  let Gc : ℝ := Real.sqrt d * Lχ
  have hGc : 0 ≤ Gc := mul_nonneg (Real.sqrt_nonneg _) Lχ.coe_nonneg
  have hgradχ (x : Vec d) : vecEuclideanNorm (classicalGradient χ x) ≤ Gc := by
    refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    refine (pi_norm_le_iff_of_nonneg Lχ.coe_nonneg).mpr fun i => ?_
    change ‖fderiv ℝ χ x (basisVec i)‖ ≤ Lχ
    refine ((fderiv ℝ χ x).le_opNorm _).trans ?_
    have hbv : ‖(basisVec i : Vec d)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      rw [basisVec_apply]
      split <;> simp
    exact (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hLχ) hbv (norm_nonneg _)
      Lχ.coe_nonneg).trans_eq (mul_one _)
  have hgradη (x : Vec d) : classicalGradient η x = (2 * χ x) • classicalGradient χ x := by
    funext i
    have hdiff : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
    change fderiv ℝ (fun y => χ y * χ y) x (basisVec i) =
      2 * χ x * fderiv ℝ χ x (basisVec i)
    rw [fderiv_fun_mul hdiff hdiff]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  refine ⟨9 * Gc, mul_nonneg (by norm_num) hGc, fun w F hF heq => ?_⟩
  let φ := mulLipH10 hUo w hηL L.coe_nonneg hηM hηc hηU
  have hφg (x : Vec d) : φ.toH1Function.grad x =
      η x • w.grad x + w.toFun x • classicalGradient η x := rfl
  -- the three `L²` functions
  let n : Vec d → ℝ := fun x => χ x * vecEuclideanNorm (w.grad x)
  let g : Vec d → ℝ := fun x => |w.toFun x| * vecEuclideanNorm (classicalGradient χ x)
  let f : Vec d → ℝ := fun x => vecEuclideanNorm (F x)
  have hDu : MemLp (fun x => vecEuclideanNorm (w.grad x)) 2
      (volume.restrict (eBall z (2 * Real.sqrt d))) := w.gradMemL2.memLp_vecEuclideanNorm
  have hf : MemLp f 2 (volume.restrict (eBall z (2 * Real.sqrt d))) := hF.memLp_vecEuclideanNorm
  have hχm : AEStronglyMeasurable χ (volume.restrict (eBall z (2 * Real.sqrt d))) :=
    hχ.continuous.aestronglyMeasurable
  have hn : MemLp n 2 (volume.restrict (eBall z (2 * Real.sqrt d))) := by
    refine hDu.mono (hχm.mul hDu.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hχ01 x).1 (vecEuclideanNorm_nonneg _)),
      Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (hχ01 x).2
  have hgrc : Continuous (fun x => vecEuclideanNorm (classicalGradient χ x)) := by
    have h : Continuous (classicalGradient χ) := continuous_pi fun i =>
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    unfold vecEuclideanNorm vecNormSq vecDot
    fun_prop
  have hgle (x : Vec d) : ‖g x‖ ≤ Gc * ‖w.toFun x‖ := by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _)),
      Real.norm_eq_abs, mul_comm Gc]
    exact mul_le_mul_of_nonneg_left (hgradχ x) (abs_nonneg _)
  have hgm : AEStronglyMeasurable g (volume.restrict (eBall z (2 * Real.sqrt d))) :=
    w.memL2.aestronglyMeasurable.norm.mul hgrc.aestronglyMeasurable
  have hg : MemLp g 2 (volume.restrict (eBall z (2 * Real.sqrt d))) :=
    MemLp.of_le_mul w.memL2 hgm (Eventually.of_forall hgle)
  set N := (eLpNorm n 2 (volume.restrict (eBall z (2 * Real.sqrt d)))).toReal with hN
  set Gn := (eLpNorm g 2 (volume.restrict (eBall z (2 * Real.sqrt d)))).toReal with hGn
  set Fn := (eLpNorm f 2 (volume.restrict (eBall z (2 * Real.sqrt d)))).toReal with hFn
  have hflux : IntegrableOn (fun x => vecDot (matVecMul (a x).transpose (w.grad x))
      (φ.toH1Function.grad x)) (eBall z (2 * Real.sqrt d)) :=
    integrableOn_vecDot_of_memVectorL2On (hmeas _ w.gradMemL2) φ.toH1Function.gradMemL2
  have hforce : IntegrableOn (fun x => vecDot (F x) (φ.toH1Function.grad x))
      (eBall z (2 * Real.sqrt d)) :=
    integrableOn_vecDot_of_memVectorL2On hF φ.toH1Function.gradMemL2
  have hnn : Integrable (fun x => n x * n x)
      (volume.restrict (eBall z (2 * Real.sqrt d))) := hn.integrable_mul hn
  have hgn : Integrable (fun x => g x * n x)
      (volume.restrict (eBall z (2 * Real.sqrt d))) := hg.integrable_mul hn
  have hfn : Integrable (fun x => f x * n x)
      (volume.restrict (eBall z (2 * Real.sqrt d))) := hf.integrable_mul hn
  have hgf : Integrable (fun x => g x * f x)
      (volume.restrict (eBall z (2 * Real.sqrt d))) := hg.integrable_mul hf
  have hsplit (x : Vec d) (p : Vec d) : vecDot p (φ.toH1Function.grad x) =
      χ x * χ x * vecDot p (w.grad x) +
        2 * (χ x * w.toFun x) * vecDot p (classicalGradient χ x) := by
    rw [hφg, hgradη]
    simp only [η, vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the coercive side
  have hlow : 1 / 2 * N ^ 2 ≤
      (∫ x in eBall z (2 * Real.sqrt d), vecDot (matVecMul (a x).transpose (w.grad x))
        (φ.toH1Function.grad x)) + 4 * ∫ x in eBall z (2 * Real.sqrt d), g x * n x := by
    rw [hN, localFactor_sq_eLpNorm_two hn, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hflux (hgn.const_mul 4)]
    refine integral_mono_ae (hnn.const_mul _) (hflux.add (hgn.const_mul 4)) ?_
    filter_upwards [hbound, hell] with x hb he
    change 1 / 2 * (n x * n x) ≤ vecDot (matVecMul (a x).transpose (w.grad x))
      (φ.toH1Function.grad x) + 4 * (g x * n x)
    rw [hsplit]
    have h1 : 1 / 2 * (n x * n x) ≤
        χ x * χ x * vecDot (matVecMul (a x).transpose (w.grad x)) (w.grad x) := by
      have h := mul_le_mul_of_nonneg_left (he (w.grad x)) (mul_self_nonneg (χ x))
      refine le_trans (le_of_eq ?_) h
      simp only [n]
      rw [← vecEuclideanNorm_sq]
      ring
    have h2 : |2 * (χ x * w.toFun x) * vecDot (matVecMul (a x).transpose (w.grad x))
        (classicalGradient χ x)| ≤ 4 * (g x * n x) := by
      have h := (abs_vecDot_le_vecEuclideanNorm_mul
        (matVecMul (a x).transpose (w.grad x)) (classicalGradient χ x)).trans
          (mul_le_mul_of_nonneg_right (hb (w.grad x)) (vecEuclideanNorm_nonneg _))
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (hχ01 x).1]
      refine (mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two
        (mul_nonneg (hχ01 x).1 (abs_nonneg _)))).trans_eq ?_
      simp only [g, n]
      ring
    linarith only [h1, (abs_le.mp h2).1]
  have hup : (∫ x in eBall z (2 * Real.sqrt d), vecDot (F x) (φ.toH1Function.grad x)) ≤
      (∫ x in eBall z (2 * Real.sqrt d), f x * n x) +
        2 * ∫ x in eBall z (2 * Real.sqrt d), g x * f x := by
    rw [← integral_const_mul, ← integral_add hfn (hgf.const_mul 2)]
    refine integral_mono_ae hforce (hfn.add (hgf.const_mul 2)) (Eventually.of_forall fun x => ?_)
    change vecDot (F x) (φ.toH1Function.grad x) ≤ f x * n x + 2 * (g x * f x)
    rw [hsplit]
    have h1 : χ x * χ x * vecDot (F x) (w.grad x) ≤ f x * n x := by
      have h := (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul (F x) (w.grad x))
      refine (mul_le_mul_of_nonneg_left h (mul_self_nonneg (χ x))).trans ?_
      have e : χ x * χ x * (vecEuclideanNorm (F x) * vecEuclideanNorm (w.grad x)) =
          χ x * (f x * n x) := by
        simp only [f, n]
        ring
      rw [e]
      exact mul_le_of_le_one_left (mul_nonneg (vecEuclideanNorm_nonneg _)
        (mul_nonneg (hχ01 x).1 (vecEuclideanNorm_nonneg _))) (hχ01 x).2
    have h2 : 2 * (χ x * w.toFun x) * vecDot (F x) (classicalGradient χ x) ≤
        2 * (g x * f x) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (hχ01 x).1]
      have h := abs_vecDot_le_vecEuclideanNorm_mul (F x) (classicalGradient χ x)
      refine (mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two
        (mul_nonneg (hχ01 x).1 (abs_nonneg _)))).trans ?_
      have e : 2 * (χ x * |w.toFun x|) *
          (vecEuclideanNorm (F x) * vecEuclideanNorm (classicalGradient χ x)) =
          χ x * (2 * (g x * f x)) := by
        simp only [f, g]
        ring
      rw [e]
      exact mul_le_of_le_one_left (mul_nonneg zero_le_two (mul_nonneg
        (mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _))
        (vecEuclideanNorm_nonneg _))) (hχ01 x).2
    exact add_le_add h1 h2
  have hquad : 1 / 2 * N ^ 2 ≤ Fn * N + 2 * Gn * Fn + 4 * Gn * N := by
    have h1 := localFactor_integral_mul_le hf hn
    have h2 := localFactor_integral_mul_le hg hf
    have h3 := localFactor_integral_mul_le hg hn
    rw [← hFn, ← hN] at h1
    rw [← hGn, ← hFn] at h2
    rw [← hGn, ← hN] at h3
    have h := heq φ
    linarith only [hlow, hup, h, h1, h2, h3]
  have hNle := le_of_quadratic ENNReal.toReal_nonneg ENNReal.toReal_nonneg hquad
  have hGle : Gn ≤ Gc *
      (eLpNorm w.toFun 2 (volume.restrict (eBall z (2 * Real.sqrt d)))).toReal := by
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) hgm
      (Eventually.of_forall hgle)
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      w.memL2.eLpNorm_ne_top) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hGc] at h'
  have hB : (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2
      (volume.restrict (eBall z (Real.sqrt d)))).toReal ≤ N := by
    refine ENNReal.toReal_mono hn.eLpNorm_ne_top ?_
    have he : (fun x => vecEuclideanNorm (w.grad x))
        =ᵐ[volume.restrict (eBall z (Real.sqrt d))] n := by
      filter_upwards [ae_restrict_mem (localFactor_isOpen_eBall z hr).measurableSet] with x hx
      simp only [n, hχ1 x hx, one_mul]
    rw [eLpNorm_congr_ae he]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hBB)
  refine hB.trans (hNle.trans (add_le_add le_rfl ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hGle (by norm_num)

/-- The Euclidean `L²` norm of a difference is bounded through a third field. -/
private theorem toReal_norm_sub_le {μ : Measure (Vec d)} {F G H : Vec d → Vec d}
    (hF : MemLp (fun x => vecEuclideanNorm (F x - H x)) 2 μ)
    (hG : MemLp (fun x => vecEuclideanNorm (G x - H x)) 2 μ)
    (hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (F x - G x)) μ) :
    (eLpNorm (fun x => vecEuclideanNorm (F x - G x)) 2 μ).toReal ≤
      (eLpNorm (fun x => vecEuclideanNorm (F x - H x)) 2 μ).toReal +
        (eLpNorm (fun x => vecEuclideanNorm (G x - H x)) 2 μ).toReal := by
  rw [← ENNReal.toReal_add hF.eLpNorm_ne_top hG.eLpNorm_ne_top]
  refine ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hF.eLpNorm_ne_top, hG.eLpNorm_ne_top⟩) ?_
  refine le_trans (eLpNorm_mono_real hm
    (g := fun x => vecEuclideanNorm (F x - H x) + vecEuclideanNorm (G x - H x)) fun x => ?_)
    (eLpNorm_add_le (by norm_num))
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
  have h : F x - G x = (F x - H x) + (-1 : ℝ) • (G x - H x) := by
    rw [neg_one_smul]
    abel
  rw [h]
  refine (vecEuclideanNorm_add_le _ _).trans_eq ?_
  rw [vecEuclideanNorm_smul, abs_neg, abs_one, one_mul]

/-- **Passage to the limit in the equation**: if `u_n → ρ` and `F_n → F` in `L²(B_{2√d}(z))`,
and `∫ aᵗ∇u_n·∇φ = ∫ F_n·∇φ` on `B_{2√d}(z)` and on `B_z`, then `ρ ∈ H¹(B_z)` and
`∫ aᵗ∇ρ·∇φ = ∫ F·∇φ` on `B_z`. -/
theorem localFactor_limit_equation (hd : 3 ≤ d) (z : Vec d) {a : CoeffField d} {c : ℝ}
    (hc : c ≤ 1 / 2)
    (ha : AEStronglyMeasurable a (volume.restrict (eBall z (2 * Real.sqrt d))))
    (hnear : ∀ᵐ x ∂volume.restrict (eBall z (2 * Real.sqrt d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x - 1) ξ) ≤ c * vecEuclideanNorm ξ)
    (u : ℕ → H1Function (eBall z (2 * Real.sqrt d))) (F : ℕ → Vec d → Vec d)
    (F₀ : Vec d → Vec d) (ρ : Vec d → ℝ)
    (hF : ∀ n, MemVectorL2On (eBall z (2 * Real.sqrt d)) (F n))
    (hF₀ : MemVectorL2On (eBall z (2 * Real.sqrt d)) F₀)
    (hρ : MemLp ρ 2 (volume.restrict (eBall z (2 * Real.sqrt d))))
    (hFlim : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (F n x - F₀ x)) 2
      (volume.restrict (eBall z (2 * Real.sqrt d)))) atTop (𝓝 0))
    (hulim : Tendsto (fun n => eLpNorm (fun x => u n x - ρ x) 2
      (volume.restrict (eBall z (2 * Real.sqrt d)))) atTop (𝓝 0))
    (heq : ∀ n, ∀ φ : H10Function (eBall z (2 * Real.sqrt d)),
      ∫ x in eBall z (2 * Real.sqrt d),
          vecDot (matVecMul (a x).transpose ((u n).grad x)) (φ.grad x) =
        ∫ x in eBall z (2 * Real.sqrt d), vecDot (F n x) (φ.grad x))
    (heqB : ∀ n, ∀ φ : H10Function (eBall z (Real.sqrt d)),
      ∫ x in eBall z (Real.sqrt d),
          vecDot (matVecMul (a x).transpose ((u n).grad x)) (φ.grad x) =
        ∫ x in eBall z (Real.sqrt d), vecDot (F n x) (φ.grad x)) :
    ∃ v : H1Function (eBall z (Real.sqrt d)), v.toFun = ρ ∧
      ∀ φ : H10Function (eBall z (Real.sqrt d)),
        IntegrableOn (fun x => vecDot (matVecMul (a x).transpose (v.grad x)) (φ.grad x))
          (eBall z (Real.sqrt d)) ∧
        ∫ x in eBall z (Real.sqrt d),
            vecDot (matVecMul (a x).transpose (v.grad x)) (φ.grad x) =
          ∫ x in eBall z (Real.sqrt d), vecDot (F₀ x) (φ.grad x) := by
  have hr := localFactor_radius_pos hd
  have hBB : eBall z (Real.sqrt d) ⊆ eBall z (2 * Real.sqrt d) :=
    localFactor_eBall_mono z (by linarith only [hr])
  have hμ : volume.restrict (eBall z (Real.sqrt d)) ≤
      volume.restrict (eBall z (2 * Real.sqrt d)) := Measure.restrict_mono_set volume hBB
  have hBo : IsOpen (eBall z (Real.sqrt d)) := localFactor_isOpen_eBall z hr
  have : IsFiniteMeasure (volumeOn (eBall z (2 * Real.sqrt d))) :=
    isFiniteMeasure_restrict.mpr
      (localFactor_isBounded_eBall z (mul_pos two_pos hr)).measure_lt_top.ne
  have hac := localFactor_isBoundedCoercive hc ha hnear
  have hbound : ∀ᵐ x ∂volume.restrict (eBall z (2 * Real.sqrt d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x).transpose ξ) ≤ 2 * vecEuclideanNorm ξ :=
    hnear.mono fun x hx ξ => localFactor_transpose_bound (by norm_num)
      (fun ξ => (localFactor_matrix_bounds hc hx ξ).1) ξ
  have hell : ∀ᵐ x ∂volume.restrict (eBall z (2 * Real.sqrt d)), ∀ ξ : Vec d,
      1 / 2 * vecNormSq ξ ≤ vecDot (matVecMul (a x).transpose ξ) ξ :=
    hnear.mono fun x hx ξ => by
      refine (localFactor_matrix_bounds hc hx ξ).2.trans_eq ?_
      rw [vecDot_comm (matVecMul (a x).transpose ξ)]
      exact (Matrix.dotProduct_transpose_mulVec (a x) ξ ξ).symm
  have hmeas (G : Vec d → Vec d) (hG : MemVectorL2On (eBall z (2 * Real.sqrt d)) G) :
      MemVectorL2On (eBall z (2 * Real.sqrt d)) (fun x => matVecMul (a x).transpose (G x)) :=
    memVectorL2On_matVecMul_transpose hac hG
  obtain ⟨C, hC, hcac⟩ := caccioppoli hd z hbound hell hmeas
  -- the two errors
  have hFe (n : ℕ) : MemLp (fun x => vecEuclideanNorm (F n x - F₀ x)) 2
      (volume.restrict (eBall z (2 * Real.sqrt d))) := by
    have h : MemVectorL2On (eBall z (2 * Real.sqrt d)) (fun x => F n x - F₀ x) :=
      fun i => (hF n i).sub (hF₀ i)
    exact h.memLp_vecEuclideanNorm
  have hue (n : ℕ) : MemLp (fun x => u n x - ρ x) 2
      (volume.restrict (eBall z (2 * Real.sqrt d))) := (u n).memL2.sub hρ
  set α : ℕ → ℝ := fun n => (eLpNorm (fun x => vecEuclideanNorm (F n x - F₀ x)) 2
    (volume.restrict (eBall z (2 * Real.sqrt d)))).toReal with hα
  set β : ℕ → ℝ := fun n => (eLpNorm (fun x => u n x - ρ x) 2
    (volume.restrict (eBall z (2 * Real.sqrt d)))).toReal with hβ
  have hα0 : Tendsto α atTop (𝓝 0) := (ENNReal.tendsto_toReal (by norm_num)).comp hFlim
  have hβ0 : Tendsto β atTop (𝓝 0) := (ENNReal.tendsto_toReal (by norm_num)).comp hulim
  have hdiff (n k : ℕ) : (eLpNorm (fun x => vecEuclideanNorm ((u n).grad x - (u k).grad x)) 2
      (volume.restrict (eBall z (Real.sqrt d)))).toReal ≤
        3 * (α n + α k) + C * (β n + β k) := by
    have hFF : MemVectorL2On (eBall z (2 * Real.sqrt d)) (fun x => F n x - F k x) :=
      fun i => (hF n i).sub (hF k i)
    have h := hcac (u n - u k) (fun x => F n x - F k x) hFF (fun φ => by
      have hl : (fun x => vecDot (matVecMul (a x).transpose ((u n - u k).grad x)) (φ.grad x)) =
          fun x => vecDot (matVecMul (a x).transpose ((u n).grad x)) (φ.grad x) -
            vecDot (matVecMul (a x).transpose ((u k).grad x)) (φ.grad x) := by
        funext x
        change vecDot ((a x).transpose.mulVec ((u n).grad x - (u k).grad x)) (φ.grad x) =
          vecDot ((a x).transpose.mulVec ((u n).grad x)) (φ.grad x) -
            vecDot ((a x).transpose.mulVec ((u k).grad x)) (φ.grad x)
        rw [Matrix.mulVec_sub]
        simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have hr' : (fun x => vecDot (F n x - F k x) (φ.grad x)) =
          fun x => vecDot (F n x) (φ.grad x) - vecDot (F k x) (φ.grad x) := by
        funext x
        simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hl, hr', integral_sub, integral_sub, heq n φ, heq k φ]
      · exact integrableOn_vecDot_of_memVectorL2On (hF n) φ.gradMemL2
      · exact integrableOn_vecDot_of_memVectorL2On (hF k) φ.gradMemL2
      · exact integrableOn_vecDot_of_memVectorL2On (hmeas _ (u n).gradMemL2) φ.gradMemL2
      · exact integrableOn_vecDot_of_memVectorL2On (hmeas _ (u k).gradMemL2) φ.gradMemL2)
    have hgr : (fun x => vecEuclideanNorm ((u n - u k).grad x)) =
        fun x => vecEuclideanNorm ((u n).grad x - (u k).grad x) := rfl
    rw [hgr] at h
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (mul_le_mul_of_nonneg_left ?_ hC))
    · exact toReal_norm_sub_le (hFe n) (hFe k) hFF.memLp_vecEuclideanNorm.aestronglyMeasurable
    · have hm : MemLp (fun x => (u n - u k) x) 2
          (volume.restrict (eBall z (2 * Real.sqrt d))) := (u n - u k).memL2
      change _ ≤ (eLpNorm (fun x => u n x - ρ x) 2 _).toReal +
        (eLpNorm (fun x => u k x - ρ x) 2 _).toReal
      rw [← ENNReal.toReal_add (hue n).eLpNorm_ne_top (hue k).eLpNorm_ne_top]
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨(hue n).eLpNorm_ne_top, (hue k).eLpNorm_ne_top⟩) ?_
      have he : (u n - u k).toFun =
          (fun x => u n x - ρ x) - fun x => u k x - ρ x := by
        funext x
        change u n x - u k x = (u n x - ρ x) - (u k x - ρ x)
        ring
      rw [he]
      exact eLpNorm_sub_le (by norm_num)
  -- the gradients form a Cauchy sequence in `L²(B_z)`
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hgradB (n : ℕ) (i : Fin d) : MemLp (fun x => (u n).grad x i) 2
      (volume.restrict (eBall z (Real.sqrt d))) := ((u n).gradMemL2 i).mono_measure hμ
  have hcauchy (i : Fin d) : CauchySeq fun n => (hgradB n i).toLp (fun x => (u n).grad x i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have herr : Tendsto (fun n => 3 * α n + C * β n) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hα0.const_mul 3).add (hβ0.const_mul C)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (herr.eventually_lt_const (half_pos hε))
    refine ⟨N, fun n hn k hk => ?_⟩
    rw [dist_edist, Lp.edist_toLp_toLp]
    have hvec : MemLp (fun x => vecEuclideanNorm ((u n).grad x - (u k).grad x)) 2
        (volume.restrict (eBall z (Real.sqrt d))) := by
      have h : MemVectorL2On (eBall z (Real.sqrt d))
          (fun x => (u n).grad x - (u k).grad x) := fun j => (hgradB n j).sub (hgradB k j)
      exact h.memLp_vecEuclideanNorm
    have hle : (eLpNorm ((fun x => (u n).grad x i) - fun x => (u k).grad x i) 2
        (volume.restrict (eBall z (Real.sqrt d)))).toReal ≤
          (eLpNorm (fun x => vecEuclideanNorm ((u n).grad x - (u k).grad x)) 2
            (volume.restrict (eBall z (Real.sqrt d)))).toReal := by
      refine ENNReal.toReal_mono hvec.eLpNorm_ne_top
        (eLpNorm_mono ((hgradB n i).sub (hgradB k i)).aestronglyMeasurable fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact abs_apply_le_vecEuclideanNorm ((u n).grad x - (u k).grad x) i
    refine lt_of_le_of_lt (hle.trans (hdiff n k)) ?_
    have h1 := hN n hn
    have h2 := hN k hk
    linarith only [h1, h2]
  have hex (i : Fin d) := cauchySeq_tendsto_of_complete (hcauchy i)
  choose G hG using hex
  let Dv : Vec d → Vec d := fun x i => G i x
  have hDv : MemVectorL2On (eBall z (Real.sqrt d)) Dv := fun i => Lp.memLp (G i)
  have hGlim (i : Fin d) : Tendsto (fun n => eLpNorm (fun x => (u n).grad x i - Dv x i) 2
      (volume.restrict (eBall z (Real.sqrt d)))) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hG i)
    refine h.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(hgradB n i).coeFn_toLp] with x hx
    rw [Pi.sub_apply, hx]
  have huB : Tendsto (fun n => eLpNorm (fun x => u n x - ρ x) 2
      (volume.restrict (eBall z (Real.sqrt d)))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hulim (fun _ => bot_le)
      fun _ => eLpNorm_mono_measure _ hμ
  have hρB : MemLp ρ 2 (volume.restrict (eBall z (Real.sqrt d))) := hρ.mono_measure hμ
  -- pairing with a fixed `L²` function passes to the limit
  have hpair {f : ℕ → Vec d → ℝ} {f₀ g : Vec d → ℝ}
      (hf : ∀ n, MemLp (f n) 2 (volume.restrict (eBall z (Real.sqrt d))))
      (hf₀ : MemLp f₀ 2 (volume.restrict (eBall z (Real.sqrt d))))
      (hg : MemLp g 2 (volume.restrict (eBall z (Real.sqrt d))))
      (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2
        (volume.restrict (eBall z (Real.sqrt d)))) atTop (𝓝 0)) :
      Tendsto (fun n => ∫ x in eBall z (Real.sqrt d), f n x * g x) atTop
        (𝓝 (∫ x in eBall z (Real.sqrt d), f₀ x * g x)) := by
    have he : Tendsto (fun n => (eLpNorm (fun x => f n x - f₀ x) 2
        (volume.restrict (eBall z (Real.sqrt d)))).toReal *
          (eLpNorm (fun x => |g x|) 2 (volume.restrict (eBall z (Real.sqrt d)))).toReal)
        atTop (𝓝 0) := by
      have h := ((ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ∞)).comp hlim).mul_const
        (eLpNorm (fun x => |g x|) 2 (volume.restrict (eBall z (Real.sqrt d)))).toReal
      rwa [ENNReal.toReal_zero, zero_mul] at h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) he
    have hfg : Integrable (fun x => f n x * g x)
        (volume.restrict (eBall z (Real.sqrt d))) := (hf n).integrable_mul hg
    have hf₀g : Integrable (fun x => f₀ x * g x)
        (volume.restrict (eBall z (Real.sqrt d))) := hf₀.integrable_mul hg
    have hsub : MemLp (fun x => |f n x - f₀ x|) 2
        (volume.restrict (eBall z (Real.sqrt d))) := ((hf n).sub hf₀).norm
    have hga : MemLp (fun x => |g x|) 2
        (volume.restrict (eBall z (Real.sqrt d))) := hg.norm
    rw [← integral_sub hfg hf₀g]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h := localFactor_integral_mul_le hsub hga
    have hn : (eLpNorm (fun x => |f n x - f₀ x|) 2
        (volume.restrict (eBall z (Real.sqrt d)))) =
          eLpNorm (fun x => f n x - f₀ x) 2 (volume.restrict (eBall z (Real.sqrt d))) :=
      eLpNorm_norm _ ((hf n).sub hf₀).aestronglyMeasurable
    rw [hn] at h
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) h
    change ‖f n x * g x - f₀ x * g x‖ = |f n x - f₀ x| * |g x|
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  -- the limit is a weak gradient
  have hweak : HasWeakGradientOn (eBall z (Real.sqrt d)) ρ Dv := by
    intro i φ hφ hφc hφs
    have hφ2 : MemLp φ 2 (volume.restrict (eBall z (Real.sqrt d))) :=
      (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hφc).restrict _
    have hdφc : Continuous (fun x => fderiv ℝ φ x (basisVec i)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ : MemLp (fun x => fderiv ℝ φ x (basisVec i)) 2
        (volume.restrict (eBall z (Real.sqrt d))) :=
      (hdφc.memLp_of_hasCompactSupport (μ := volume) (p := 2)
        (hφc.fderiv_apply ℝ (basisVec i))).restrict _
    have hu2 (n : ℕ) : MemLp (u n).toFun 2 (volume.restrict (eBall z (Real.sqrt d))) :=
      (u n).memL2.mono_measure hμ
    have h1 := hpair hu2 hρB hdφ huB
    have h2 := hpair (fun n => hgradB n i) (hDv i) hφ2 (hGlim i)
    have h3 (n : ℕ) : ∫ x in eBall z (Real.sqrt d), u n x * fderiv ℝ φ x (basisVec i) =
        -∫ x in eBall z (Real.sqrt d), (u n).grad x i * φ x :=
      ((u n).restrict hBo hBB).hasWeakGradient i φ hφ hφc hφs
    exact tendsto_nhds_unique (h1.congr h3) h2.neg
  let v : H1Function (eBall z (Real.sqrt d)) :=
    { toFun := ρ
      grad := Dv
      memL2 := hρB
      gradMemL2 := hDv
      hasWeakGradient := hweak }
  refine ⟨v, rfl, fun φ => ?_⟩
  have hacB := localFactor_isBoundedCoercive hc (ha.mono_measure hμ) (ae_mono hμ hnear)
  have hint {G : Vec d → Vec d} (hG : MemVectorL2On (eBall z (Real.sqrt d)) G) :
      IntegrableOn (fun x => vecDot (matVecMul (a x).transpose (G x)) (φ.grad x))
        (eBall z (Real.sqrt d)) :=
    integrableOn_vecDot_of_memVectorL2On (memVectorL2On_matVecMul_transpose hacB hG) φ.gradMemL2
  refine ⟨hint hDv, ?_⟩
  -- the flux side, written through `a ∇φ`
  have haφ : MemVectorL2On (eBall z (Real.sqrt d)) (fun x => matVecMul (a x) (φ.grad x)) :=
    hacB.memVectorL2On_matVecMul φ.gradMemL2
  have hsum {G H : Vec d → Vec d} (hG : MemVectorL2On (eBall z (Real.sqrt d)) G)
      (hH : MemVectorL2On (eBall z (Real.sqrt d)) H) :
      ∫ x in eBall z (Real.sqrt d), vecDot (G x) (H x) =
        ∑ i, ∫ x in eBall z (Real.sqrt d), G x i * H x i :=
    integral_finsetSum _ fun i _ => (hG i).integrable_mul (hH i)
  have hadj (G : Vec d → Vec d) : (fun x => vecDot (matVecMul (a x).transpose (G x))
      (φ.grad x)) = fun x => vecDot (G x) (matVecMul (a x) (φ.grad x)) := by
    funext x
    rw [vecDot_comm]
    exact Matrix.dotProduct_transpose_mulVec (a x) (φ.grad x) (G x)
  have hL : Tendsto (fun n => ∫ x in eBall z (Real.sqrt d),
      vecDot (matVecMul (a x).transpose ((u n).grad x)) (φ.grad x)) atTop
      (𝓝 (∫ x in eBall z (Real.sqrt d),
        vecDot (matVecMul (a x).transpose (Dv x)) (φ.grad x))) := by
    simp only [hadj]
    rw [hsum hDv haφ]
    simp only [fun n => hsum (G := (u n).grad) (fun i => hgradB n i) haφ]
    exact tendsto_finsetSum _ fun i _ =>
      hpair (fun n => hgradB n i) (hDv i) (haφ i) (hGlim i)
  have hR : Tendsto (fun n => ∫ x in eBall z (Real.sqrt d), vecDot (F n x) (φ.grad x)) atTop
      (𝓝 (∫ x in eBall z (Real.sqrt d), vecDot (F₀ x) (φ.grad x))) := by
    have hFB (n : ℕ) : MemVectorL2On (eBall z (Real.sqrt d)) (F n) :=
      fun i => (hF n i).mono_measure hμ
    have hF₀B : MemVectorL2On (eBall z (Real.sqrt d)) F₀ := fun i => (hF₀ i).mono_measure hμ
    rw [hsum hF₀B φ.gradMemL2]
    simp only [fun n => hsum (hFB n) φ.gradMemL2]
    refine tendsto_finsetSum _ fun i _ => hpair (fun n => hFB n i) (hF₀B i) (φ.gradMemL2 i) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFlim (fun _ => bot_le)
      fun n => ?_
    refine le_trans (eLpNorm_mono ((hFB n i).sub (hF₀B i)).aestronglyMeasurable fun x => ?_)
      (eLpNorm_mono_measure _ hμ)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact abs_apply_le_vecEuclideanNorm (F n x - F₀ x) i
  exact tendsto_nhds_unique (hL.congr fun n => heqB n φ) hR

end IsotropicDrift.LocalFactor
