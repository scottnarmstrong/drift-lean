/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Proofs.LocalFactor.Ball
import IsotropicDrift.Proofs.LocalFactor.Coefficient
import IsotropicDrift.Proofs.LocalFactor.MaxPrinciple
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import IsotropicDrift.Foundations.Truncation.CompositionTrace
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.Ch4.H10Truncation
import PDEFoundation.Sobolev.H1.Mean
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The boundary bound for `ρ / h_z` (Section 15)

For a continuous positive weak solution `ρ` of the equation of `h_z`, and `M = max_{∂B_z} ρ`,
the function `ρ / M - h_z` solves the same equation and is nonpositive on `∂B_z`, hence in `B_z`
by the maximum principle; similarly for `h_z - ρ / m` with `m = min_{∂B_z} ρ`. The print instead
tests the equation for `w = ρ / h_z` with `(w - M)₊`; that route uses `ρ / h_z ∈ H¹ ∩ L^∞`.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.LocalFactor

open Construction Foundations Foundations.RoughDrift

variable {d : ℕ}

/-- A linear combination of solutions of the adjoint equation solves it. -/
theorem localFactor_adjointSol_lincomb {U : Set (Vec d)} {a : CoeffField d} {b : Vec d → Vec d}
    {u v : H1Function U} (hu : IsWeakAdjointSol a b U u) (hv : IsWeakAdjointSol a b U v)
    (r s : ℝ) : IsWeakAdjointSol a b U (r • u + s • v) := by
  intro φ
  obtain ⟨i₁, i₂, e₁⟩ := hu φ
  obtain ⟨j₁, j₂, e₂⟩ := hv φ
  have hflux : (fun x => vecDot (matVecMul (a x).transpose ((r • u + s • v).grad x))
        (φ.grad x)) = fun x => r * vecDot (matVecMul (a x).transpose (u.grad x)) (φ.grad x) +
          s * vecDot (matVecMul (a x).transpose (v.grad x)) (φ.grad x) := by
    funext x
    change vecDot ((a x).transpose.mulVec (r • u.grad x + s • v.grad x)) (φ.grad x) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change vecDot (r • matVecMul (a x).transpose (u.grad x) +
      s • matVecMul (a x).transpose (v.grad x)) (φ.grad x) = _
    simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hdrift : (fun x => vecDot (b x) (φ.grad x) * (r • u + s • v) x) =
      fun x => r * (vecDot (b x) (φ.grad x) * u x) + s * (vecDot (b x) (φ.grad x) * v x) := by
    funext x
    change vecDot (b x) (φ.grad x) * (r * u x + s * v x) = _
    ring
  have k₁ : IntegrableOn (fun x => r * vecDot (matVecMul (a x).transpose (u.grad x))
      (φ.grad x) + s * vecDot (matVecMul (a x).transpose (v.grad x)) (φ.grad x)) U :=
    (i₁.const_mul r).add (j₁.const_mul s)
  have k₂ : IntegrableOn (fun x => r * (vecDot (b x) (φ.grad x) * u x) +
      s * (vecDot (b x) (φ.grad x) * v x)) U := (i₂.const_mul r).add (j₂.const_mul s)
  refine ⟨hflux ▸ k₁, hdrift ▸ k₂, ?_⟩
  rw [hflux, hdrift, integral_add (i₁.const_mul r) (j₁.const_mul s),
    integral_add (i₂.const_mul r) (j₂.const_mul s), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  linear_combination r * e₁ + s * e₂

/-- A continuous inequality which holds almost everywhere on an open set holds on it. -/
private theorem le_of_ae_le_of_continuousOn {U : Set (Vec d)} (hU : IsOpen U)
    {f g : Vec d → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ᵐ x ∂volume.restrict U, f x ≤ g x) : ∀ x ∈ U, f x ≤ g x := by
  have hopen : IsOpen (U ∩ (fun x => f x - g x) ⁻¹' Ioi 0) :=
    (hf.sub hg).isOpen_inter_preimage hU isOpen_Ioi
  have hnull : volume (U ∩ (fun x => f x - g x) ⁻¹' Ioi 0) = 0 := by
    rw [ae_restrict_iff' hU.measurableSet, ae_iff] at h
    refine measure_mono_null (fun x hx => ?_) h
    exact fun himp => absurd (himp hx.1) (not_le.mpr (sub_pos.mp hx.2))
  intro x hx
  by_contra hcon
  exact eq_empty_iff_forall_notMem.mp ((hopen.measure_eq_zero_iff volume).mp hnull) x
    ⟨hx, sub_pos.mpr (not_le.mp hcon)⟩

/-- If `u = g + w` with `w ∈ H¹₀(B_z)` and `g` continuous and nonpositive on `∂B_z`, then
`(u - ε)₊ ∈ H¹₀(B_z)` for every `ε > 0`. -/
private theorem memH10_posPart_of_sphere (hd : 3 ≤ d) (z : Vec d)
    (u g : H1Function (eBall z (Real.sqrt d))) (w : H10Function (eBall z (Real.sqrt d)))
    (hg : Continuous g.toFun)
    (hsphere : ∀ y : Vec d, vecEuclideanNorm (y - z) = Real.sqrt d → g y ≤ 0)
    (hu : ∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)),
      u x = g x + w.toH1Function.toFun x) {ε : ℝ} (hε : 0 < ε) :
    MemH10 (eBall z (Real.sqrt d)) (fun x => max (u x - ε) 0) := by
  have hr := localFactor_radius_pos hd
  have hBo : IsOpen (eBall z (Real.sqrt d)) := localFactor_isOpen_eBall z hr
  have hfin : volume (eBall z (Real.sqrt d)) ≠ ⊤ :=
    (localFactor_isBounded_eBall z hr).measure_lt_top.ne
  have : IsFiniteMeasure (volumeOn (eBall z (Real.sqrt d))) := isFiniteMeasure_restrict.mpr hfin
  let K : Set (Vec d) := {y | vecEuclideanNorm (y - z) ≤ Real.sqrt d ∧ ε ≤ g y}
  have hKc : IsClosed K :=
    (isClosed_le (localFactor_continuous_dist z) continuous_const).inter
      (isClosed_le continuous_const hg)
  have hKb : Bornology.IsBounded K :=
    (localFactor_isBounded_eBall z (r := Real.sqrt d + 1) (by linarith only [hr])).subset
      fun y hy => lt_of_le_of_lt hy.1 (lt_add_one _)
  have hKB : K ⊆ eBall z (Real.sqrt d) := fun y hy => by
    refine lt_of_le_of_ne hy.1 fun h => ?_
    exact absurd (hy.2.trans (hsphere y h)) (not_le.mpr hε)
  let gp := positivePartOpen hBo g ε (memL2On_positivePart_of_finite g hfin ε)
  obtain ⟨P, hP, -⟩ := Truncation.exists_h10_of_compact_inside hBo
    (Metric.isCompact_of_isClosed_isBounded hKc hKb) hKB gp (fun y hy => by
      change max (g y - ε) 0 = 0
      refine max_eq_right (sub_nonpos.mpr (le_of_not_ge fun h => hy.2 ⟨?_, h⟩))
      exact le_of_lt hy.1)
  let Q := positivePartH10 hBo hfin w (le_refl (0 : ℝ))
  let T := h10Sub P (h10Sub (h10Sub Q Q) Q)
  let up := positivePartOpen hBo u ε (memL2On_positivePart_of_finite u hfin ε)
  refine memH10_of_ae_nonneg_of_ae_le hBo hfin up T
    (Eventually.of_forall fun _ => le_max_right _ _) ?_
  filter_upwards [hu, ae_restrict_mem hBo.measurableSet] with x hx hxB
  have hT : T.toH1Function.toFun x = max (g x - ε) 0 + max (w.toH1Function.toFun x - 0) 0 := by
    have h : T.toH1Function.toFun x = P.toH1Function.toFun x -
        ((Q.toH1Function.toFun x - Q.toH1Function.toFun x) - Q.toH1Function.toFun x) := rfl
    rw [h, sub_self, zero_sub, sub_neg_eq_add, hP hxB]
    rfl
  change max (u x - ε) 0 ≤ T.toH1Function.toFun x
  rw [hT, sub_zero, hx]
  have h1 := le_max_left (g x - ε) 0
  have h2 := le_max_right (g x - ε) 0
  have h3 := le_max_left (w.toH1Function.toFun x) 0
  have h4 := le_max_right (w.toH1Function.toFun x) 0
  exact max_le (by linarith only [h1, h3]) (by linarith only [h2, h4])

/-- The sphere `∂B_z` is compact and nonempty. -/
private theorem sphere_compact_nonempty (hd : 3 ≤ d) (z : Vec d) :
    IsCompact {y : Vec d | vecEuclideanNorm (y - z) = Real.sqrt d} ∧
      {y : Vec d | vecEuclideanNorm (y - z) = Real.sqrt d}.Nonempty := by
  have hr := localFactor_radius_pos hd
  refine ⟨Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (localFactor_continuous_dist z) continuous_const)
    ((localFactor_isBounded_eBall z (r := Real.sqrt d + 1) (by linarith only [hr])).subset
      fun y hy => lt_of_le_of_lt (le_of_eq hy) (lt_add_one _)), ?_⟩
  let i : Fin d := ⟨0, by omega⟩
  refine ⟨z + Real.sqrt d • basisVec i, ?_⟩
  change vecEuclideanNorm (z + Real.sqrt d • basisVec i - z) = Real.sqrt d
  have h1 : vecEuclideanNorm (basisVec i) = 1 := by
    have h : vecNormSq (basisVec i) = 1 := by
      simp [vecNormSq, vecDot, basisVec_apply]
    rw [vecEuclideanNorm, h, Real.sqrt_one]
  rw [add_sub_cancel_left, vecEuclideanNorm_smul, h1, mul_one, abs_of_pos hr]

/-- **The boundary bound, deterministic form**: if `ρ` is a continuous positive weak solution of
the equation of `h_z` in `B_z`, then `min_{∂B_z} ρ ≤ ρ / h_z ≤ max_{∂B_z} ρ` in `B_z`. -/
theorem localFactor_boundary (hd : 3 ≤ d) (z : Vec d) {a : CoeffField d} {b : Vec d → Vec d}
    {c : ℝ} (hc : c ≤ 1 / 2)
    (ha : AEStronglyMeasurable a (volume.restrict (eBall z (Real.sqrt d))))
    (hnear : ∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x - 1) ξ) ≤ c * vecEuclideanNorm ξ)
    (hb : ∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ)
      (volume.restrict (eBall z (Real.sqrt d))))
    (v : H1Function (eBall z (Real.sqrt d)))
    (hv : IsUnitAdjointSolution (eBall z (Real.sqrt d)) a b v)
    (hvc : ContinuousOn v.toFun (eBall z (Real.sqrt d)))
    (hvpos : ∀ x ∈ eBall z (Real.sqrt d), 0 < v x)
    (ρ : H1Function (eBall z (Real.sqrt d))) (hρc : Continuous ρ.toFun)
    (hρpos : ∀ x, 0 < ρ x)
    (hρ : IsWeakAdjointSol a b (eBall z (Real.sqrt d)) ρ) :
    ∀ x ∈ eBall z (Real.sqrt d),
      (∃ y, vecEuclideanNorm (y - z) = Real.sqrt d ∧ ρ y ≤ ρ x / v x) ∧
        ∃ y, vecEuclideanNorm (y - z) = Real.sqrt d ∧ ρ x / v x ≤ ρ y := by
  have hr := localFactor_radius_pos hd
  have hBo : IsOpen (eBall z (Real.sqrt d)) := localFactor_isOpen_eBall z hr
  have hBb : Bornology.IsBounded (eBall z (Real.sqrt d)) := localFactor_isBounded_eBall z hr
  have : IsFiniteMeasure (volumeOn (eBall z (Real.sqrt d))) :=
    isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  have hac := localFactor_isBoundedCoercive hc ha hnear
  have hbm : MemDriftLpOn (eBall z (Real.sqrt d)) b := memDriftLpOn_of_components hb
  obtain ⟨⟨w, hw, -⟩, hvsol⟩ := localFactor_adjointSol_of_isUnit hd hBo hBb hac hbm hv
  obtain ⟨hScpt, hSne⟩ := sphere_compact_nonempty hd z
  obtain ⟨yM, hyM, hmax⟩ := hScpt.exists_isMaxOn hSne hρc.continuousOn
  obtain ⟨ym, hym, hmin⟩ := hScpt.exists_isMinOn hSne hρc.continuousOn
  have hM : 0 < ρ yM := hρpos yM
  have hm : 0 < ρ ym := hρpos ym
  let one : H1Function (eBall z (Real.sqrt d)) := H1Function.const 1
  -- the upper bound
  have hup : ∀ x ∈ eBall z (Real.sqrt d), (ρ yM)⁻¹ * ρ x ≤ v x := by
    let u := (ρ yM)⁻¹ • ρ + (-1 : ℝ) • v
    let g := (ρ yM)⁻¹ • ρ - one
    have hsol := localFactor_adjointSol_lincomb hρ hvsol (ρ yM)⁻¹ (-1)
    have hnonpos := localFactor_adjoint_nonpos hd hBo hBb (by norm_num) hac hbm u hsol
      fun ε hε => memH10_posPart_of_sphere hd z u g (h10Sub (h10Sub w w) w)
        ((hρc.const_smul (ρ yM)⁻¹).sub continuous_const)
        (fun y hy => by
          change (ρ yM)⁻¹ * ρ y - 1 ≤ 0
          have h := mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hmax y hy)
            (inv_nonneg.mpr hM.le)
          rw [inv_mul_cancel₀ hM.ne'] at h
          exact sub_nonpos.mpr h)
        (hw.mono fun x hx => by
          change (ρ yM)⁻¹ * ρ x + (-1) * v x = ((ρ yM)⁻¹ * ρ x - 1) +
            ((w.toH1Function.toFun x - w.toH1Function.toFun x) - w.toH1Function.toFun x)
          rw [← hx]
          ring) hε
    refine le_of_ae_le_of_continuousOn hBo (continuousOn_const.mul hρc.continuousOn) hvc ?_
    filter_upwards [hnonpos] with x hx
    change (ρ yM)⁻¹ * ρ x + (-1) * v x ≤ 0 at hx
    linarith only [hx]
  -- the lower bound
  have hlow : ∀ x ∈ eBall z (Real.sqrt d), v x ≤ (ρ ym)⁻¹ * ρ x := by
    let u := (-(ρ ym)⁻¹) • ρ + (1 : ℝ) • v
    let g := one + (-(ρ ym)⁻¹) • ρ
    have hsol := localFactor_adjointSol_lincomb hρ hvsol (-(ρ ym)⁻¹) 1
    have hnonpos := localFactor_adjoint_nonpos hd hBo hBb (by norm_num) hac hbm u hsol
      fun ε hε => memH10_posPart_of_sphere hd z u g w
        (continuous_const.add (hρc.const_smul (-(ρ ym)⁻¹)))
        (fun y hy => by
          change 1 + -(ρ ym)⁻¹ * ρ y ≤ 0
          have h := mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin y hy)
            (inv_nonneg.mpr hm.le)
          rw [inv_mul_cancel₀ hm.ne'] at h
          rw [neg_mul, ← sub_eq_add_neg]
          exact sub_nonpos.mpr h)
        (hw.mono fun x hx => by
          change -(ρ ym)⁻¹ * ρ x + 1 * v x = (1 + -(ρ ym)⁻¹ * ρ x) + w.toH1Function.toFun x
          rw [← hx]
          ring) hε
    refine le_of_ae_le_of_continuousOn hBo hvc (continuousOn_const.mul hρc.continuousOn) ?_
    filter_upwards [hnonpos] with x hx
    change -(ρ ym)⁻¹ * ρ x + 1 * v x ≤ 0 at hx
    linarith only [hx]
  intro x hx
  constructor
  · refine ⟨ym, hym, ?_⟩
    rw [le_div_iff₀ (hvpos x hx)]
    have h := mul_le_mul_of_nonneg_left (hlow x hx) hm.le
    rwa [mul_inv_cancel_left₀ hm.ne'] at h
  · refine ⟨yM, hyM, ?_⟩
    rw [div_le_iff₀ (hvpos x hx)]
    have h := mul_le_mul_of_nonneg_left (hup x hx) hM.le
    rwa [mul_inv_cancel_left₀ hM.ne'] at h

end IsotropicDrift.LocalFactor
