/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import IsotropicDrift.Foundations.PatchB.Linear
import IsotropicDrift.Proofs.UpdateTestPair.Basic

/-!
# `e.upd.compare`, the data of a test pair and of the residual (Section 11)

* `cmpA_testPair_data`: the bounds of a `TestPair` in the form used by Stages 1–3, the function
  `Ψ̄ ∈ H¹₀(U)` with `F = 𝐕 + ∇Ψ̄`, and the weak equation `∫_U σF·∇ψ = ∫_U a ψ`;
* `cmpA_residual_zero`: the residual `f_ν` vanishes a.e. on `𝒫_n^- ∪ ⋃𝒟_n`;
* `cmpA_residual_memLp`: `f_ν ∈ L²(U)` on bounded sets.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

/-- The entry `∂_j 𝐕_k` is bounded by the operator norm of the Jacobian. -/
theorem cmpA_abs_fderiv_le {V : Vec d → Vec d} (hV : ContDiff ℝ 1 V) {K : ℝ}
    (hK : ∀ x, OpNormLe (jacobianMat V x) K) (y : Vec d) (j k : Fin d) :
    |fderiv ℝ V y (basisVec j) k| ≤ K := by
  have hd : DifferentiableAt ℝ V y := (hV.differentiable one_ne_zero) y
  have he : fderiv ℝ V y (basisVec j) k = jacobianMat V y k j := by
    have h : fderiv ℝ (fun w => V w k) y =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).comp (fderiv ℝ V y) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).hasFDerivAt.comp y
        hd.hasFDerivAt).fderiv
    simp only [jacobianMat, Matrix.of_apply, h]
    rfl
  have hcol : matVecMul (jacobianMat V y) (basisVec j) k = jacobianMat V y k j := by
    change ∑ i, jacobianMat V y k i * (basisVec j : Vec d) i = _
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij => by
      simp [basisVec, Pi.single_eq_of_ne hij]]
    simp [basisVec]
  rw [he, ← hcol]
  refine (abs_apply_le_vecEuclideanNorm _ k).trans ((hK y (basisVec j)).trans_eq ?_)
  rw [vecEuclideanNorm_basisVec, mul_one]

private theorem cmpA_matVecMul_smul_one (σ : ℝ) (ξ : Vec d) :
    matVecMul (σ • (1 : Mat d)) ξ = σ • ξ := by
  change (σ • (1 : Mat d)).mulVec ξ = σ • ξ
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **The data of a test pair.** `U = B_{6S}(z₀)`, `CF` any upper bound of the constant of the
pair. -/
theorem cmpA_testPair_data {p : ConstructionParams d} {st : State d} {σ S C : ℝ}
    {z0 : Fin d → ℤ} (hS : 0 < S) (tp : TestPair p st σ S C z0) {CF : ℝ} (hCF : C ≤ CF) :
    let U := eBall (latticePoint z0) (6 * S)
    (∀ y ∈ U, vecEuclideanNorm (tp.F y) ≤ CF * S ^ (1 - (d : ℝ))) ∧
    (∀ y ∈ U, ∀ y' ∈ U, vecEuclideanNorm (tp.F y - tp.F y') ≤
      CF * S ^ (1 / 2 - (d : ℝ)) * Real.sqrt (vecEuclideanNorm (y - y'))) ∧
    (∀ y j k, |fderiv ℝ tp.V y (basisVec j) k| ≤ CF * S ^ (-(d : ℝ))) ∧
    (∃ Ψbar : H10Function U,
      ∀ᵐ y ∂volume.restrict U, tp.F y = tp.V y + Ψbar.toH1Function.grad y) ∧
    (∀ ψ : H10Function U, IntegrableOn (fun x => vecDot (σ • tp.F x) (ψ.toH1Function.grad x)) U ∧
      ∫ x in U, vecDot (σ • tp.F x) (ψ.toH1Function.grad x) =
        ∫ x in U, tp.a x * ψ.toH1Function.toFun x) := by
  intro U
  obtain ⟨K1, K2, K3, hK1, hK2, hK3, hF, hH, hJ, hsum⟩ := tp.bound
  have hsh : 0 ≤ S ^ (1 / 2 : ℝ) := Real.rpow_nonneg hS.le _
  have hmono : C * S ^ (1 - (d : ℝ)) ≤ CF * S ^ (1 - (d : ℝ)) :=
    mul_le_mul_of_nonneg_right hCF (Real.rpow_nonneg hS.le _)
  have h2 := mul_nonneg hsh hK2
  have h3 := mul_nonneg hS.le hK3
  have hb1 : K1 ≤ CF * S ^ (1 - (d : ℝ)) := by linarith only [hsum, h2, h3, hmono]
  have hb2 : K2 ≤ CF * S ^ (1 / 2 - (d : ℝ)) := by
    have h : S ^ (1 / 2 : ℝ) * K2 ≤ S ^ (1 / 2 : ℝ) * (CF * S ^ (1 / 2 - (d : ℝ))) := by
      have e : S ^ (1 / 2 : ℝ) * (CF * S ^ (1 / 2 - (d : ℝ))) = CF * S ^ (1 - (d : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add hS]
        congr 2
        ring
      rw [e]
      linarith only [hsum, hK1, h3, hmono]
    exact le_of_mul_le_mul_left h (Real.rpow_pos_of_pos hS _)
  have hb3 : K3 ≤ CF * S ^ (-(d : ℝ)) := by
    have h : S * K3 ≤ S * (CF * S ^ (-(d : ℝ))) := by
      have e : S * (CF * S ^ (-(d : ℝ))) = CF * S ^ (1 - (d : ℝ)) := by
        rw [show 1 - (d : ℝ) = 1 + -(d : ℝ) by ring, Real.rpow_add hS, Real.rpow_one]
        ring
      rw [e]
      linarith only [hsum, hK1, h2, hmono]
    exact le_of_mul_le_mul_left h hS
  have hsol := tp.psiBar_solves
  obtain ⟨-, -, -, -, -, -, hw, htest⟩ := hsol
  have hw' : IsW10pIn 2 U tp.psiBar tp.dpsiBar := by
    simpa only [sub_zero] using hw
  obtain ⟨Ψbar, hΨ1, hΨ2⟩ := Foundations.PatchB.exists_h10_of_isW10pIn hw'
  have hFg : ∀ᵐ y ∂volume.restrict U, tp.F y = tp.V y + Ψbar.toH1Function.grad y := by
    filter_upwards [tp.F_eq, hΨ2] with y h1 h2
    rw [h1, h2]
  refine ⟨fun y hy => (hF y hy).trans hb1, fun y hy y' hy' => ?_, fun y j k => ?_,
    ⟨Ψbar, hFg⟩, fun ψ => ?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact (hH y' hy' y hy).trans (mul_le_mul_of_nonneg_right hb2
      (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _))
  · exact (cmpA_abs_fderiv_le tp.V_contDiff hJ y j k).trans hb3
  · obtain ⟨hI, -, hE⟩ := htest ψ
    have e : (fun x => vecDot (matVecMul (σ • (1 : Mat d)) (tp.dpsiBar x) + σ • tp.V x)
          (ψ.toH1Function.grad x)) =ᵐ[volume.restrict U]
        fun x => vecDot (σ • tp.F x) (ψ.toH1Function.grad x) := by
      filter_upwards [tp.F_eq] with x hx
      rw [cmpA_matVecMul_smul_one, hx, smul_add, add_comm]
    exact ⟨hI.congr e, (integral_congr_ae e).symm.trans hE⟩

/-- The residual `f_ν` vanishes a.e. on the mask and on the holes (Section 11). -/
theorem cmpA_residual_zero {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ}
    {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    (hdat : IsUpdateData p kit dat n σ Pm st ω) {ν : ℕ} (hν : ν < nSub d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Pm ∨ x ∈ holeUnion p st → dat.f ν x = 0 := by
  classical
  have key : ∀ F : Vec d → Vec d, dat.f ν =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ F →
      ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Pm ∨ x ∈ holeUnion p st → dat.f ν x = 0 := by
    intro F h
    filter_upwards [h] with x hx hxD
    rw [hx, vecIndicator, ite_eq_right]
    exact fun hc => hc hxD
  cases ν with
  | zero => exact key _ hdat.1
  | succ μ => exact key _ (hdat.2.2.2.2.1 μ (Nat.lt_of_succ_lt hν)).2.2.2.2

/-- `f_ν ∈ L²(U)` on a bounded set. -/
theorem cmpA_residual_memLp (hd : 1 ≤ d) {p : ConstructionParams d} {kit : Kit d}
    {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    (hdat : IsUpdateData p kit dat n σ Pm st ω) {ν : ℕ} (hν : ν ≤ nSub d) {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) : VecMemLp 2 U (dat.f ν) := by
  have hc : IsCompact (closure U) := hU.isCompact_closure
  have hfin : IsFiniteMeasure (volume.restrict (closure U)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  have h2 : (2 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  exact fun i => ((hdat.2.1 ν hν _ hc i).mono_exponent h2).mono_measure
    (Measure.restrict_mono_set _ subset_closure)

end IsotropicDrift.UpdateCompareA
