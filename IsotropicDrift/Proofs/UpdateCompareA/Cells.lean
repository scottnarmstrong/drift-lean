/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Proofs.UpdateStage3.MaskedCell
import PDEFoundation.Sobolev.H1.Smooth

/-!
# The cells of `𝒮'` (Section 11)

On a clean cell `u_{W,p_W}` is the cell solution; on a cell with `2W ⊆ 𝒫_n^-` the print puts
`u_{W,p} = p·y` and `𝐪̂_{W,p} = σ_n p`.  `cmpAu`, `cmpADu` and `cmpAq` are these two cases
(the function, its gradient and the flux), for the slopes `p = p_W`, from an arbitrary family
`u, Du` of functions on the clean cells.  `cmpA_cell_facts` turns the facts about the clean cells
into the facts about all cells of `𝒮'` that Stages 2 and 3 use: the masked cells are explicit,
with the energy constant `(3/2)^{d/2}`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

open scoped Classical in
/-- `u_{W,p_W}`: `p_W·y` on a cell with `2W ⊆ 𝒫_n^-`, the given function otherwise. -/
noncomputable def cmpAu (p : ConstructionParams d) (n : ℕ) (z : Fin d → ℤ) (Pm : Set (Vec d))
    (F : Vec d → Vec d) (u : (Fin d → ℤ) → Vec d → ℝ) (k : Fin d → ℤ) : Vec d → ℝ :=
  if cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm then
    vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))
  else u k

open scoped Classical in
/-- `∇u_{W,p_W}`: the constant `p_W` on a cell with `2W ⊆ 𝒫_n^-`. -/
noncomputable def cmpADu (p : ConstructionParams d) (n : ℕ) (z : Fin d → ℤ) (Pm : Set (Vec d))
    (F : Vec d → Vec d) (Du : (Fin d → ℤ) → Vec d → Vec d) (k : Fin d → ℤ) : Vec d → Vec d :=
  if cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm then
    fun _ => cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)
  else Du k

open scoped Classical in
/-- The flux `𝐪_{W,p_W}`: `σ p_W` on a cell with `2W ⊆ 𝒫_n^-`, `a_n ∇u_W` otherwise. -/
noncomputable def cmpAq (p : ConstructionParams d) (n : ℕ) (z : Fin d → ℤ) (Pm : Set (Vec d))
    (F : Vec d → Vec d) (Du : (Fin d → ℤ) → Vec d → Vec d) (σ : ℝ) (st : State d)
    (ω : Realization d) (k : Fin d → ℤ) : Vec d → Vec d :=
  if cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm then
    fun _ => σ • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)
  else fun x => matVecMul (st.coeff ω x) (Du k x)

variable {p : ConstructionParams d} {n ν : ℕ} {z z0 : Fin d → ℤ} {Pm : Set (Vec d)}
  {F : Vec d → Vec d} {u : (Fin d → ℤ) → Vec d → ℝ} {Du : (Fin d → ℤ) → Vec d → Vec d}
  {σ : ℝ} {st : State d} {ω : Realization d} {k : Fin d → ℤ}

theorem cmpAu_masked (h : cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm) :
    cmpAu p n z Pm F u k =
      vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) := by
  simp only [cmpAu, h, ite_true]

theorem cmpAu_clean (h : ¬ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm) :
    cmpAu p n z Pm F u k = u k := by
  simp only [cmpAu, h, ite_false]

theorem cmpADu_masked (h : cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm) :
    cmpADu p n z Pm F Du k =
      fun _ => cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k) := by
  simp only [cmpADu, h, ite_true]

theorem cmpADu_clean (h : ¬ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm) :
    cmpADu p n z Pm F Du k = Du k := by
  simp only [cmpADu, h, ite_false]

theorem cmpAq_masked (h : cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm) :
    cmpAq p n z Pm F Du σ st ω k =
      fun _ => σ • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k) := by
  simp only [cmpAq, h, ite_true]

theorem cmpAq_clean (h : ¬ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm) :
    cmpAq p n z Pm F Du σ st ω k = fun x => matVecMul (st.coeff ω x) (Du k x) := by
  simp only [cmpAq, h, ite_false]

/-- A clean cell is not masked (cells are nonempty). -/
theorem cmpA_not_subset_of_disjoint {xW : Vec d} {H : ℝ} (hH : 0 < H)
    (h : Disjoint (cube xW (2 * H)) Pm) : ¬ cube xW (2 * H) ⊆ Pm := by
  intro hs
  have hc : xW ∈ cube xW (2 * H) :=
    mem_univ_pi.mpr fun i => ⟨by linarith only [hH], by linarith only [hH]⟩
  exact disjoint_left.mp h hc (hs hc)

/-- A cell of `𝒮'` which is not masked is clean. -/
theorem cmpA_clean_of_not_masked (hk : k ∈ cmpCells p n ν z z0 Pm)
    (h : ¬ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm) :
    Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm :=
  hk.2.resolve_right h

/-- `a_n^Z ∇u_W = 𝐪_W` on `2W`, for a cell of `𝒮'`. -/
theorem cmpA_flux_eq (hk : k ∈ cmpCells p n ν z z0 Pm) :
    ∀ x ∈ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
      matVecMul (trialCoeff σ Pm st ω x) (cmpADu p n z Pm F Du k x) =
        cmpAq p n z Pm F Du σ st ω k x := by
  intro x hx
  by_cases h : cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm
  · rw [cmpADu_masked h, cmpAq_masked h]
    have hP : x ∈ Pm := h hx
    have e : trialCoeff σ Pm st ω x = σ • (1 : Mat d) := by
      simp only [trialCoeff, hP, ite_true]
    rw [e]
    change (σ • (1 : Mat d)).mulVec _ = _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  · rw [cmpADu_clean h, cmpAq_clean h]
    have hP : x ∉ Pm := fun hP =>
      disjoint_left.mp (cmpA_clean_of_not_masked hk h) hx hP
    have e : trialCoeff σ Pm st ω x = st.coeff ω x := by
      simp only [trialCoeff, hP, ite_false]
    rw [e]

/-- The `L²` norm of a constant field cut to a set, on a cube. -/
private theorem cmpA_const_energy (xW q : Vec d) {H : ℝ} (hH : 0 < H) {E : Set (Vec d)}
    (hE : MeasurableSet E) {CE : ℝ} (hCE : Real.sqrt ((3 / 2 : ℝ) ^ d) ≤ CE) :
    vecLpNorm 2 (cube xW (3 / 2 * H)) (vecIndicator E fun _ => q) ≤
      ENNReal.ofReal (CE * vecEuclideanNorm q * Real.sqrt (H ^ d)) := by
  have hR : 0 < 3 / 2 * H := by positivity
  have h1 : vecLpNorm 2 (cube xW (3 / 2 * H)) (vecIndicator E fun _ => q) ≤
      eLpNorm (fun _ : Vec d => vecEuclideanNorm q) 2 (volume.restrict (cube xW (3 / 2 * H))) := by
    have hm : Measurable fun x => vecEuclideanNorm (vecIndicator E (fun _ => q) x) := by
      have e : (fun x => vecEuclideanNorm (vecIndicator E (fun _ => q) x)) =
          E.indicator fun _ => vecEuclideanNorm q := by
        funext x
        unfold vecIndicator
        by_cases hx : x ∈ E
        · rw [ite_eq_left hx, indicator_of_mem hx]
        · rw [ite_eq_right hx, indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      rw [e]
      exact measurable_const.indicator hE
    refine eLpNorm_mono_real hm.aestronglyMeasurable fun x => ?_
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    unfold vecIndicator
    split_ifs
    · exact le_rfl
    · rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact vecEuclideanNorm_nonneg _
  refine h1.trans ?_
  have hv : volume (cube xW (3 / 2 * H)) = ENNReal.ofReal ((3 / 2 * H) ^ d) :=
    Foundations.PoincareForms.volume_cube xW hR
  have hne : volume.restrict (cube xW (3 / 2 * H)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, hv, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos hR d
  rw [eLpNorm_const _ two_ne_zero hne, Measure.restrict_apply_univ, hv,
    Real.enorm_of_nonneg (vecEuclideanNorm_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (vecEuclideanNorm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ((3 / 2 * H) ^ d) ^ (1 / (2 : ℝ≥0∞).toReal) =
      Real.sqrt ((3 / 2 : ℝ) ^ d) * Real.sqrt (H ^ d) := by
    rw [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, mul_pow,
      Real.sqrt_mul (by positivity)]
  rw [e]
  have h2 := mul_le_mul_of_nonneg_right hCE
    (mul_nonneg (vecEuclideanNorm_nonneg q) (Real.sqrt_nonneg (H ^ d)))
  calc vecEuclideanNorm q * (Real.sqrt ((3 / 2 : ℝ) ^ d) * Real.sqrt (H ^ d))
      = Real.sqrt ((3 / 2 : ℝ) ^ d) * (vecEuclideanNorm q * Real.sqrt (H ^ d)) := by ring
    _ ≤ CE * (vecEuclideanNorm q * Real.sqrt (H ^ d)) := h2
    _ = _ := by ring

/-- `p·y` is in `H¹` of a cube with gradient `p`. -/
private theorem cmpA_affine_h1 (xW q : Vec d) (H : ℝ) :
    MemLp (vecDot q) 2 (volume.restrict (cube xW (2 * H))) ∧
      VecMemLp 2 (cube xW (2 * H)) (fun _ => q) ∧
      HasWeakGradientOn (cube xW (2 * H)) (vecDot q) (fun _ => q) := by
  have hQ := Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW (2 * H)
  have hfin : IsFiniteMeasure (volume.restrict (cube xW (2 * H))) := hQ.isFiniteMeasure_volumeOn
  have hf : ContDiff ℝ 1 (vecDot q : Vec d → ℝ) := by
    unfold vecDot
    exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)
  let w := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ hf
  have hwf : w.toFun = vecDot q := rfl
  have hwg : w.grad = fun _ => q := by
    funext x j
    change fderiv ℝ (vecDot q) x (basisVec j) = q j
    have hlin : (vecDot q : Vec d → ℝ) =
        fun y => ∑ i, q i * (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) y :=
      rfl
    have hder : HasFDerivAt (vecDot q : Vec d → ℝ)
        (∑ i, q i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := by
      rw [hlin]
      exact HasFDerivAt.fun_sum fun i _ => (ContinuousLinearMap.hasFDerivAt _).const_mul (q i)
    rw [hder.fderiv, _root_.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      fun i _ hij => by simp [basisVec, Pi.single_eq_of_ne hij]]
    simp [basisVec]
  refine ⟨hwf ▸ w.memL2, ?_, ?_⟩
  · have h : VecMemLp 2 (cube xW (2 * H)) w.grad := fun i => w.gradMemL2 i
    rwa [hwg] at h
  · have h := w.hasWeakGradient
    rwa [hwf, hwg] at h

/-- **The facts about the cells of `𝒮'`** (Section 11, in the form of Stage 2): from the facts
about the clean cells, with the energy constant `CE ≥ (3/2)^{d/2}`. -/
theorem cmpA_cell_facts (hH : 0 < p.rShifted (n + 1)) {CE κ' : ℝ}
    (hCE : Real.sqrt ((3 / 2 : ℝ) ^ d) ≤ CE)
    (hclean : ∀ k ∈ cmpCells p n ν z z0 Pm,
      Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
        (MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))) ∧
          VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (Du k) ∧
          HasWeakGradientOn (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (u k) (Du k)) ∧
        (∀ ψ : H10Function (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
          ∫ y in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
            vecDot (matVecMul (trialCoeff σ Pm st ω y) (Du k y)) (ψ.toH1Function.grad y) = 0) ∧
        vecLpNorm 2 (cube (cellCenter p n z k) (3 / 2 * p.rShifted (n + 1)))
            (vecIndicator (Vext p st.labels) (Du k)) ≤
          ENNReal.ofReal (CE * vecEuclideanNorm
              (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) *
            Real.sqrt (p.rShifted (n + 1) ^ d)) ∧
        avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))
            (fun x => |u k x -
              vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) x|) ≤
          ENNReal.ofReal (κ' * p.rShifted (n + 1) *
            vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)))) :
    (∀ k ∈ cmpCells p n ν z z0 Pm,
      MemLp (cmpAu p n z Pm F u k) 2
          (volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))) ∧
        VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))
          (cmpADu p n z Pm F Du k) ∧
        HasWeakGradientOn (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))
          (cmpAu p n z Pm F u k) (cmpADu p n z Pm F Du k)) ∧
    (∀ k ∈ cmpCells p n ν z z0 Pm,
      ∀ ψ : H10Function (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
        ∫ y in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
          vecDot (matVecMul (trialCoeff σ Pm st ω y) (cmpADu p n z Pm F Du k y))
            (ψ.toH1Function.grad y) = 0) ∧
    (∀ k ∈ cmpCells p n ν z z0 Pm,
      vecLpNorm 2 (cube (cellCenter p n z k) (3 / 2 * p.rShifted (n + 1)))
          (vecIndicator (Vext p st.labels) (cmpADu p n z Pm F Du k)) ≤
        ENNReal.ofReal (CE * vecEuclideanNorm
            (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) *
          Real.sqrt (p.rShifted (n + 1) ^ d))) ∧
    (∀ k ∈ cmpCells p n ν z z0 Pm,
      avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))
          (fun x => |cmpAu p n z Pm F u k x -
            vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) x|) ≤
        ENNReal.ofReal (κ' * p.rShifted (n + 1) *
          vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)))) := by
  refine ⟨fun k hk => ?_, fun k hk ψ => ?_, fun k hk => ?_, fun k hk => ?_⟩
  all_goals
    by_cases h : cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm
  · rw [cmpAu_masked h, cmpADu_masked h]
    exact cmpA_affine_h1 _ _ _
  · rw [cmpAu_clean h, cmpADu_clean h]
    exact (hclean k hk (cmpA_clean_of_not_masked hk h)).1
  · have e : ∫ y in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
          vecDot (matVecMul (trialCoeff σ Pm st ω y) (cmpADu p n z Pm F Du k y))
            (ψ.toH1Function.grad y) =
        ∫ y in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
          vecDot (σ • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))
            (ψ.toH1Function.grad y) := by
      refine setIntegral_congr_fun
        (Foundations.PoincareForms.isOpen_cube _ _).measurableSet fun y hy => ?_
      simp only [cmpA_flux_eq hk y hy, cmpAq_masked h]
    rw [e]
    exact UpdateStage3.stage3_const_solenoidal _ _ ψ
  · rw [cmpADu_clean h]
    exact (hclean k hk (cmpA_clean_of_not_masked hk h)).2.1 ψ
  · rw [cmpADu_masked h]
    exact cmpA_const_energy _ _ hH (E := Vext p st.labels)
      isClosed_closure.isOpen_compl.measurableSet hCE
  · rw [cmpADu_clean h]
    exact (hclean k hk (cmpA_clean_of_not_masked hk h)).2.2.1
  · rw [cmpAu_masked h]
    have e : (fun x => |vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) x -
        vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) x|) = fun _ => 0 := by
      funext x
      rw [sub_self, abs_zero]
    have h0 : avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))
        (fun _ => (0 : ℝ)) = 0 := by
      unfold avgLpNorm
      exact eLpNorm_fun_zero
    rw [e, h0]
    exact zero_le
  · rw [cmpAu_clean h]
    exact (hclean k hk (cmpA_clean_of_not_masked hk h)).2.2.2

end IsotropicDrift.UpdateCompareA
