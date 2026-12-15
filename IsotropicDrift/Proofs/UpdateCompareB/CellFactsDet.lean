/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateD.CellFacts
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Proofs.UpdateStage2.FrozenField
import IsotropicDrift.Foundations.ConstitutiveCore.AffineReflection
import IsotropicDrift.Foundations.CoarseGrained.Inversion
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The four facts of a cell of `𝒮'` (Section 11)

For the cells `k ∈ cmpCells` (`inSelector`, and clean, `2W ∩ 𝒫_n^- = ∅`, or `2W ⊆ 𝒫_n^-`) the
hypotheses of `s2b_e_upd_local` on the cell data `(u k, Du k)` with slope `p_W = cmpSlope H F x_W`:

* the `H¹(2W)` regularity of `u k`;
* `∫_{2W} A ∇u_k · ∇ψ = 0` for `ψ ∈ H¹₀(2W)`, `A = a_n^Z` the trial coefficient;
* `e.upd.energy`: `‖1_{V_ext} ∇u_k‖_{L²(3W/2)} ≤ C_E |p_W| |W|^{1/2}`;
* `e.upd.H`: `‖u_k - p_W·x‖_{L̲²(7W/4)} ≤ κ H |p_W|`, `κ = r_n^{-0.22τ}`.

On a clean cell `(u k, Du k)` is the cell solution for the slope `p_W` (`IsCellSolutionFor`), on which
the trial coefficient equals `a_n`; on a cell inside `𝒫_n^-` it is the affine function `p_W · y`, with
`A = σ_n Id`, and `κ = 0`.  The energy constant is at least `(3/2)^{d/2}` for the affine cells.
This is the deterministic form: the energy bound and the clean-cell estimate are hypotheses
(`cmpb_cell_facts`, in `CellFacts.lean`, produces them from the library theorems).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateCompareB

variable {d : ℕ}

/-- The constant vector field has vanishing pairing with the gradient of an `H¹₀(Q)` function. -/
theorem cmpb_const_pairing_h10 {Q : Set (Vec d)} (hQ : Bornology.IsBounded Q) (e : Vec d)
    (φ : H10Function Q) : ∫ x in Q, vecDot e (φ.toH1Function.grad x) = 0 := by
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  simp only [vecDot]
  rw [integral_finsetSum _ (fun i _ => ((φ.gradMemL2 i).integrable (by norm_num)).const_mul _)]
  simp only [integral_const_mul, Foundations.setIntegral_grad_h10_eq_zero hQ φ,
    mul_zero, Finset.sum_const_zero]

variable {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {st : State d} {ω : Realization d}
  {σ : ℝ} {Pm : Set (Vec d)} {xW pp : Vec d}

/-- On a clean cell the trial coefficient is `a_n`. -/
theorem cmpb_trialCoeff_of_mem_compl {y : Vec d} (hy : y ∉ Pm) :
    trialCoeff σ Pm st ω y = st.coeff ω y := by
  simp [trialCoeff, hy]

/-- On the mask the trial coefficient is `σ_n Id`. -/
theorem cmpb_trialCoeff_of_mem {y : Vec d} (hy : y ∈ Pm) :
    trialCoeff σ Pm st ω y = σ • (1 : Mat d) := by
  simp [trialCoeff, hy]

/-- A clean cell: the cell solution solves the equation with the trial coefficient. -/
theorem cmpb_solenoidal_clean {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hclean : Disjoint (cube xW (2 * p.rShifted (n + 1))) Pm)
    (hsol : UpdateCells.IsCellSolutionFor p kit n st ω xW pp u Du)
    (ψ : H10Function (cube xW (2 * p.rShifted (n + 1)))) :
    ∫ y in cube xW (2 * p.rShifted (n + 1)),
      vecDot (matVecMul (trialCoeff σ Pm st ω y) (Du y)) (ψ.toH1Function.grad y) = 0 := by
  obtain ⟨DG, h⟩ := hsol
  have h1 := (h.2.2.2.2.2.2.2 ψ).2.2
  simp only [add_zero, zero_mul, integral_zero] at h1
  refine Eq.trans (setIntegral_congr_fun
    (Foundations.PoincareForms.isOpen_cube _ _).measurableSet fun y hy => ?_) h1
  rw [cmpb_trialCoeff_of_mem_compl (Set.disjoint_left.mp hclean hy)]

/-- A cell inside the mask: the constant gradient has zero flux against `H¹₀`. -/
theorem cmpb_solenoidal_masked (hmask : cube xW (2 * p.rShifted (n + 1)) ⊆ Pm)
    (ψ : H10Function (cube xW (2 * p.rShifted (n + 1)))) :
    ∫ y in cube xW (2 * p.rShifted (n + 1)),
      vecDot (matVecMul (trialCoeff σ Pm st ω y) pp) (ψ.toH1Function.grad y) = 0 := by
  have hb := (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
    (2 * p.rShifted (n + 1))).isBoundedDomain.isBounded
  have h1 : ∫ y in cube xW (2 * p.rShifted (n + 1)),
      vecDot (matVecMul (trialCoeff σ Pm st ω y) pp) (ψ.toH1Function.grad y) =
      ∫ y in cube xW (2 * p.rShifted (n + 1)), σ * vecDot pp (ψ.toH1Function.grad y) := by
    refine setIntegral_congr_fun (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
      fun y hy => ?_
    rw [cmpb_trialCoeff_of_mem (hmask hy)]
    have e : matVecMul (σ • (1 : Mat d)) pp = σ • pp := by
      funext i
      simp [matVecMul, Matrix.one_apply]
    rw [e]
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, integral_const_mul, cmpb_const_pairing_h10 hb pp ψ, mul_zero]

/-- A cell inside the mask: `p · y` is in `H¹(2W)` with the constant gradient `p`. -/
theorem cmpb_regular_masked (pp : Vec d) :
    MemLp (vecDot pp) 2 (volume.restrict (cube xW (2 * p.rShifted (n + 1)))) ∧
      VecMemLp 2 (cube xW (2 * p.rShifted (n + 1))) (fun _ => pp) ∧
      HasWeakGradientOn (cube xW (2 * p.rShifted (n + 1))) (vecDot pp) (fun _ => pp) := by
  have hUo : IsOpen (cube xW (2 * p.rShifted (n + 1))) := Foundations.PoincareForms.isOpen_cube _ _
  have hUb := (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
    (2 * p.rShifted (n + 1))).isBoundedDomain.isBounded
  obtain ⟨w, hw1, hw2⟩ := Foundations.ConstitutiveCore.exists_h1_linear_datum hUo hUb pp
  refine ⟨hw1 ▸ w.memL2, fun i => ?_, hw1 ▸ hw2 ▸ w.hasWeakGradient⟩
  have := w.gradMemL2 i
  rw [hw2] at this
  exact this

/-- The energy of a cell inside the mask: `‖1_{V_ext} p‖_{L²(3W/2)} ≤ (3/2)^{d/2} |p| |W|^{1/2}`. -/
theorem cmpb_energy_masked {CE : ℝ} (hCE : Real.sqrt ((3 / 2 : ℝ) ^ d) ≤ CE)
    (hH : 0 < p.rShifted (n + 1)) {V : Set (Vec d)} (hV : MeasurableSet V) (pp : Vec d) :
    vecLpNorm 2 (cube xW (3 / 2 * p.rShifted (n + 1))) (vecIndicator V (fun _ => pp)) ≤
      ENNReal.ofReal (CE * vecEuclideanNorm pp * Real.sqrt (p.rShifted (n + 1) ^ d)) := by
  set H := p.rShifted (n + 1) with hHdef
  have hR : 0 < 3 / 2 * H := by positivity
  unfold vecLpNorm
  have h0 : vecEuclideanNorm (0 : Vec d) = 0 := by simp [vecEuclideanNorm, vecNormSq, vecDot]
  have hf : (fun x => vecEuclideanNorm (vecIndicator V (fun _ => pp) x)) =
      V.indicator (fun _ => vecEuclideanNorm pp) := by
    funext x
    by_cases hx : x ∈ V
    · simp [vecIndicator, hx]
    · simp [vecIndicator, hx, h0]
  rw [hf]
  refine (eLpNorm_le_of_ae_bound (C := vecEuclideanNorm pp)
    (aestronglyMeasurable_const.indicator hV) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => vecEuclideanNorm_nonneg _) _)]
    exact Set.indicator_le_self' (fun _ _ => vecEuclideanNorm_nonneg _) x
  rw [Measure.restrict_apply_univ, DriftLimit.volume_cube, ← ENNReal.ofReal_pow hR.le,
    ENNReal.toReal_ofNat, show ((2 : ℝ))⁻¹ = (1 / 2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (3 / 2 * H) ^ d = (3 / 2 : ℝ) ^ d * H ^ d := mul_pow _ _ _
  rw [e, Real.sqrt_mul (by positivity)]
  have h2 : Real.sqrt (H ^ d) * Real.sqrt ((3 / 2 : ℝ) ^ d) ≤ Real.sqrt (H ^ d) * CE :=
    mul_le_mul_of_nonneg_left hCE (Real.sqrt_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 (vecEuclideanNorm_nonneg pp)
  nlinarith only [h3]

/-- **The four cell facts, deterministic form** (Section 11).  `CE` is the constant of
`e.upd.energy`, with `(3/2)^{d/2} ≤ CE`; `hEn` is the energy bound at the parameters
(`UpdateD.CellEnergyAt`), `hclose` the closeness `|a_n - Id| ≤ 2 c_eff` off `B_{1.60}[ℋ_n]` on `U`,
`hclean` the clean-cell estimate `e.upd.H` and `hu` the description of the cell data. -/
theorem cmpb_cell_facts_det {CE : ℝ} (hCE : Real.sqrt ((3 / 2 : ℝ) ^ d) ≤ CE)
    (hEn : UpdateD.CellEnergyAt p kit CE)
    (hadm : IsAdmissibleHierarchy p.S n st.labels) (hω : InRealizationSpace p.Lam ω)
    (hrep : st.fields.IsRepresentative) (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    {ν : ℕ} {z z0 : Fin d → ℤ} {F : Vec d → Vec d}
    {u : (Fin d → ℤ) → Vec d → ℝ} {Du : (Fin d → ℤ) → Vec d → Vec d}
    (hclose : ∀ᵐ x ∂volume.restrict
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) \ ballUnion 1.60 st.labels),
      OpNormLe (st.coeff ω x - 1) (2 * p.K.cEff))
    (hclean : ∀ k ∈ cmpCells p n ν z z0 Pm,
      Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
      ∀ (pp : Vec d) (u' : Vec d → ℝ) (Du' : Vec d → Vec d),
        UpdateCells.IsCellSolutionFor p kit n st ω (cellCenter p n z k) pp u' Du' →
        avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))
            (fun x => |u' x - vecDot pp x|) ≤
          ENNReal.ofReal (p.S.r n ^ (-(0.22 * p.K.tau p.α)) * p.rShifted (n + 1) *
            vecEuclideanNorm pp))
    (hu : ∀ k ∈ cmpCells p n ν z z0 Pm,
      (Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
        UpdateCells.IsCellSolutionFor p kit n st ω (cellCenter p n z k)
          (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) (u k) (Du k)) ∧
      (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm →
        u k = vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ∧
        Du k = fun _ => cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))) :
    (∀ k ∈ cmpCells p n ν z z0 Pm,
      MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))) ∧
      VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (Du k) ∧
      HasWeakGradientOn (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (u k) (Du k)) ∧
    (∀ k ∈ cmpCells p n ν z z0 Pm,
      ∀ ψ : H10Function (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
        ∫ y in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
          vecDot (matVecMul (trialCoeff σ Pm st ω y) (Du k y)) (ψ.toH1Function.grad y) = 0) ∧
    (∀ k ∈ cmpCells p n ν z z0 Pm,
      vecLpNorm 2 (cube (cellCenter p n z k) (3 / 2 * p.rShifted (n + 1)))
          (vecIndicator (Vext p st.labels) (Du k)) ≤
        ENNReal.ofReal (CE * vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) *
          Real.sqrt (p.rShifted (n + 1) ^ d))) ∧
    (∀ k ∈ cmpCells p n ν z z0 Pm,
      avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))
          (fun x => |u k x - vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) x|) ≤
        ENNReal.ofReal (p.S.r n ^ (-(0.22 * p.K.tau p.α)) * p.rShifted (n + 1) *
          vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)))) := by
  have hH : 0 < p.rShifted (n + 1) := by
    unfold ConstructionParams.rShifted
    positivity
  have hVm : MeasurableSet (Vext p st.labels) := isClosed_closure.measurableSet.compl
  have hcell : ∀ k ∈ cmpCells p n ν z z0 Pm,
      Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm ∨
        cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm := fun k hk => hk.2
  refine ⟨fun k hk => ?_, fun k hk ψ => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rcases hcell k hk with hc | hm
    · obtain ⟨DG, h⟩ := (hu k hk).1 hc
      exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    · obtain ⟨h1, h2⟩ := (hu k hk).2 hm
      rw [h1, h2]
      exact cmpb_regular_masked _
  · rcases hcell k hk with hc | hm
    · exact cmpb_solenoidal_clean hc ((hu k hk).1 hc) ψ
    · obtain ⟨-, h2⟩ := (hu k hk).2 hm
      rw [h2]
      exact cmpb_solenoidal_masked hm ψ
  · rcases hcell k hk with hc | hm
    · have hcl : ∀ᵐ x ∂volume.restrict
          (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) \ ballUnion 1.60 st.labels),
          OpNormLe (st.coeff ω x - 1) (2 * p.K.cEff) :=
        ae_mono (Measure.restrict_mono (Set.sdiff_subset_sdiff_left
          (UpdateStage2.cube_cmpCells_subset p n ν z z0 Pm hk)) le_rfl) hclose
      exact hEn n st ω (cellCenter p n z k) hadm hω hrep hρ hskew hcl _ _ _ ((hu k hk).1 hc)
    · obtain ⟨-, h2⟩ := (hu k hk).2 hm
      rw [h2]
      exact cmpb_energy_masked hCE hH hVm _
  · rcases hcell k hk with hc | hm
    · exact hclean k hk hc _ _ _ ((hu k hk).1 hc)
    · obtain ⟨h1, -⟩ := (hu k hk).2 hm
      rw [h1]
      simp only [sub_self, abs_zero]
      have : avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1))) (fun _ : Vec d => (0 : ℝ)) = 0 := by
        unfold avgLpNorm
        simp
      rw [this]
      exact zero_le

end IsotropicDrift.UpdateCompareB

end
