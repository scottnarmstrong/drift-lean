/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Frozen.Defs.BallUnion
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
public import IsotropicDrift.Proofs.UpdateCompetitor.Cells
public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
import IsotropicDrift.Proofs.UpdateCompareA.Run
import IsotropicDrift.Proofs.UpdateWeights.FamilyScales
import IsotropicDrift.Proofs.UpdateRecords.Prefix
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.BaseRows

/-!
# `e.upd.compare` in the forms used by its consumers (Section 11)

* `cmpA_centre_window`: the centres `z_c` with `|z_c - z₀| ≤ 2.1 S`, `z₀ ∈ Q_{R_ν + 1.2 S}(z)`,
  satisfy the position hypothesis of `e_upd_compare_of_run` (`B_{6S}(z_c)` lies in
  `z + 54 r_{n+1} □₀` at sup-distance at least `S/2` from its boundary);
* `e_upd_compare_for_overlap`: `e.upd.compare` for every cell-mass vector, every such centre and
  every test pair with `𝐕 = 0`: the form of the hypothesis of
  `UpdateOverlapDual.overlap_dual_bound`;
* `cmpA_compare_smooth`: the rewriting of the cell sum for the test pairs `(0, 𝐕)` of the smooth
  currents, `∑ a_W·Y_W` with `a_W = ⨍_{3W/2}(𝐕 + ∇w)` on `𝒮_{z_c}` and `0` off it.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

/-- **The position of the centres** (Section 11). -/
theorem cmpA_centre_window (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
      ν < nSub d → ∀ z z0 zc : Fin d → ℤ,
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      latticePoint z0 ∈ cube (latticePoint z)
        (workSide p n ν + 1.2 * substepScale p n (ν + 1)) →
      vecEuclideanNorm (latticePoint zc - latticePoint z0) ≤ 2.1 * substepScale p n (ν + 1) →
      ∀ y ∈ eBall (latticePoint zc) (6 * substepScale p n (ν + 1)),
        cube y (substepScale p n (ν + 1)) ⊆ cube (latticePoint z) (54 * p.S.r (n + 1)) := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_substep_scales K hd hα
  refine ⟨M, fun T hT E η Λ n ν hν z z0 zc => ?_⟩
  intro p hz0 hzc y hy w hw
  set S := substepScale p n (ν + 1) with hS
  have hscale := (hM T hT n).2
  have hpos : ∀ j, 0 < substepScale p n j := fun j => by
    unfold substepScale ScaleParameters.r
    positivity
  have hS0 : 0 < S := hpos _
  have hT0 : 0 < p.S.r (n + 1) := by
    unfold ScaleParameters.r
    positivity
  -- `R_ν/2 + 9.2 S ≤ 27 T`
  have hR : workSide p n ν / 2 + 9.2 * S ≤ 27 * p.S.r (n + 1) := by
    have hST : S ≤ p.S.r (n + 1) := substepScale_le_T p n hν
    by_cases h : ν + 1 = nSub d
    · unfold workSide
      rw [ite_eq_left h]
      linarith only [hST, hT0]
    · have hlt : ν + 1 < nSub d := lt_of_le_of_ne hν h
      have hlast : 1000 * substepScale p n (nSub d - 1) ≤ p.S.r (n + 1) := by
        have h1 : 1000 ≤ substepScale p n (nSub d - 1 + 1) / substepScale p n (nSub d - 1) :=
          ((hscale (nSub d - 1)).1)
        rw [le_div_iff₀ (hpos _)] at h1
        exact h1.trans (substepScale_le_T p n (by omega))
      have hmono : S ≤ substepScale p n (nSub d - 1) := by
        have hr : 0 ≤ p.S.r n := by
          unfold ScaleParameters.r
          positivity
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_) hr
        exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
      have hsum : ∑ j ∈ Finset.Ico (ν + 1) (nSub d - 1), substepScale p n (j + 1) ≤
          1.1 * substepScale p n (nSub d - 1) := by
        refine le_trans ?_ ((hscale (nSub d - 1)).2)
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
          fun j _ _ => (hpos (j + 1)).le
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      unfold workSide
      rw [ite_eq_right h]
      linarith only [hsum, hlast, hmono, hT0, hpos (nSub d - 1)]
  -- the triangle inequality in the sup distance
  refine cmp_mem_cube.mpr fun i => ?_
  have h1 := cmp_mem_cube.mp hw i
  have h2 : |y i - latticePoint zc i| < 6 * S :=
    (abs_apply_le_vecEuclideanNorm (y - latticePoint zc) i).trans_lt hy
  have h3 : |latticePoint zc i - latticePoint z0 i| ≤ 2.1 * S :=
    (abs_apply_le_vecEuclideanNorm (latticePoint zc - latticePoint z0) i).trans hzc
  have h4 := cmp_mem_cube.mp hz0 i
  have e : w i - latticePoint z i = (w i - y i) + (y i - latticePoint zc i) +
      (latticePoint zc i - latticePoint z0 i) + (latticePoint z0 i - latticePoint z i) := by ring
  rw [e]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  have h5 := abs_add_le ((w i - y i) + (y i - latticePoint zc i))
    (latticePoint zc i - latticePoint z0 i)
  have h6 := abs_add_le (w i - y i) (y i - latticePoint zc i)
  linarith only [h1, h2, h3, h4, h5, h6, hR]

/-- **The cell sum for the smooth currents** (Section 11): a test pair with `F = 𝐕 + ∇w` a.e. on
`B_{6S}(z_c)` and weights `a_W = ⨍_{3W/2}(𝐕 + ∇w)` on the selector `𝒮_{z_c}`, `0` off it, has
`∑ a_W·Y_W = ∑_{W∈𝒮_{z_c}} p_W·Y_W`. -/
theorem cmpA_compare_smooth {p : ConstructionParams d} {n ν : ℕ} {z zc : Fin d → ℤ}
    (hH : 0 < p.rShifted (n + 1)) {F V Dw : Vec d → Vec d}
    (hF : ∀ᵐ y ∂volume.restrict (eBall (latticePoint zc) (6 * substepScale p n (ν + 1))),
      F y = V y + Dw y)
    {Y a : (Fin d → ℤ) → Vec d}
    (ha : ∀ k, (inSelector p n ν (latticePoint zc) (cellCenter p n z k) →
        a k = ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)), (V y + Dw y)) ∧
      (¬ inSelector p n ν (latticePoint zc) (cellCenter p n z k) → a k = 0))
    [∀ k : Fin d → ℤ, Decidable (inSelector p n ν (latticePoint zc) (cellCenter p n z k))] :
    (∑ᶠ k, vecDot (a k) (Y k)) =
      ∑ᶠ k, (if inSelector p n ν (latticePoint zc) (cellCenter p n z k) then
        vecDot (testPW p n (cellCenter p n z k) F) (Y k) else 0) := by
  refine finsum_congr fun k => ?_
  by_cases h : inSelector p n ν (latticePoint zc) (cellCenter p n z k)
  · rw [ite_eq_left h, (ha k).1 h]
    have hsub : cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ⊆
        eBall (latticePoint zc) (6 * substepScale p n (ν + 1)) := by
      intro x hx
      have hx2 : x ∈ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) :=
        cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp hx i).trans_le (by linarith only [hH])
      have h' := h hx2
      change vecEuclideanNorm (x - latticePoint zc) <
        6 * substepScale p n (ν + 1) - 4 * p.rShifted (n + 1) at h'
      change vecEuclideanNorm (x - latticePoint zc) < 6 * substepScale p n (ν + 1)
      linarith only [h', hH]
    have e : (⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)), (V y + Dw y)) =
        testPW p n (cellCenter p n z k) F := by
      refine average_congr ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hF] with y hy
      rw [hy]
    rw [e]
  · rw [ite_eq_right h, (ha k).2 h]
    simp [vecDot]

/-- **`e.upd.compare` in the form of `overlap_dual_bound`** (Section 11): on `𝒢_{n+1}(z)`, for
every cell-mass vector `Y`, every centre `z_c` within `2.1 S` of a point
`z₀ ∈ Q_{R_ν + 1.2 S}(z)` and every test pair with `𝐕 = 0`, provided the facts (i)–(iii) about
the cells hold for these data (`hfacts`). -/
theorem e_upd_compare_for_overlap (hd : 3 ≤ d) (κ : KitConstants d) (CF CE Cinc : ℝ) :
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => KitSpec κ p kit →
      ∀ (run : Run d) (n : ℕ), IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∀ z : Fin d → ℤ, good p kit run (n + 1) z ω →
      let Pm := (RepairCtx.ofRun p (good p kit run) run ω).mask n
      let st := run.state n ω
      let σ := run.sigma n
      ∀ dat : UpdateData d, IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d,
      let H := p.rShifted (n + 1)
      let S := substepScale p n (ν + 1)
      -- the facts (i)–(iii) about the cells
      (∀ Y : (Fin d → ℤ) → Vec d,
        (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
        ∀ zc : Fin d → ℤ,
        (∃ z₀ : Fin d → ℤ, latticePoint z₀ ∈ cube (latticePoint z)
            (workSide p n ν + 1.2 * S) ∧
          vecEuclideanNorm (latticePoint zc - latticePoint z₀) ≤ 2.1 * S) →
        ∀ tp : TestPair p st σ S CF zc, tp.V = (fun _ => 0) →
        ∃ (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d),
          -- (i)
          (∀ k ∈ cmpCells p n ν z zc Pm,
            Disjoint (cube (cellCenter p n z k) (2 * H)) Pm →
              (MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * H))) ∧
                VecMemLp 2 (cube (cellCenter p n z k) (2 * H)) (Du k) ∧
                HasWeakGradientOn (cube (cellCenter p n z k) (2 * H)) (u k) (Du k)) ∧
              (∀ ψ : H10Function (cube (cellCenter p n z k) (2 * H)),
                ∫ y in cube (cellCenter p n z k) (2 * H),
                  vecDot (matVecMul (trialCoeff σ Pm st ω y) (Du k y))
                    (ψ.toH1Function.grad y) = 0) ∧
              vecLpNorm 2 (cube (cellCenter p n z k) (3 / 2 * H))
                  (vecIndicator (Vext p st.labels) (Du k)) ≤
                ENNReal.ofReal (CE *
                  vecEuclideanNorm (testPW p n (cellCenter p n z k) tp.F) *
                  Real.sqrt (H ^ d)) ∧
              avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * H))
                  (fun x => |u k x - vecDot (testPW p n (cellCenter p n z k) tp.F) x|) ≤
                ENNReal.ofReal (p.S.r n ^ (-(0.22 * p.K.tau p.α)) * H *
                  vecEuclideanNorm (testPW p n (cellCenter p n z k) tp.F)) ∧
              (∀ t : Fin d → H10Function (cube (cellCenter p n z k) (7 / 4 * H)),
                |∫ x in cube (cellCenter p n z k) (7 / 4 * H),
                    vecDot (constitutiveQhat kit st.labels
                        (cube (cellCenter p n z k) (2 * H))
                        (fun x => matVecMul (st.coeff ω x) (Du k x)) (fun _ => 0) x -
                      σ • testPW p n (cellCenter p n z k) tp.F)
                      (fun i => (t i).toH1Function.toFun x) /
                    volume.real (cube (cellCenter p n z k) (7 / 4 * H))| ≤
                  p.S.r n ^ (-(0.22 * p.K.tau p.α)) * H *
                    vecEuclideanNorm (testPW p n (cellCenter p n z k) tp.F) *
                    Real.sqrt (⨍ x in cube (cellCenter p n z k) (7 / 4 * H),
                      ∑ i, vecNormSq ((t i).toH1Function.grad x)))) ∧
          -- (ii)
          Real.sqrt (∫ x in eBall (latticePoint zc) (6 * S), vecNormSq (dat.f ν x)) *
              S ^ (1 - (d : ℝ) / 2) ≤
            Cinc * substepRatio p n ν * substepD p n ν ∧
          -- (iii)
          ∃ Duj : (Fin d → ℤ) → Fin d → Vec d → Vec d, ∀ k ∈ cmpCells p n ν z zc Pm,
            Disjoint (cube (cellCenter p n z k) (2 * H)) Pm →
              (∀ j, VecMemLp 2 (cube (cellCenter p n z k) (2 * H)) (Duj k j)) ∧
              (∀ᵐ x ∂volume.restrict (cube (cellCenter p n z k) (2 * H)),
                Du k x = ∑ j, testPW p n (cellCenter p n z k) tp.F j • Duj k j x) ∧
              ∀ j, Y k j = ∫ x, cmpCellWeight kit.partition H (cellCenter p n z k) x *
                vecDot (Duj k j x) (dat.f ν x)) →
      -- `e.upd.compare`
      ∀ [∀ (zc k : Fin d → ℤ),
        Decidable (inSelector p n ν (latticePoint zc) (cellCenter p n z k))],
      ∀ Y : (Fin d → ℤ) → Vec d,
      (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
      ∀ zc : Fin d → ℤ,
      (∃ z₀ : Fin d → ℤ, latticePoint z₀ ∈ cube (latticePoint z)
          (workSide p n ν + 1.2 * S) ∧
        vecEuclideanNorm (latticePoint zc - latticePoint z₀) ≤ 2.1 * S) →
      ∀ tp : TestPair p st σ S CF zc, tp.V = (fun _ => 0) →
      ∀ (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d),
      IsDirichletSolution (eBall (latticePoint zc) (6 * S)) (trialCoeff σ Pm st ω)
        (fun x => matVecMul (trialCoeff σ Pm st ω x)
          (testVtilde p st S zc dat.dlam tp.V x)) tp.a (fun _ => 0) (fun _ => 0) Ψ DΨ →
      |(∫ x in eBall (latticePoint zc) (6 * S),
          vecDot (dat.f ν x) (testVtilde p st S zc dat.dlam tp.V x + DΨ x)) -
        ∑ᶠ k, (if inSelector p n ν (latticePoint zc) (cellCenter p n z k) then
          vecDot (testPW p n (cellCenter p n z k) tp.F) (Y k) else 0)| ≤
        p.S.r n ^ (-0.18 * p.K.tau p.α) * substepRatio p n ν * substepD p n ν := by
  intro κ'
  have h1 := e_upd_compare_of_run hd κ CF CE Cinc κ'
  have h2 := cmpA_centre_window (d := d) hd
  unfold ForHierarchyScales at h2
  unfold EventuallyDim EventuallyScales at h1 h2 ⊢
  filter_upwards [h1, h2] with γA h1 h2
  filter_upwards [h1, h2] with cEff h1 h2
  filter_upwards [h1, h2] with rSep h1 h2
  filter_upwards [h1, h2] with cShell h1 h2
  filter_upwards [h1, h2] with cB h1 h2
  filter_upwards [h1, h2] with cCap h1 h2
  filter_upwards [h1, h2] with cDep h1 h2
  filter_upwards [h1, h2] with c0 h1 h2
  intro K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  specialize h1 K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  specialize h2 K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  filter_upwards [h1, h2] with m h1 h2
  filter_upwards [h1, h2] with η h1 h2
  intro S0 hS0 Lam hL1 hL2 Ω _ P _ a bs henv hst hell hsd hsym kit hkit' hkit run n hrun hind
    ω hω z hG Pm st σ dat hdat ν hν H S hfacts _ Y hY zc hzc tp hV Ψ DΨ hΨ
  obtain ⟨u, Du, hcells, hcov, hmass⟩ := hfacts Y hY zc hzc tp hV
  obtain ⟨z₀, hz₀, hzz⟩ := hzc
  have hpos := h2 S0 hS0 E η Lam n ν hν z z₀ zc hz₀ hzz
  have h := h1 S0 hS0 Lam hL1 hL2 Ω P a bs henv hst hell hsd hsym kit hkit' hkit run n hrun
    hind ω hω z hG dat hdat ν hν zc hpos tp Ψ DΨ hΨ Y hY u Du hcells hcov hmass
  rw [neg_mul]
  exact h

end IsotropicDrift.UpdateCompareA
