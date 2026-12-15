/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Proofs.UpdateCells.Theorems
public import IsotropicDrift.Proofs.UpdateCompareB.Prefix
public import IsotropicDrift.Proofs.UpdateCompetitor.Cells
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
import IsotropicDrift.Proofs.UpdateCompareB.MassData
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The cell masses and the cell gradients, with the integrability of the gradients (Section 11)

This is `cmpb_cell_mass_data` and `cmpb_mass_data_cmpCells` with the extra conclusion that the
gradients `Duj k j` of the solutions for the coordinate slopes lie in `L²(2W)`, which the hypothesis
`(iii)` of `e.upd.compare` records and the library statements do not export, and without the finite
set of cells: for every cell `k ∈ cmpCells` (clean, or with `2W ⊆ 𝒫_n^-`) there are `Duj k j` with

* `∇Duj k j ∈ L²(2W)` on every cell;
* `Du k = Σ_j p_j Duj k j` a.e. on `2W` (linearity in the slope and uniqueness, `cell_solution_linear`,
  `cell_solution_for_exists_unique`);
* `(Y_W)_j = ∫ π_W Duj k j · f_ν`, with integrable integrand.

The proof is that of `UpdateCompareB.cmpb_cell_mass_data`, which it re-derives for the extra clause.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompareB

namespace IsotropicDrift.UpdateOverlapFacts

variable {d : ℕ}

/-- **The cell masses of the cells of `𝒮'`, with the integrability of the gradients**
(Section 11). -/
theorem ovf_mass_cmpCells (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n ν : ℕ) (st : State d) (ω : Realization d) (Pm : Set (Vec d))
      (f : Vec d → Vec d) (z z0 : Fin d → ℤ)
      (pk : (Fin d → ℤ) → Vec d) (u : (Fin d → ℤ) → Vec d → ℝ)
      (Du : (Fin d → ℤ) → Vec d → Vec d) (Y : (Fin d → ℤ) → Vec d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ k ∈ UpdateCompetitor.cmpCells p n ν z z0 Pm,
        IsCellMass p kit n ν Pm st ω f (cellCenter p n z k) (Y k)) →
      (∀ k ∈ UpdateCompetitor.cmpCells p n ν z z0 Pm,
        VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) f) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Pm → f x = 0) →
      (∀ k ∈ UpdateCompetitor.cmpCells p n ν z z0 Pm,
        (Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
          UpdateCells.IsCellSolutionFor p kit n st ω (cellCenter p n z k) (pk k) (u k) (Du k)) ∧
        (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm →
          u k = vecDot (pk k) ∧ Du k = fun _ => pk k)) →
      (∀ k ∈ UpdateCompetitor.cmpCells p n ν z z0 Pm,
        Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (eBall (cellCenter p n z k) (3 * substepScale p n ν)) f ≤
          ENNReal.ofReal (7 ^ d * substepD p n ν)) →
      ∃ Duj : (Fin d → ℤ) → Fin d → Vec d → Vec d,
        ∀ k ∈ UpdateCompetitor.cmpCells p n ν z z0 Pm,
          (∀ j, VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (Duj k j)) ∧
          (∀ᵐ x ∂volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
            Du k x = ∑ j, pk k j • Duj k j x) ∧
          ∀ j, Y k j = ∫ x, UpdateCompetitor.cmpCellWeight kit.partition
            (p.rShifted (n + 1)) (cellCenter p n z k) x * vecDot (Duj k j x) (f x) := by
  refine cmpb_forParamsK_mono (cmpb_forParamsK_and (UpdateCells.cell_solution_for_exists_unique hd)
    (UpdateCells.cell_solution_linear hd)) ?_
  rintro κ C p kit hspec ⟨hEU, hLin⟩ n ν st ω Pm f z z0 pk u Du Y hadm hω hrep hρ hskew hY hf2 hf0
    hu htest
  classical
  have hpart : kit.partition = κ.partition := hspec.2.2.2.2.2.2.2.2
  have hπs := κ.partition_spec
  have hπ : tsupport kit.partition ⊆ cube 0 1.4 := by rw [hpart]; exact hπs.2.2.1
  have hH : 0 < p.rShifted (n + 1) := by
    unfold ConstructionParams.rShifted
    positivity
  have hk : ∀ k : Fin d → ℤ, ∃ Duj : Fin d → Vec d → Vec d,
      k ∈ UpdateCompetitor.cmpCells p n ν z z0 Pm →
      (∀ j, VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (Duj j)) ∧
      (∀ᵐ x ∂volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
        Du k x = ∑ j, pk k j • Duj j x) ∧
      ∀ j, Y k j = ∫ x, UpdateCompetitor.cmpCellWeight kit.partition
        (p.rShifted (n + 1)) (cellCenter p n z k) x * vecDot (Duj j x) (f x) := by
    intro k
    by_cases hks : k ∈ UpdateCompetitor.cmpCells p n ν z z0 Pm
    swap
    · exact ⟨fun _ _ => 0, fun h => absurd h hks⟩
    have hc := hks.2
    rcases hc with hc | hc
    · -- a clean cell
      have hM := (hY k hks).2 ⟨hc, htest k hks hc⟩
      choose uj Dj hsolj hYj using hM
      have hlin := hLin n st ω (cellCenter p n z k) hadm uj Dj hsolj (pk k)
      have huniq := ((hEU n st ω (cellCenter p n z k) hadm hω hrep hρ hskew (pk k)).2 (u k) (Du k)
        _ _ ((hu k hks).1 hc) hlin).2
      refine ⟨Dj, fun _ => ⟨fun j => ?_, huniq, fun j => hYj j⟩⟩
      obtain ⟨DG, hD⟩ := hsolj j
      exact hD.2.2.2.2.1
    · -- a cell inside the mask
      have hDu : ∀ᵐ x ∂volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
          Du k x = pk k := ae_of_all _ fun x => by rw [((hu k hks).2 hc).2]
      obtain ⟨hlin, hYj⟩ := cmpb_mass_data_masked hπ (hY k hks) hc hDu hf0
      refine ⟨fun j _ => basisVec j, fun _ => ⟨fun j => ?_, hlin, hYj⟩⟩
      have : IsFiniteMeasure (volume.restrict (cube (cellCenter p n z k)
          (2 * p.rShifted (n + 1)))) :=
        isFiniteMeasure_restrict.mpr (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube
          (cellCenter p n z k) (2 * p.rShifted (n + 1))).isBoundedDomain.isBounded.measure_lt_top.ne
      exact fun i => memLp_const _
  choose Duj hD using hk
  exact ⟨Duj, hD⟩

end IsotropicDrift.UpdateOverlapFacts

end
