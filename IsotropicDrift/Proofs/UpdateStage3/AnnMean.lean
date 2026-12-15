/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Annular
public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateTestPair.Defs

/-!
# The two descriptions of `Ṽ` agree (Section 11)

`x̄_i` is `annMean` (the vector mean of `y` on `A_i ∩ V_ext`) in the test-pair file and `cmpAnnBar`
(the vector of the coordinate means) in the competitor file; they agree, hence
`testVtilde = cmpVtilde`.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- `annMean = cmpAnnBar` on a root ball. -/
theorem stage3_annMean_eq (p : ConstructionParams d) (st : State d) (i : Label d) :
    annMean p st i = cmpAnnBar p st i := by
  set E := clearA i.center i.radius ∩ Vext p st.labels with hE
  have hEsub : ∀ x ∈ E, vecEuclideanNorm (x - i.center) < 1.60 * i.radius :=
    fun x hx => hx.1.2
  have hEb : Bornology.IsBounded E := by
    refine Metric.isBounded_closedBall.subset
      (t := Metric.closedBall i.center (1.60 * i.radius)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans (hEsub x hx).le
  have hEt : volume E ≠ ⊤ := hEb.measure_lt_top.ne
  have hEm : MeasurableSet E := by
    refine MeasurableSet.inter ?_ isClosed_closure.isOpen_compl.measurableSet
    have hc : Continuous fun x : Vec d => vecEuclideanNorm (x - i.center) :=
      continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
    exact ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).measurableSet
  have hfin : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEt
  obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.mp hEb
  have hint : Integrable (fun y : Vec d => y) (volume.restrict E) := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable N ?_
    filter_upwards [ae_restrict_mem hEm] with x hx
    exact hN x hx
  funext j
  change (⨍ y in E, y) j = ⨍ x in E, x j
  have h := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin d => ℝ) j) hint
  simp only [average, ContinuousLinearMap.proj_apply] at h ⊢
  rw [integral_smul_measure, integral_smul_measure, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [← h]

/-- `Ṽ` of the test-pair file is `Ṽ` of the competitor file. -/
theorem stage3_testVtilde_eq (p : ConstructionParams d) (st : State d) (S : ℝ) (z0 : Fin d → ℤ)
    (dlam : Label d → Vec d → Vec d) (V : Vec d → Vec d) :
    testVtilde p st S z0 dlam V = cmpVtilde p st dlam S z0 V := by
  funext y
  simp only [testVtilde, cmpVtilde, stage3_annMean_eq]

end IsotropicDrift.UpdateStage3
