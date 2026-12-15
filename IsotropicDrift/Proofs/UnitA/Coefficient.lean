/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RepairBasics
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateSolve.Gauged
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds
import PDEFoundation.Sobolev.W1p.EuclideanGradient
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# The gauged coefficient and residual of a representative pair

For a realization with `|a - Id| ≤ δ ≤ 1` and a representative pair `(ρ, h)` with `ρ > 0` and
`h` skew, the coefficient `ρ a - h` is bounded and uniformly elliptic on bounded sets, the
residual is in `L^{2d}` there, and near every point the coefficient is a small perturbation of
`κ (Id + k₀)` with `k₀` skew (Section 13).
-/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {ω : Realization d} {F : FieldPair d} {δ : ℝ} {W : Set (Vec d)}

private theorem abs_entry_le_of_opNormLe {M : Mat d} {c : ℝ} (hc : 0 ≤ c) (h : OpNormLe M c)
    (i j : Fin d) : |M i j| ≤ c := by
  have hcoord (v : Vec d) (k : Fin d) : |v k| ≤ vecEuclideanNorm v := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v k).trans (norm_le_vecEuclideanNorm v)
  have he : vecEuclideanNorm (basisVec j) ≤ 1 := by
    have hsq : vecEuclideanNorm (basisVec j) ^ 2 = 1 := by
      rw [vecEuclideanNorm_sq]
      simp [vecNormSq, vecDot, basisVec_apply]
    exact (sq_le_one_iff₀ (vecEuclideanNorm_nonneg _)).mp hsq.le
  have hM : matVecMul M (basisVec j) i = M i j := by
    change ∑ k, M i k * basisVec j k = M i j
    simp [basisVec_apply]
  rw [← hM]
  exact (hcoord _ i).trans ((h _).trans (mul_le_of_le_one_right hc he))

private theorem abs_entry_le_of_close_one {M : Mat d} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : OpNormLe (M - 1) δ) (i j : Fin d) : |M i j| ≤ 2 := by
  have h₁ := abs_entry_le_of_opNormLe hδ h i j
  have h₂ : |(1 : Mat d) i j| ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  have e : M i j = (M - 1) i j + (1 : Mat d) i j := by
    rw [Matrix.sub_apply, sub_add_cancel]
  rw [e]
  exact (abs_add_le _ _).trans (by linarith only [h₁, h₂, hδ1])

private theorem exists_bound_on_isBounded {f : Vec d → ℝ} (hf : Continuous f)
    (hW : Bornology.IsBounded W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ W, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (hW.isCompact_closure).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (hC x (subset_closure hx)).trans (le_max_left _ _)⟩

/-- The gauged coefficient of a representative pair is measurable. -/
theorem unit_coeff_aestronglyMeasurable (ha : AEStronglyMeasurable ω.a volume)
    (hF : F.IsRepresentative) :
    AEStronglyMeasurable (gaugedCoeff ω.a F.rho F.h) (volume.restrict W) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  exact ((hF.1.aestronglyMeasurable.smul ha).sub hF.2.1.aestronglyMeasurable).restrict

/-- The gauged coefficient is bounded on bounded sets (Section 13). -/
theorem unit_coeff_bound (hF : F.IsRepresentative) (hδ : 0 ≤ δ)
    (ha : ∀ᵐ y ∂(volume : Measure (Vec d)), OpNormLe (ω.a y - 1) δ)
    (hW : Bornology.IsBounded W) (hWm : MeasurableSet W) :
    ∃ M : ℝ, ∀ᵐ x ∂volume.restrict W, ∀ v : Vec d,
      vecEuclideanNorm (matVecMul (gaugedCoeff ω.a F.rho F.h x) v) ≤
        M * vecEuclideanNorm v := by
  obtain ⟨A, hA, hρW⟩ := exists_bound_on_isBounded hF.1 hW
  obtain ⟨B, _, hhW⟩ := exists_bound_on_isBounded (f := fun x => ∑ i, ∑ j, |F.h x i j|)
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hF.2.1.matrix_elem i j).abs) hW
  refine ⟨A * (1 + δ) + B, ?_⟩
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem hWm] with x hx hxW
  have h₁ : OpNormLe (ω.a x) (1 + δ) := by
    have h := (opNormLe_smul_one (d := d) 1).add hx
    rwa [one_smul, add_sub_cancel, abs_one] at h
  have h₂ : OpNormLe (F.rho x • ω.a x) (A * (1 + δ)) := by
    refine (h₁.smul (F.rho x)).mono ?_
    exact mul_le_mul_of_nonneg_right (hρW x hxW) (by linarith only [hδ])
  have h₃ : OpNormLe (F.h x) B :=
    (opNormLe_entrySum (F.h x)).mono ((le_abs_self _).trans (hhW x hxW))
  exact h₂.sub h₃

/-- The gauged coefficient is uniformly elliptic on bounded sets (Section 13). -/
theorem unit_coeff_coercive (hF : F.IsRepresentative) (hρ : ∀ x, 0 < F.rho x)
    (hskew : ∀ x, (F.h x).transpose = -F.h x)
    (ha : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecNormSq ξ ≤ vecDot ξ (matVecMul (ω.a y) ξ))
    (hW : Bornology.IsBounded W) (hWm : MeasurableSet W) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ x ∂volume.restrict W, ∀ ξ : Vec d,
      κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (gaugedCoeff ω.a F.rho F.h x) ξ) := by
  obtain ⟨C, hC, hinv⟩ := exists_bound_on_isBounded (f := fun x => (F.rho x)⁻¹)
    (hF.1.inv₀ fun x => (hρ x).ne') hW
  refine ⟨(C + 1)⁻¹, inv_pos.mpr (by linarith only [hC]), ?_⟩
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem hWm] with x hx hxW ξ
  have hlow : (C + 1)⁻¹ ≤ F.rho x := by
    apply inv_le_of_inv_le₀ (hρ x)
    exact (le_abs_self _).trans ((hinv x hxW).trans (by linarith only))
  exact (mul_le_mul_of_nonneg_right hlow (vecNormSq_nonneg ξ)).trans
    (gauged_coercive (hρ x) (hx ξ) (hskew x))

/-- The residual of a representative pair is in `L^{2d}` on bounded sets
(Section 13). -/
theorem unit_residual_memLp (ha : AEStronglyMeasurable ω.a volume)
    (hF : F.IsRepresentative) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hclose : ∀ᵐ y ∂(volume : Measure (Vec d)), OpNormLe (ω.a y - 1) δ)
    (m : ℕ) (hb : ∀ K : Set (Vec d), IsCompact K → ∀ i : Fin d,
      MemLp (fun x => ω.b m x i) (2 * d : ℕ) (volume.restrict K))
    (hW : Bornology.IsBounded W) (hWm : MeasurableSet W) (j : Fin d) :
    MemLp (fun x => F.residual ω m x j) (2 * d : ℕ) (volume.restrict W) := by
  have hD := hF.2.2.2.2 W hW
  have h₁ : MemLp (fun x => ∑ k, ω.a x k j * F.drho x k) (2 * d : ℕ)
      (volume.restrict W) := by
    refine memLp_finsetSum _ fun k _ => (hD.1 k).of_le_mul (c := 2) ?_ ?_
    · exact (((continuous_id.matrix_elem k j).comp_aestronglyMeasurable ha).restrict).mul
        (hD.1 k).aestronglyMeasurable
    · filter_upwards [ae_restrict_of_ae hclose] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (abs_entry_le_of_close_one hδ hδ1 hx k j)
        (norm_nonneg _)
  have h₂ : MemLp (fun x => F.rho x * ω.b m x j) (2 * d : ℕ) (volume.restrict W) := by
    obtain ⟨A, _, hρW⟩ := exists_bound_on_isBounded hF.1 hW
    have hbW : MemLp (fun x => ω.b m x j) (2 * d : ℕ) (volume.restrict W) :=
      (hb _ hW.isCompact_closure j).mono_measure
        (Measure.restrict_mono_set volume subset_closure)
    refine hbW.of_le_mul (c := A)
      (hF.1.aestronglyMeasurable.restrict.mul hbW.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hWm] with x hxW
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hρW x hxW) (norm_nonneg _)
  have h₃ : MemLp (fun x => ∑ i, F.dh i j x i) (2 * d : ℕ) (volume.restrict W) :=
    memLp_finsetSum _ fun i _ => hD.2 i j i
  exact (h₁.add h₂).sub h₃

/-- Near each point the gauged coefficient is a small perturbation of `ρ(x₀) (Id + k₀)` with
`k₀ = -h(x₀) / ρ(x₀)` skew (Section 13). -/
theorem unit_coeff_close (hF : F.IsRepresentative) (hρ : ∀ x, 0 < F.rho x)
    (hskew : ∀ x, (F.h x).transpose = -F.h x) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 2)
    (ha : ∀ᵐ y ∂(volume : Measure (Vec d)), OpNormLe (ω.a y - 1) (c / 4))
    (x : Vec d) {U : Set (Vec d)} (hU : U ∈ 𝓝 x) :
    ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ euclideanBall x r ⊆ U ∧
      ∃ k : Mat d, k.transpose = -k ∧
        ∀ᵐ y ∂volume.restrict (euclideanBall x r),
          OpNormLe (gaugedCoeff ω.a F.rho F.h y - κ • (1 + k)) (c * κ) := by
  have hρx := hρ x
  set η := c * F.rho x / 4 with hη
  have hηpos : 0 < η := by positivity
  have hN2 : {y | |F.rho y - F.rho x| < η} ∈ 𝓝 x :=
    hF.1.continuousAt.eventually (Metric.ball_mem_nhds (F.rho x) hηpos)
  have hN3 := eventually_opNormLe_sub_of_continuous hF.2.1 x hηpos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU (Filter.inter_mem hN2 hN3))
  have hsub := (euclideanBall_subset_supBall (x₀ := x) hr).trans hball
  refine ⟨r, F.rho x, hr, hρx, fun y hy => (hsub hy).1, -((F.rho x)⁻¹ • F.h x), ?_, ?_⟩
  · rw [Matrix.transpose_neg, Matrix.transpose_smul, hskew, smul_neg]
  · filter_upwards [ae_restrict_of_ae ha,
      ae_restrict_mem (isOpen_euclideanBall x r).measurableSet] with y hy hyb
    obtain ⟨_, h2', h3⟩ := hsub hyb
    have h2 : |F.rho y - F.rho x| < η := h2'
    have hid : gaugedCoeff ω.a F.rho F.h y - F.rho x • (1 + -((F.rho x)⁻¹ • F.h x)) =
        F.rho y • (ω.a y - 1) + (F.rho y - F.rho x) • (1 : Mat d) - (F.h y - F.h x) := by
      rw [smul_add, smul_neg, smul_inv_smul₀ hρx.ne', gaugedCoeff, smul_sub, sub_smul]
      abel
    rw [hid]
    have hρy : F.rho y ≤ 2 * F.rho x := by
      have h := (abs_lt.mp h2).2
      have hη' : η ≤ F.rho x := by
        rw [hη]
        nlinarith only [hc1, hρx]
      linarith only [h, hη']
    have hb1 : OpNormLe (F.rho y • (ω.a y - 1)) (F.rho y * (c / 4)) := by
      have h := hy.smul (F.rho y)
      rwa [abs_of_pos (hρ y)] at h
    have hb2 : OpNormLe ((F.rho y - F.rho x) • (1 : Mat d)) η :=
      (opNormLe_smul_one _).mono h2.le
    refine ((hb1.add hb2).sub h3).mono ?_
    have h := mul_le_mul_of_nonneg_right hρy (show 0 ≤ c / 4 by positivity)
    rw [hη]
    linarith only [h]

end IsotropicDrift.Construction

end
