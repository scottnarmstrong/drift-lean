/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Topology.Instances.Matrix

/-!
# From almost-everywhere bounds of continuous fields to pointwise bounds

An almost-everywhere bound of continuous fields holds everywhere (the set where it holds is closed
and of full measure, hence dense); on a set `S`, it holds at the points where `S` has positive
measure in every neighbourhood.
-/

public section

open MeasureTheory Filter Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem forall_of_ae_closed {T : Set (PDE.Vec d)} (hT : IsClosed T)
    (h : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ T) : ∀ x, x ∈ T := by
  intro x
  have hd := Measure.dense_of_ae (μ := (volume : Measure (PDE.Vec d))) h
  have h1 : {x : PDE.Vec d | x ∈ T} = T := rfl
  have := hd.closure_eq
  rw [h1, hT.closure_eq] at this
  rw [Set.eq_univ_iff_forall] at this
  exact this x

theorem eBall_subset_ball (x : PDE.Vec d) {ε : ℝ} : eBall x ε ⊆ Metric.ball x ε := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm]
  have : PDE.vecEuclideanNorm (y - x) < ε := hy
  have h2 := PDE.norm_le_vecEuclideanNorm (y - x)
  linarith only [this, h2]

/-- A closed property that holds almost everywhere on `S` holds at every point of `S` near which
`S` has positive measure. -/
theorem forall_on_of_ae_closed {S T : Set (PDE.Vec d)} (hT : IsClosed T)
    (h : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ S → x ∈ T)
    (hS : ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → 0 < volume (eBall x ε ∩ S)) : ∀ x ∈ S, x ∈ T := by
  intro x hxS
  by_contra hxT
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hT.isOpen_compl.mem_nhds hxT)
  have hnull : volume {y : PDE.Vec d | ¬(y ∈ S → y ∈ T)} = 0 := ae_iff.mp h
  have hsub : eBall x ε ∩ S ⊆ {y : PDE.Vec d | ¬(y ∈ S → y ∈ T)} := by
    intro y ⟨hy1, hy2⟩ hcon
    exact hball (eBall_subset_ball x hy1) (hcon hy2)
  exact (hS x hxS ε hε).ne' (measure_mono_null hsub hnull)

/-- `{x | |M x| ≤ t x}` is closed for continuous `M`, `t`. -/
theorem isClosed_opNormLe {M : PDE.Vec d → PDE.Mat d} {t : PDE.Vec d → ℝ} (hM : Continuous M)
    (ht : Continuous t) : IsClosed {x | OpNormLe (M x) (t x)} := by
  have : {x | OpNormLe (M x) (t x)} =
      ⋂ ξ : PDE.Vec d, {x | PDE.vecEuclideanNorm (PDE.matVecMul (M x) ξ) ≤ t x * PDE.vecEuclideanNorm ξ} := by
    ext x; simp [OpNormLe]
  rw [this]
  refine isClosed_iInter fun ξ => isClosed_le ?_ (ht.mul continuous_const)
  exact PDE.continuous_vecEuclideanNorm.comp (hM.matrix_mulVec continuous_const)

end IsotropicDrift.Construction

end
