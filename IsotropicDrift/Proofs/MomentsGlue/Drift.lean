/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Proofs.Moments3.WeakEquation
import IsotropicDrift.Proofs.Moments3.RatioBounds
import IsotropicDrift.Proofs.UnitB.HarnackGeom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `L^{2d}` facts on a cube (Section 14)

On a bounded set `W ⊆ 4U` the residual `e_h`, the drift `D = e_h + ρ_h Δ` and `Δ = b_{m_b} - b_{m_h}`
have components in `L^{2d}(W)`, from (A2), the local integrability of the drifts and (H3).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A cube of side `s` lies in the Euclidean ball of radius `√d s` about its center. -/
theorem momGlue_cube_subset_eBall (hd : 0 < d) (x : Vec d) {s : ℝ} (hs : 0 < s) :
    cube x s ⊆ eBall x (Real.sqrt d * s) := by
  intro y hy
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hn : ‖y - x‖ ≤ s / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have h := hy i (mem_univ i)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    rw [mem_Ioo] at h
    constructor <;> linarith only [h.1, h.2]
  change vecEuclideanNorm (y - x) < Real.sqrt d * s
  calc vecEuclideanNorm (y - x) ≤ Real.sqrt d * ‖y - x‖ :=
        vecEuclideanNorm_le_sqrt_natCast_mul_norm _
    _ ≤ Real.sqrt d * (s / 2) := mul_le_mul_of_nonneg_left hn hsd.le
    _ < Real.sqrt d * s := by nlinarith only [hsd, hs]

/-- A vector field with `L^p` components has `L^p` Euclidean norm. -/
theorem momGlue_memLp_norm {U : Set (Vec d)} {p : ℝ≥0∞} {f : Vec d → Vec d}
    (hf : ∀ i, MemLp (fun x => f x i) p (volume.restrict U)) :
    MemLp (fun x => vecEuclideanNorm (f x)) p (volume.restrict U) := by
  have hsum : MemLp (fun x => ∑ i, ‖f x i‖) p (volume.restrict U) :=
    memLp_finsetSum _ fun i _ => (hf i).norm
  refine hsum.mono (momRatio_memLp_norm hf) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
  have h0 : 0 ≤ ∑ i, ‖f x i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine (sq_le_sq₀ (vecEuclideanNorm_nonneg _) h0).mp ?_
  rw [vecEuclideanNorm_sq]
  refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i => ‖f x i‖) fun i _ => norm_nonneg _)
  unfold vecNormSq vecDot
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, pow_two]

/-- The residual, the drift `D` and `Δ` have `L^{2d}` components on a set `W` inside a cube, and
`ρ_h` is bounded there. -/
theorem momGlue_drift_package (hd : 0 < d) {a : Vec d → Mat d} {bb bh : Vec d → Vec d}
    {Fh : FieldPair d} {xU : Vec d} {s : ℝ} (hs : 0 < s) {W : Set (Vec d)} (hW : W ⊆ cube xU s)
    (ha : AEStronglyMeasurable a volume)
    (hA2 : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x) ξ) ≤ 3 / 2 * vecEuclideanNorm ξ)
    (hbb : ∀ T : Set (Vec d), IsCompact T → ∀ i,
      MemLp (fun x => bb x i) (2 * d : ℕ) (volume.restrict T))
    (hbh : ∀ T : Set (Vec d), IsCompact T → ∀ i,
      MemLp (fun x => bh x i) (2 * d : ℕ) (volume.restrict T))
    (hρ : IsW1pLocWithGrad (2 * d : ℕ) Fh.rho Fh.drho)
    (hh : ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => Fh.h x i j) (Fh.dh i j))
    (hcont : Continuous Fh.rho) :
    (∀ i, MemLp (fun x => gaugedDrift a bh Fh.rho Fh.drho Fh.dh x i) (2 * d : ℕ)
      (volume.restrict W)) ∧
    (∀ i, MemLp (fun x => momRatioDrift a bb bh Fh x i) (2 * d : ℕ) (volume.restrict W)) ∧
    (∀ i, MemLp (fun x => (bb x - bh x) i) (2 * d : ℕ) (volume.restrict W)) ∧
    MemLp Fh.rho ∞ (volume.restrict W) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  set t : ℝ := Real.sqrt d * s with ht
  have ht0 : 0 < t := by positivity
  have hWB : W ⊆ eBall xU t := hW.trans (momGlue_cube_subset_eBall hd xU hs)
  have hsub : eBall xU t ⊆ euclideanClosedBall xU t := by
    rw [← harnack_euclideanBall_eq_eBall ht0]
    exact euclideanBall_subset_euclideanClosedBall _ _
  have hKc := isCompact_euclideanClosedBall xU ht0.le
  have hbbB (i : Fin d) : MemLp (fun x => bb x i) (2 * d : ℕ) (volume.restrict (eBall xU t)) :=
    (hbb _ hKc i).mono_measure (Measure.restrict_mono_set volume hsub)
  have hbhB (i : Fin d) : MemLp (fun x => bh x i) (2 * d : ℕ) (volume.restrict (eBall xU t)) :=
    (hbh _ hKc i).mono_measure (Measure.restrict_mono_set volume hsub)
  obtain ⟨heB, hρB⟩ := momRatio_drift_memLp ht0 ha.restrict (ae_restrict_of_ae hA2) hbhB hρ hh hcont
  have hmono {f : Vec d → ℝ} {p : ℝ≥0∞} (hf : MemLp f p (volume.restrict (eBall xU t))) :
      MemLp f p (volume.restrict W) := hf.mono_measure (Measure.restrict_mono_set volume hWB)
  have hΔ (i : Fin d) : MemLp (fun x => (bb x - bh x) i) (2 * d : ℕ)
      (volume.restrict W) := hmono ((hbbB i).sub (hbhB i))
  refine ⟨fun i => hmono (heB i), fun i => ?_, hΔ, hmono hρB⟩
  have hρW := hmono hρB
  exact (hmono (heB i)).add (((hΔ i).fun_mul (r := ((2 * d : ℕ) : ℝ≥0∞)) hρW).ae_eq
    (Filter.Eventually.of_forall fun z => mul_comm ((bb z - bh z) i) (Fh.rho z)))

end IsotropicDrift.Construction

end
