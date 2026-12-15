/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Foundations.RoughDrift.Defs
import IsotropicDrift.Foundations.PoincareForms.Morrey
import IsotropicDrift.Foundations.RoughDrift.WellPosed
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
import PDEFoundation.Ambient.CoefficientField

/-! Analytic data for the Dirichlet problems (Section 1).
The conclusion of the rough solvability lemma used here is Section 6. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.MainDeduction

open PDE Foundations

variable {d : ℕ}

theorem triadicCube_isOpen (m : ℕ) : IsOpen (triadicCube d m) :=
  PoincareForms.isOpen_cube 0 _

theorem triadicCube_isBounded (m : ℕ) : Bornology.IsBounded (triadicCube d m) :=
  by
    rw [triadicCube, PoincareForms.cube_eq_metric_ball 0 (by positivity)]
    exact Metric.isBounded_ball

theorem triadicCube_lt_top (m : ℕ) : volume (triadicCube d m) < ⊤ :=
  PoincareForms.volume_cube_lt_top 0 (by positivity)

private theorem holder_bound {U : Set (Vec d)} {s : ℝ} {f : Vec d → ℝ}
    (hf : holderSeminorm U s f < ⊤) :
    EuclideanHolderSeminormLE U f s (holderSeminorm U s f).toReal := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)
  have hpos := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hb : ENNReal.ofReal (|f x - f y| / vecEuclideanNorm (x - y) ^ s) ≤ holderSeminorm U s f :=
    le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
  have h := ENNReal.toReal_mono hf.ne hb
  rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hpos.le _))] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hpos s)).mp h

/-- A Hölder source on the closed cube defines an L² source on the open cube
(Section 1). -/
theorem memLp_of_holder_cube (m : ℕ) {s : ℝ} (hs : 0 < s) {f : Vec d → ℝ}
    (hf : holderSeminorm (closure (triadicCube d m)) s f < ⊤) :
    MemLp f 2 (volume.restrict (triadicCube d m)) := by
  let U := triadicCube d m
  have hc : IsCompact (closure U) := (triadicCube_isBounded m).isCompact_closure
  have hcont := PoincareForms.continuousOn_of_euclideanHolderSeminormLE hs (holder_bound hf)
  obtain ⟨M, hM⟩ := hc.bddAbove_image hcont.norm
  have hm : AEStronglyMeasurable f (volume.restrict U) :=
    (hcont.mono subset_closure).aestronglyMeasurable (triadicCube_isOpen m).measurableSet
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr (triadicCube_lt_top m).ne
  apply (memLp_top_of_bound hm M ?_).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  filter_upwards [ae_restrict_mem (triadicCube_isOpen m).measurableSet] with x hx
  exact hM (mem_image_of_mem _ (subset_closure hx))

/-- Instantiation of the Dirichlet conclusion of l.rough(i) (Section 6), expressed in Theorem A's weak formulation. -/
theorem rough_dirichlet_uniquelySolvable (m : ℕ) {Lam : ℝ} (hLam : 1 ≤ Lam)
    {a : Vec d → Mat d} {b : Vec d → Vec d}
    (hreal : Construction.InRealizationSpace Lam ⟨a, fun _ => b⟩)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (g : W1pFunction (triadicCube d m) p) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (triadicCube d m)))
    (hrough :
      let U := triadicCube d m
      AEStronglyMeasurable a (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (a x) ξ) ≤ Lam * vecEuclideanNorm ξ) →
      (∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d, vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ)) →
      (∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U)) →
      ∀ (f : Vec d → ℝ), MemLp f 2 (volume.restrict U) → ∀ g : H1Function U,
      (∃ u : H1Function U, SameTrace u g ∧ IsWeakSol U a b f 0 u) ∧
      ∀ u v : H1Function U, SameTrace u g → IsWeakSol U a b f 0 u →
        SameTrace v g → IsWeakSol U a b f 0 v →
        u.toFun =ᵐ[volume.restrict U] v.toFun) :
    UniquelySolvable (fun u => HasBoundaryValues u g ∧
      IsWeakSolution (triadicCube d m) a b f u) := by
  let U := triadicCube d m
  let g₁ := SobolevAdapt.w1pToH1 (triadicCube_lt_top m).ne hp g
  have hUb : Bornology.IsBounded U := triadicCube_isBounded m
  have hμ : volume.restrict U ≤ volume.restrict (closure U) :=
    Measure.restrict_mono_set _ subset_closure
  have hdri (i : Fin d) : MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U) :=
    (hreal.2.2 0 _ hUb.isCompact_closure i).mono_measure hμ
  have he := ae_restrict_of_ae hreal.2.1 (s := U)
  have hM : ∀ᵐ x ∂volume.restrict U, ∀ ξ, vecEuclideanNorm (matVecMul (a x) ξ) ≤
      Lam * vecEuclideanNorm ξ := by
    filter_upwards [he] with x hx ξ
    exact vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix
      ⟨zero_lt_one, hLam, fun v => by simpa only [one_mul] using (hx v).1, fun v => (hx v).2⟩ ξ
  obtain ⟨⟨u, hug, hu⟩, hunique⟩ := hrough
    (hreal.1.mono_measure Measure.restrict_le_self) hM (he.mono (fun _ hx ξ => (hx ξ).1))
    hdri f hf g₁
  have hzero (v : Vec d) : vecDot 0 v = 0 := by
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have iff' (v : H1Function U) : IsWeakSol U a b f 0 v ↔ IsWeakSolution U a b f v := by
    constructor
    · intro h φ
      obtain ⟨hA, hB, hI⟩ := h φ
      exact ⟨hA, hB, integrableOn_mul_of_memL2On hf φ.toH1Function.memL2,
        by simpa only [Pi.zero_apply, hzero, integral_zero, add_zero] using hI⟩
    · intro h φ
      obtain ⟨hA, hB, -, hI⟩ := h φ
      exact ⟨hA, hB, by simpa only [Pi.zero_apply, hzero, integral_zero, add_zero] using hI⟩
  exact ⟨⟨u, hug, (iff' u).mp hu⟩, fun v w hv hw =>
    hunique v w hv.1 ((iff' v).mpr hv.2) hw.1 ((iff' w).mpr hw.2)⟩

end IsotropicDrift.MainDeduction

end
