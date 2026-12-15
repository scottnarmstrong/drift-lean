/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import Homogenization.Sobolev.CubeEmbedding.FoldNorm
public import PDEFoundation.Measure.RestrictedVolume
public import PDEFoundation.Regularity.Holder
import IsotropicDrift.Foundations.PoincareForms.Morrey
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.L2Space

/-! # Reflection of the Hölder source on a cube

The even reflection in Section 15 uses the
existing coordinate fold on the tripled cube. Zero outside that cube gives
an ambient integrable representative for convolution at lengths at most
one side length.
-/

public section

open Set Filter MeasureTheory PDE
open scoped Topology
open Homogenization (Fold foldR Box3 measurableSet_Box3 continuous_Fold eLpNorm_foldComp)
open scoped ENNReal

namespace IsotropicDrift.Foundations.Strips

private theorem closure_cube_eq_pi {d : ℕ} (z : Vec d) {R : ℝ} (hR : 0 < R) :
    closure (cube z R) = univ.pi (fun i => Icc (z i - R / 2) (z i + R / 2)) := by
  rw [cube, closure_pi_set]
  exact pi_congr rfl fun i _ => closure_Ioo (by linarith only [hR])

private theorem foldR_abs_formula {a b x : ℝ} (hx : 2 * a - b ≤ x) :
    foldR a b x = b - |a + |x - a| - b| := by
  unfold foldR
  split_ifs with h₁ h₂
  · rw [abs_of_neg (sub_neg.mpr h₁), abs_of_nonpos (by linarith only [hx])]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h₁)), abs_of_pos (by linarith only [h₂])]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h₁)),
      abs_of_nonpos (by linarith only [not_lt.mp h₂])]
    ring

private theorem abs_foldR_sub_le {a b x y : ℝ} (hx : 2 * a - b ≤ x) (hy : 2 * a - b ≤ y) :
    |foldR a b x - foldR a b y| ≤ |x - y| := by
  rw [foldR_abs_formula hx, foldR_abs_formula hy]
  rw [show b - |a + |x - a| - b| - (b - |a + |y - a| - b|) =
    |a + |y - a| - b| - |a + |x - a| - b| by ring]
  calc
    _ ≤ |(a + |y - a| - b) - (a + |x - a| - b)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = abs (|y - a| - |x - a|) := by ring_nf
    _ ≤ |(y - a) - (x - a)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |x - y| := by rw [show y - a - (x - a) = y - x by ring, abs_sub_comm]

private theorem foldR_mem_Icc {a b x : ℝ} (hx : x ∈ Ioo (2 * a - b) (2 * b - a)) :
    foldR a b x ∈ Icc a b := by
  unfold foldR
  rcases hx with ⟨hx₁, hx₂⟩
  split_ifs <;> constructor <;> linarith

private theorem fold_mapsTo_closure_cube {d : ℕ} (z : Vec d) {R : ℝ} (hR : 0 < R) :
    MapsTo (Fold (fun i => z i - R / 2) (fun i => z i + R / 2))
      (Box3 (fun i => z i - R / 2) (fun i => z i + R / 2)) (closure (cube z R)) := by
  intro x hx
  rw [closure_cube_eq_pi z hR]
  intro i _
  exact foldR_mem_Icc (hx i (mem_univ _))

private theorem norm_sub_fold_le {d : ℕ} {a b x y : Vec d}
    (hx : x ∈ Box3 a b) (hy : y ∈ Box3 a b) :
    vecEuclideanNorm (Fold a b x - Fold a b y) ≤ vecEuclideanNorm (x - y) := by
  apply le_of_sq_le_sq _ (vecEuclideanNorm_nonneg _)
  simp only [vecEuclideanNorm_sq, vecNormSq_eq_sum_sq]
  apply Finset.sum_le_sum
  intro i _
  have hh := abs_foldR_sub_le (hx i (mem_univ _)).1.le (hy i (mem_univ _)).1.le
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs, sq_abs] at hsq
  simpa only [Pi.sub_apply, Fold] using hsq

private theorem holder_bound_of_seminorm {d : ℕ} {U : Set (Vec d)} {s : ℝ} {f : Vec d → ℝ}
    (hf : holderSeminorm U s f ≠ ⊤) :
    EuclideanHolderSeminormLE U f s (holderSeminorm U s f).toReal := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)
  have hpos : 0 < vecEuclideanNorm (x - y) :=
    vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have h := le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
    (le_iSup_of_le hxy le_rfl)))) (f := fun x =>
      ⨆ (_ : x ∈ U) (y ∈ U) (_ : x ≠ y), ENNReal.ofReal
        (|f x - f y| / vecEuclideanNorm (x - y) ^ s))
  have hh := ENNReal.toReal_mono hf h
  rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hpos.le _))] at hh
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hpos s)).mp hh

private theorem holderSeminorm_closure_eq {d : ℕ} {U : Set (Vec d)}
    {s : ℝ} (hs : 0 < s) {f : Vec d → ℝ} (hf : holderSeminorm (closure U) s f < ⊤) :
    holderSeminorm (closure U) s f = holderSeminorm U s f := by
  have hmono : holderSeminorm U s f ≤ holderSeminorm (closure U) s f := by
    unfold holderSeminorm
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
    exact le_iSup_of_le x (le_iSup_of_le (subset_closure hx)
      (le_iSup_of_le y (le_iSup_of_le (subset_closure hy) (le_iSup_of_le hxy le_rfl))))
  have hfin := (hmono.trans_lt hf).ne
  let M := (holderSeminorm U s f).toReal
  have hc := PoincareForms.continuousOn_of_euclideanHolderSeminormLE hs
    (holder_bound_of_seminorm hf.ne)
  have hinit := holder_bound_of_seminorm hfin
  have hcont (x : Vec d) : Continuous (fun y => M * vecEuclideanNorm (x - y) ^ s) :=
    continuous_const.mul ((continuous_vecEuclideanNorm.comp
      (continuous_const.sub continuous_id)).rpow_const (fun _ => Or.inr hs.le))
  have hextend (x : Vec d) (hx : x ∈ U) (y : Vec d) (hy : y ∈ closure U) :
      |f x - f y| ≤ M * vecEuclideanNorm (x - y) ^ s := by
    have := mem_closure_iff_nhdsWithin_neBot.mp hy
    refine le_of_tendsto_of_tendsto
      ((continuousWithinAt_const.sub ((hc y hy).mono subset_closure)).abs)
      ((hcont x).continuousAt.continuousWithinAt) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using hinit x hx w hw
  have hfull : EuclideanHolderSeminormLE (closure U) f s M := by
    intro x hx y hy
    have := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hz : |f y - f x| ≤ M * vecEuclideanNorm (y - x) ^ s := by
      refine le_of_tendsto_of_tendsto
        ((continuousWithinAt_const.sub ((hc x hx).mono subset_closure)).abs)
        ((hcont y).continuousAt.continuousWithinAt) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      change |f y - f w| ≤ M * vecEuclideanNorm (y - w) ^ s
      rw [abs_sub_comm, vecEuclideanNorm_sub_comm]
      exact hextend w hw y hy
    rwa [abs_sub_comm, vecEuclideanNorm_sub_comm] at hz
  exact le_antisymm
    ((PoincareForms.holderSeminorm_le_of_euclidean hfull).trans_eq
      (ENNReal.ofReal_toReal hfin)) hmono

/-- Even reflection on the tripled cube, extended by zero away from it. -/
@[expose] noncomputable def cubeReflectedSource {d : ℕ} (z : Vec d) (R : ℝ)
    (f : Vec d → ℝ) : Vec d → ℝ :=
  let lo := fun i => z i - R / 2
  let hi := fun i => z i + R / 2
  (Box3 lo hi).indicator (fun x => f (Fold lo hi x))

/-- The reflected source belongs to ambient (L^2), with the exact reflection
factor in the (L^2) norm. -/
theorem cubeReflectedSource_memLp_norm {d : ℕ} (z : Vec d) {R s : ℝ} (hR : 0 < R)
    (hs : 0 < s) {f : Vec d → ℝ} (hf : holderSeminorm (closure (cube z R)) s f < ⊤) :
    MemLp (cubeReflectedSource z R f) 2 volume ∧
      eLpNorm (cubeReflectedSource z R f) 2 volume =
        ((3 : ℝ≥0∞) ^ d) ^ ((1 : ℝ) / 2) * eLpNorm f 2 (volumeOn (cube z R)) := by
  let lo := fun i => z i - R / 2
  let hi := fun i => z i + R / 2
  let U := cube z R
  have hlt (i : Fin d) : lo i < hi i := by dsimp [lo, hi]; linarith only [hR]
  have hc := PoincareForms.continuousOn_of_euclideanHolderSeminormLE hs
    (holder_bound_of_seminorm hf.ne)
  let g := (closure U).indicator f
  have hg : Measurable g := by
    classical
    exact hc.measurable_piecewise continuous_zero.continuousOn isClosed_closure.measurableSet
  have hgf : g =ᵐ[volumeOn U] f := by
    filter_upwards [ae_restrict_mem (PoincareForms.isOpen_cube z R).measurableSet] with x hx
    exact indicator_of_mem (subset_closure hx) _
  have hg' : MemLp g 2 (volumeOn U) := by
    have hcomp : IsCompact (closure U) :=
      (PoincareForms.isOpenBoundedConvexDomain_cube z R).isBoundedDomain.isBounded.isCompact_closure
    have hi' : IntegrableOn (fun x => f x ^ 2) (closure U) := (hc.pow 2).integrableOn_compact hcomp
    have hmm : AEStronglyMeasurable f (volumeOn U) := hg.aestronglyMeasurable.congr hgf
    exact ((memLp_two_iff_integrable_sq hmm).mpr (hi'.mono_set subset_closure)).ae_eq hgf.symm
  have heq : cubeReflectedSource z R f =
      (Box3 lo hi).indicator (fun x => g (Fold lo hi x)) := by
    funext x
    by_cases hx : x ∈ Box3 lo hi
    · rw [cubeReflectedSource, indicator_of_mem hx, indicator_of_mem hx]
      exact (indicator_of_mem (fold_mapsTo_closure_cube z hR hx) f).symm
    · rw [cubeReflectedSource, indicator_of_notMem hx, indicator_of_notMem hx]
  have hnorm : eLpNorm (cubeReflectedSource z R f) 2 volume =
      ((3 : ℝ≥0∞) ^ d) ^ ((1 : ℝ) / 2) * eLpNorm g 2 (volumeOn U) := by
    rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_Box3 lo hi)]
    exact eLpNorm_foldComp hg lo hi hlt
  refine ⟨?_, hnorm.trans (congrArg (_ * ·) (eLpNorm_congr_ae hgf))⟩
  rw [memLp_iff, hnorm]
  exact ENNReal.mul_lt_top
    ((ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.pow_ne_top (by norm_num))).lt_top)
    hg'.eLpNorm_lt_top

/-- Reflection preserves the Hölder bound between points of the tripled cube. -/
theorem cubeReflectedSource_holder_le {d : ℕ} (z : Vec d) {R s : ℝ} (hR : 0 < R)
    (hs : 0 < s) {f : Vec d → ℝ} (hf : holderSeminorm (closure (cube z R)) s f < ⊤) :
    let lo := fun i => z i - R / 2
    let hi := fun i => z i + R / 2
    EuclideanHolderSeminormLE (Box3 lo hi) (cubeReflectedSource z R f) s
      (holderSeminorm (cube z R) s f).toReal := by
  intro lo hi x hx y hy
  rw [cubeReflectedSource, indicator_of_mem hx, indicator_of_mem hy]
  rw [← holderSeminorm_closure_eq hs hf]
  refine (holder_bound_of_seminorm hf.ne _ (fold_mapsTo_closure_cube z hR hx)
    _ (fold_mapsTo_closure_cube z hR hy)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (vecEuclideanNorm_nonneg _)
      (norm_sub_fold_le hx hy) hs.le)
    ENNReal.toReal_nonneg

end IsotropicDrift.Foundations.Strips
