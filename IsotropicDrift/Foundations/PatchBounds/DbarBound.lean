/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchBounds.Geometry
public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.PatchBounds.Current
import IsotropicDrift.Foundations.PatchBounds.Globalize
import IsotropicDrift.Foundations.PatchBounds.ExtensionOscillation
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The oscillation of `d_F` on the lift annuli

The estimate of Section 11:
`‖d_F - d̄_j‖_{L^{2d}(A_j ∖ K)} ≤ C R_j ‖1_{V_ext} ∇d_F‖_{L^{2d}(A_j⁺)}`, where
`d̄_j = ⨍_{A_j ∖ K} d_F`, by the extension of p.extension(ii) applied to a cutoff of `d_F`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)} {D j : Hole d}

/-- A norm of `∇d_F` on `W ∖ K` is bounded by the norm of `1_{V_ext} ∇d_F` on `W`. -/
theorem patch_norm_off_obstacle_le (g : PatchGeometry p n H D) {W : Set (Vec d)}
    (hW : MeasurableSet W) {G : Vec d → Vec d}
    (hG : AEStronglyMeasurable G (volume.restrict W)) (q : ℝ≥0∞) :
    vecLpNorm q (W \ obstacleSet (holeBalls p H)) G ≤
      vecLpNorm q W (vecIndicator (Vext p H) G) := by
  classical
  have hKm : MeasurableSet (obstacleSet (holeBalls p H)) := isClosed_closure.measurableSet
  have hVm : MeasurableSet (Vext p H) := isClosed_closure.isOpen_compl.measurableSet
  have hind : (fun x => vecEuclideanNorm (vecIndicator (Vext p H) G x)) =
      (Vext p H).indicator (fun x => vecEuclideanNorm (G x)) := by
    funext x
    by_cases hx : x ∈ Vext p H
    · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
    · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx,
        vecEuclideanNorm_eq_zero_iff.mpr rfl]
  have hn : AEStronglyMeasurable (fun x => vecEuclideanNorm (G x)) (volume.restrict W) :=
    continuous_vecEuclideanNorm.comp_aestronglyMeasurable hG
  unfold vecLpNorm
  rw [hind]
  have h1 : eLpNorm (fun x => vecEuclideanNorm (G x)) q
        (volume.restrict (W \ obstacleSet (holeBalls p H))) ≤
      eLpNorm ((Vext p H).indicator fun x => vecEuclideanNorm (G x)) q
        (volume.restrict (W \ obstacleSet (holeBalls p H))) := by
    refine (eLpNorm_congr_ae ?_).le
    refine (ae_restrict_iff' (hW.diff hKm)).mpr (ae_of_all _ fun x hx => ?_)
    rw [indicator_of_mem (g.vext hx.2)]
  exact h1.trans (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ sdiff_subset))

/-- **The estimate of `d_F - d̄_j`** (Section 11). -/
theorem patch_dbar_core (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ConstructionParams d)
      (ext : Set (Label d) → (Vec d → ℝ) → Vec d → ℝ), ExtSpec κ p ext → κ.Standing p →
      ∀ (n : ℕ) (H : Set (Label d)) (D : Hole d), PatchGeometry p n H D →
      ∀ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
        IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) dF DdF →
      ∀ j ∈ insert D (patchNeighbors p H D),
        eLpNorm (fun y => dF y -
              ⨍ z in clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H), dF z)
            (2 * d : ℕ) (volume.restrict
              (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H))) ≤
          ENNReal.ofReal (C * j.rootRadius) *
            vecLpNorm (2 * d : ℕ) (clearAplus j.rootCenter j.rootRadius)
              (vecIndicator (Vext p H) DdF) := by
  obtain ⟨C, hC, hosc⟩ := patch_extension_oscillation hd κ
  refine ⟨C, hC, ?_⟩
  intro p ext hExt hκ n H D g dF DdF hreg j hj
  have hR := g.radius_pos j (g.hole j hj)
  have hRD := g.radius_pos D (g.hole D (mem_insert D _))
  have hq : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  obtain ⟨u, hu, hug⟩ := patch_exists_global_w1p D.rootCenter hRD hq hreg
  have hAp : clearAplus j.rootCenter j.rootRadius ⊆
      eBall D.rootCenter (1.7 * D.rootRadius) :=
    (patch_clearAplus_sub g hj).trans (eBall_mono_radius _
      (mul_le_mul_of_nonneg_right (by norm_num) hRD.le))
  let K := obstacleSet (holeBalls p H)
  let E := clearA j.rootCenter j.rootRadius \ K
  have hEm : MeasurableSet E :=
    (patch_isOpen_annulus _ _ _).measurableSet.diff isClosed_closure.measurableSet
  have hApm : MeasurableSet (clearAplus j.rootCenter j.rootRadius) :=
    (patch_isOpen_annulus _ _ _).measurableSet
  have hE17 : E ⊆ eBall D.rootCenter (1.7 * D.rootRadius) :=
    sdiff_subset.trans ((patch_clearA_sub_clearAplus g hj).trans hAp)
  have h := hosc p ext hExt hκ n (holeBalls p H) g.fixed j.rootCenter j.rootRadius hR
    (g.small j hj) u
  have hmean : (⨍ z in E, u.toFun z) = ⨍ z in E, dF z :=
    average_congr ((ae_restrict_iff' hEm).mpr (ae_of_all _ fun x hx => hu x (hE17 hx)))
  have hlhs : eLpNorm (fun y => u.toFun y - ⨍ z in E, u.toFun z) (2 * d : ℕ)
        (volume.restrict E) =
      eLpNorm (fun y => dF y - ⨍ z in E, dF z) (2 * d : ℕ) (volume.restrict E) := by
    refine eLpNorm_congr_ae ((ae_restrict_iff' hEm).mpr (ae_of_all _ fun x hx => ?_))
    simp only [hmean, hu x (hE17 hx)]
  change eLpNorm (fun y => u.toFun y - ⨍ z in E, u.toFun z) (2 * d : ℕ) (volume.restrict E) ≤
    ENNReal.ofReal (C * j.rootRadius) *
      vecLpNorm (2 * d : ℕ) (clearAplus j.rootCenter j.rootRadius \ K) u.grad at h
  rw [hlhs] at h
  refine h.trans (mul_le_mul_right ?_ _)
  have hgm : AEStronglyMeasurable DdF
      (volume.restrict (clearAplus j.rootCenter j.rootRadius)) := by
    refine (aemeasurable_pi_iff.mpr fun i => ?_).aestronglyMeasurable
    have h1 := ((u.gradMemLp i).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono_set volume (subset_univ
        (clearAplus j.rootCenter j.rootRadius)))).aemeasurable
    refine h1.congr ((ae_restrict_iff' hApm).mpr (ae_of_all _ fun x hx => ?_))
    simp only [hug x (hAp hx)]
  have he : vecLpNorm (2 * d : ℕ) (clearAplus j.rootCenter j.rootRadius \ K) u.grad =
      vecLpNorm (2 * d : ℕ) (clearAplus j.rootCenter j.rootRadius \ K) DdF := by
    refine eLpNorm_congr_ae ((ae_restrict_iff' (hApm.diff isClosed_closure.measurableSet)).mpr
      (ae_of_all _ fun x hx => ?_))
    simp only [hug x (hAp hx.1)]
  rw [he]
  exact patch_norm_off_obstacle_le g hApm hgm _

end IsotropicDrift.Foundations.PatchBounds
