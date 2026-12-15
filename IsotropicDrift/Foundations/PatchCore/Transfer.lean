/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Foundations.PatchCore.DirichletRegular
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.RoughGradient.Embedding

/-!
# Every solution of the patch equation has the regularity and bound of the constructed one

Uniqueness (Lax–Milgram, Section 11) identifies the solution `d_F` that occurs in the compact
correction with the regular, bounded solution of Section 11, so the maximum bound and the local
`W^{1,2d}` regularity hold for it.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

/-- Local Sobolev regularity with gradient is invariant under a.e. changes of the representatives. -/
theorem isW1pLocOnWithGrad_congr_ae {U : Set (Vec d)} {q : ℝ≥0∞} {u v : Vec d → ℝ}
    {Du Dv : Vec d → Vec d} (h : IsW1pLocOnWithGrad U q u Du)
    (hu : u =ᵐ[volume.restrict U] v) (hg : Du =ᵐ[volume.restrict U] Dv) :
    IsW1pLocOnWithGrad U q v Dv := by
  obtain ⟨hloc, hw, hK⟩ := h
  refine ⟨?_, SobolevAdapt.hasWeakGradientOn_congr_ae hw hu hg, ?_⟩
  · intro V hV hc hVU
    obtain ⟨w, hw⟩ := hloc V hV hc hVU
    refine ⟨w, hw.trans ?_⟩
    exact ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVU) hu
  · intro K hKc hKU i
    refine (hK K hKc hKU i).ae_eq ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU hg] with x hx
    rw [hx]

private theorem patch_eBall_bounded (x : Vec d) (r : ℝ) : Bornology.IsBounded (eBall x r) :=
  (Metric.isBounded_ball (x := x) (r := r)).subset (fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt hy)

/-- The regularity and the maximum bound of Section 11 hold for every representative-level
zero-trace solution of the patch equation (in particular for the `d_F` of `IsPatchOut`). -/
theorem patch_dF_facts (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 < C ∧ ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam C₀ : ℝ), 1 ≤ C₀ →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      κ.Standing p →
      ∀ ext : Set (Label d) → (Vec d → ℝ) → Vec d → ℝ, ExtSpec κ p ext →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C₀ n H tr D a ρ Dρ h Dh →
      ∀ F : Vec d → Vec d, VecMemLp (2 * d : ℕ) D.carrier F →
      ∀ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF →
        IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) dF DdF ∧
        ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) *
            eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) ≤
          ENNReal.ofReal (C * C₀ * S.r n ^ (K.delta1 α)) * vecLpNorm (2 * d : ℕ) D.carrier F := by
  obtain ⟨C, hC, hreg⟩ := patch_dirichlet_regular_of_hierarchy hd κ
  refine ⟨C, hC, ?_⟩
  apply ForHierarchyScales.mono hreg
  intro K α S hS E η Lam C₀ hC₀ n H hH D hD tr htr p hκ ext hExt a ρ Dρ h Dh hp F hF dF DdF hsol
  obtain ⟨u, hu, hloc, hbound⟩ := hS E η Lam C₀ hC₀ n H hH D hD tr htr hκ ext hExt a ρ Dρ h Dh hp F hF
  classical
  have hB := patch_eBall_bounded D.rootCenter (1.8 * D.rootRadius)
  have : IsFiniteMeasure (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) :=
    isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hDm : MeasurableSet D.carrier := by
    have hu : IsOpen (ballsUnion (obstacleBalls 2.50 (holeList H))) :=
      isOpen_iUnion fun Q => isOpen_iUnion fun _ =>
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const
    obtain ⟨x, _, he⟩ := hD.1
    rw [← he]
    exact hu.connectedComponentIn.measurableSet
  have hFI : MemVectorL2On (eBall D.rootCenter (1.8 * D.rootRadius)) (vecIndicator D.carrier F) := by
    intro i
    have hI : MemLp (D.carrier.indicator (fun x => F x i)) (2 * d : ℕ) volume :=
      (memLp_indicator_iff_restrict hDm).mpr (hF i)
    have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 2 ≤ 2 * d by omega)
    apply ((hI.mono_measure Measure.restrict_le_self).mono_exponent hq).ae_eq
    exact ae_of_all _ fun x => by
      change D.carrier.indicator (fun y => F y i) x = vecIndicator D.carrier F x i
      by_cases hx : x ∈ D.carrier
      · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
      · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]
  obtain ⟨μ, M, hμ, hA⟩ := patch_coeff_transpose_boundedCoercive hp
  obtain ⟨h1, h2⟩ := patch_dirichlet_unique hd (eBall_isOpen _ _) hB hμ hA hFI hu hsol
  refine ⟨isW1pLocOnWithGrad_congr_ae hloc h1 h2, ?_⟩
  refine le_trans (mul_le_mul_right (eLpNorm_congr_ae h1.symm).le _) hbound
