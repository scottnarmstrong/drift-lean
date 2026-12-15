/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.PatchCore.DirichletMaximum
import IsotropicDrift.Foundations.PatchCore.LocalRegularity
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The regular bounded patch solve

The solution in Section 11 has both the maximum estimate and the
local (W^{1,2d}) regularity established in Section 11.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

private theorem patch_small_c0_eventually (c₂ : ℝ) (hc₂ : 0 < c₂) :
    ForHierarchyScales d fun K _ _ => Real.sqrt K.c0 ≤ c₂ / 8 := by
  have hpos : 0 < c₂ / 8 := by positivity
  have hsm : ∀ᶠ c0 : ℝ in 𝓝[>] 0, c0 < (c₂ / 8) ^ 2 :=
    (gt_mem_nhds (show (0 : ℝ) < (c₂ / 8) ^ 2 from pow_pos hpos _)).filter_mono inf_le_left
  unfold ForHierarchyScales EventuallyDim
  refine Eventually.of_forall fun γA => Eventually.of_forall fun cEff =>
    Eventually.of_forall fun rSep => Eventually.of_forall fun cShell =>
    Eventually.of_forall fun cB => Eventually.of_forall fun cCap =>
    Eventually.of_forall fun cDep => ?_
  filter_upwards [hsm] with c0 hc0
  intro K _ _ _ _ hK E _ _ _ α _ _
  unfold EventuallyScales
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ S _ => ?_
  rw [hK]
  exact (Real.sqrt_le_sqrt hc0.le).trans_eq (Real.sqrt_sq hpos.le)

/-- Existence, boundedness and interior (W^{1,2d}) regularity of
(d_F) in Section 11, using p.extension(i) at exponent two. -/
theorem patch_dirichlet_regular_of_hierarchy (hd : 3 ≤ d) (κ : KitConstants d) :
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
      let B := eBall D.rootCenter (1.8 * D.rootRadius)
      ∃ u : H10Function B,
        IsDirichletSolution B (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) u u.grad ∧
        IsW1pLocOnWithGrad B (2 * d : ℕ) u u.grad ∧
        ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) * eLpNorm u.toFun ⊤ (volume.restrict B) ≤
          ENNReal.ofReal (C * C₀ * S.r n ^ (K.delta1 α)) * vecLpNorm (2 * d : ℕ) D.carrier F := by
  classical
  obtain ⟨C, hC, hmax⟩ := patch_dirichlet_maximum_of_hierarchy hd κ
  obtain ⟨c₂, hc₂, hreg⟩ := patch_dirichlet_local_regular hd
  refine ⟨C, hC, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hmax
    (ForHierarchyScales.and (hole_roots hd) (patch_small_c0_eventually c₂ hc₂)))
  intro K α S ⟨hMax, hRoots, hSmall⟩ E η Lam C₀ hC₀ n H hH D hD tr htr p hκ
    ext hExt a ρ Dρ h Dh hp F hF B
  obtain ⟨u, hsol, hbound⟩ := hMax E η Lam C₀ hC₀ n H hH D hD tr htr hκ
    ext hExt a ρ Dρ h Dh hp F hF
  obtain ⟨⟨β, hβ, _, hr, _⟩, _, _, _⟩ := hRoots n H hH D hD
  have hR : 0 < D.rootRadius := by
    rw [hr]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  have hDm : MeasurableSet D.carrier := by
    have hu : IsOpen (ballsUnion (obstacleBalls 2.50 (holeList H))) :=
      isOpen_iUnion fun Q => isOpen_iUnion fun _ =>
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
    obtain ⟨x, _, he⟩ := hD.1
    rw [← he]
    exact hu.connectedComponentIn.measurableSet
  have hFLp : VecMemLp (2 * d : ℕ) B (vecIndicator D.carrier F) := by
    intro i
    have he : (fun x => vecIndicator D.carrier F x i) =
        D.carrier.indicator (fun x => F x i) := by
      funext x
      by_cases hx : x ∈ D.carrier
      · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
      · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx, Pi.zero_apply]
    rw [he]
    exact ((memLp_indicator_iff_restrict hDm).mpr (hF i)).mono_measure Measure.restrict_le_self
  have hFfin : vecLpNorm (2 * d : ℕ) D.carrier F ≠ ⊤ :=
    (RoughGradient.memLp_vecEuclideanNorm hF).eLpNorm_ne_top
  have hRpow : ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne'
  have huTop : MemLp u.toFun ⊤ (volume.restrict B) := by
    change eLpNorm u.toFun ⊤ (volume.restrict B) < ⊤
    apply lt_top_iff_ne_top.mpr
    intro he
    rw [he, ENNReal.mul_top hRpow] at hbound
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFfin) (top_le_iff.mp hbound)
  exact ⟨u, hsol, hreg p hSmall C₀ n tr H D hR a ρ Dρ h Dh hp _ hFLp u huTop hsol, hbound⟩

end IsotropicDrift.Foundations.PatchCore
