/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.DirichletBounds
import IsotropicDrift.Foundations.PatchCore.Enlargements
import IsotropicDrift.Foundations.PatchCore.ExteriorObstacle
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The maximum estimate on the patch ball

The zero-trace solution of Section 11 satisfies the maximum estimate
of Section 11. The geometry of the deleted obstacle and the coefficient floor
are derived from the hierarchy and the chosen triple.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

/-- The estimate (R^{-1/2}|d_F|_infty le C r^{delta_1}|F|_p)
of Section 11, for the solution in Section 11. The norm on the ball equals
the whole-space norm of the zero extension. The factor `C₀` tracks the
floor constant `(2 * C₀)⁻¹` in Section 11. The input from p.extension is
`ExtSpec`, used at exponent two. -/
theorem patch_dirichlet_maximum_of_hierarchy (hd : 3 ≤ d) (κ : KitConstants d) :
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
        ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) * eLpNorm u.toFun ⊤ (volume.restrict B) ≤
          ENNReal.ofReal (C * C₀ * S.r n ^ (K.delta1 α)) * vecLpNorm (2 * d : ℕ) D.carrier F := by
  obtain ⟨C, hC, hmaximum⟩ := patch_dirichlet_maximum hd κ
  refine ⟨C, hC, ?_⟩
  have hδ : ForHierarchyScales d fun K α _ => 0 ≤ K.delta1 α := by
    apply forHierarchyScales_of_threshold 0
    intro K _ α hα _
    exact ⟨0, fun _ _ => div_nonneg (hierarchy_tau_pos hα).le (by positivity)⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (patch_enlargement_pairs hd)
      (ForHierarchyScales.and (patch_fixed_exterior_obstacle hd) hδ)))
  intro K α S ⟨hRoots, hPairs, hExterior, hδpos⟩ E η Lam C₀ hC₀ n H hH D hD tr htr p hκ
    ext hExt a ρ Dρ h Dh hp F hF
  obtain ⟨⟨β, hβ, _, hr, _⟩, _, _, hDb⟩ := hRoots n H hH D hD
  have hR : 0 < D.rootRadius := by
    rw [hr]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  obtain ⟨_, _, hUV, hVU', hU'⟩ := hPairs E η Lam n H hH D hD tr htr
  obtain ⟨Bs, hBs, hK, hdis⟩ := hExterior E η Lam n H hH D hD
  exact hmaximum p C₀ n tr H D hD hR hDb (hUV.trans (hVU'.trans hU')) hC₀
    (hierarchy_radius_one_le S n) hδpos K.cEff_le hκ Bs hBs hK hdis ext hExt a ρ Dρ h Dh hp F hF

end IsotropicDrift.Foundations.PatchCore
