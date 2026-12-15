/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Geometry
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.Transfer
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The setting of the compact correction on one hole

The facts about the coefficient, the Dirichlet problem for `d_F` (Section 11) and
the operators of the kit which the proof of `l.patch` (Section 11) uses, derived from the
hypotheses of the lemma.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE PatchCore RoughDrift

variable {d : ℕ}

/-- The facts used in the proof of `l.patch` at the hole `D` for the coefficient `c`. Every field
is derived from the hypotheses of the lemma in `patch_ctx`. -/
structure PatchCtx (κ : KitConstants d) (p : ConstructionParams d) (kit : Kit d) (n : ℕ)
    (H : Set (Label d)) (tr : ℕ) (D : Hole d) (c : Vec d → Mat d) : Prop where
  geom : PatchGeom κ p n H tr D
  lift : LiftSpec κ p kit.lift
  sweep : SweepSpec κ p kit.sweepQ kit.sweepTheta
  coeff : ∃ μ M : ℝ, 0 < μ ∧ IsBoundedCoercive (fun x => (c x).transpose)
    (eBall D.rootCenter (1.8 * D.rootRadius)) μ M
  solve : ∀ F : Vec d → Vec d, VecMemLp (2 * d : ℕ) D.carrier F →
    ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (c x).transpose) (vecIndicator D.carrier F)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF
  regular : ∀ F : Vec d → Vec d, VecMemLp (2 * d : ℕ) D.carrier F →
    ∀ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (c x).transpose) (vecIndicator D.carrier F)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF →
      IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) dF DdF ∧
        MemLp dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)))

/-- The setting holds under the hypotheses of `l.patch`, for any floor constant `C₀ ≥ 1`, for all
sufficiently small constants and large scales. -/
theorem patch_ctx (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam C₀ : ℝ), 1 ≤ C₀ →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      ∀ kit : Kit d, KitSpec κ p kit →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C₀ n H tr D a ρ Dρ h Dh →
        PatchCtx κ p kit n H tr D (gaugedCoeff a ρ h) := by
  obtain ⟨C, _, hfacts⟩ := patch_dF_facts hd κ
  apply ForHierarchyScales.mono (ForHierarchyScales.and (patch_geom hd κ) hfacts)
  intro K α S ⟨hgeom, hfacts⟩ E η Lam C₀ hC₀ n H hH D hD tr htr p kit hkit a ρ Dρ h Dh hp
  have G := hgeom E η Lam n H hH D hD tr htr
  refine
    { geom := G
      lift := hkit.1
      sweep := hkit.2.2.2.2.2.1
      coeff := patch_coeff_transpose_boundedCoercive hp
      solve := fun F hF => ?_
      regular := fun F hF dF DdF hsol => ?_ }
  · obtain ⟨w, hw⟩ := exists_patch_dirichlet_solution_of_patchHyp hd hD hp F hF
    exact ⟨w, w.grad, hw⟩
  · have hreg := hfacts E η Lam C₀ hC₀ n H hH D hD tr htr G.standing kit.ext hkit.2.1
      a ρ Dρ h Dh hp F hF dF DdF hsol
    refine ⟨hreg.1, ?_⟩
    have hR := G.radius_pos D hD
    have hfin : vecLpNorm (2 * d : ℕ) D.carrier F < ⊤ := by
      have hm : MemLp (fun x => vecEuclideanNorm (F x)) (2 * d : ℕ)
          (volume.restrict D.carrier) := by
        have hF' : MemLp F (2 * d : ℕ) (volume.restrict D.carrier) := memLp_pi_iff.mpr hF
        refine MemLp.of_le_mul (c := Real.sqrt d) hF'.norm
          (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hF'.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), norm_norm]
        exact vecEuclideanNorm_le_sqrt_natCast_mul_norm (F x)
      exact hm.eLpNorm_lt_top
    have hlt : ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) *
        eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) < ⊤ :=
      hreg.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
    have hpos : ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact Real.rpow_pos_of_pos hR _
    exact ENNReal.lt_top_of_mul_ne_top_right hlt.ne hpos

end IsotropicDrift.Foundations.PatchA
