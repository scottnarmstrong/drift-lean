/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchB.SupAux
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Foundations.PatchCore.CutoffGeometry
import IsotropicDrift.Foundations.PatchCore.CutoffSupport
import IsotropicDrift.Foundations.PatchCore.HoleGeometry
import IsotropicDrift.Foundations.PatchCore.Masks
import IsotropicDrift.Foundations.PatchCore.WeightGeometry
import IsotropicDrift.Foundations.PatchCore.WeightIdentities
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The maximum bound of `w` by `d_F` (Section 11)
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.PatchB

open Construction PDE IsotropicDrift.Foundations.PatchCore

variable {d : ℕ}

/-- For data `(F, 0, 0)`, the scalar `w` of the compact correction is bounded by `‖d_F‖_∞`:
`|w| ≤ χ ‖d_F‖_∞` as `Π_D χ + Σ_i χ(x_i) ω_i = χ ≤ 1` (Section 11). -/
theorem patch_b_sup (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (H : Set (Label d)),
        IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      ∀ (kit : Kit d) (tr : ℕ) (c : Vec d → Mat d) (F : Vec d → Vec d) (out : PatchOut d),
        IsPatchOut p kit n H tr D c F (fun _ => 0) (fun _ => 0) (fun _ => 0) out →
        AEStronglyMeasurable out.w volume →
        ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
          IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius)) (fun x => (c x).transpose)
            (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
          eLpNorm out.w ⊤ volume ≤
            eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) := by
  classical
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holes_are_components hd)
      (ForHierarchyScales.and (holeCutoff_tsupport_subset hd)
        (ForHierarchyScales.and (holeCutoff_eqOn_holes hd)
          (ForHierarchyScales.and (hole_gen_lt_and_radius_le_of_meets_patch_ball hd)
            (ForHierarchyScales.and (neighbor_ball_subset_of_meets_patch_ball hd)
              (ForHierarchyScales.and (patch_neighbors_finite hd)
                (ForHierarchyScales.and (patch_same_generation_disjoint_support hd)
                  (holeCutoff_eqOn_tsupport_lower hd)))))))))
  intro K α S ⟨hRoots, hComp, hSupp, hCut, hNear, hNb, hFin, hDis, hLow⟩ E η Lam n H hH D hD p
    kit tr c F out hout hmeas
  let I : Set (Hole d) := {i ∈ holeSet H | i ≠ D ∧
    (i.carrier ∩ eBall D.rootCenter (1.4 * D.rootRadius)).Nonempty}
  have hI : I.Finite := hFin n H hH D hD
  let χ := holeCutoff p H D
  let P := fun x => ∏ᶠ i ∈ I, (1 - holeCutoff p H i x)
  let ω := fun (i : Hole d) x => holeCutoff p H i x *
    ∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j), (1 - holeCutoff p H j x)
  obtain ⟨hData, dF, DdF, Dχ, Dω, hsol, _, _, _, hEval⟩ := hout
  refine ⟨dF, DdF, hsol, ?_⟩
  let dbar := fun (i : Hole d) => ⨍ x in clearA i.rootCenter i.rootRadius \ obstacleSet (holeBalls p H), dF x
  have hw : out.w =ᵐ[volume] (fun x => (fun _ => (0 : ℝ)) x + P x * χ x * dF x +
      ∑ᶠ i ∈ I, χ i.rootCenter * ω i x * dbar i) := hEval.1
  have hR (i : Hole d) (hi : i ∈ holeSet H) : 0 < i.rootRadius := by
    obtain ⟨⟨β, hβ, _, hr, _⟩, _⟩ := hRoots n H hH i hi
    rw [hr]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  have hR₀ := hR D hD
  have hIgen (i : Hole d) (hi : i ∈ I) : holeGen p H i < holeGen p H D := by
    have hsub := eBall_mono_radius D.rootCenter
      (mul_le_mul_of_nonneg_right (by norm_num : (1.4 : ℝ) ≤ 2.2) hR₀.le)
    obtain ⟨x, hxi, hx⟩ := hi.2.2
    exact (hNear n H hH D hD i hi.1 hi.2.1 ⟨x, hxi, hsub hx⟩).1
  have hIB (i : Hole d) (hi : i ∈ I) :
      eBall i.rootCenter (1.7 * i.rootRadius) ⊆ eBall D.rootCenter (1.41 * D.rootRadius) :=
    (hNb n H hH D hD i hi.1 hi.2.1 hi.2.2).2
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  have hB1 : eBall D.rootCenter (1.41 * D.rootRadius) ⊆ B :=
    eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR₀.le)
  by_cases hN : eLpNorm dF ⊤ (volume.restrict B) = ⊤
  · rw [hN]; exact le_top
  set M := (eLpNorm dF ⊤ (volume.restrict B)).toReal with hMdef
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hMN : eLpNorm dF ⊤ (volume.restrict B) = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal hN).symm
  have hdF : ∀ᵐ x ∂volume.restrict B, ‖dF x‖ ≤ M := by
    filter_upwards [enorm_ae_le_eLpNormEssSup dF (volume.restrict B)] with x hx
    rw [← eLpNorm_exponent_top hsol.2.2.2.1.aestronglyMeasurable, hMN, ← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff hM0).mp hx
  have hdF' : ∀ᵐ x ∂volume, x ∈ B → ‖dF x‖ ≤ M :=
    (ae_restrict_iff' (eBall_isOpen _ _).measurableSet).mp hdF
  have hdbar (i : Hole d) (hi : i ∈ I) : ‖dbar i‖ ≤ M := by
    apply norm_setAverage_le_of_ae_bound hM0
    refine ae_mono (Measure.restrict_mono ?_ le_rfl) hdF
    intro x hx
    have hx1 : x ∈ eBall i.rootCenter (1.7 * i.rootRadius) := by
      have := hx.1
      obtain ⟨_, h2⟩ := this
      exact eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) (hR i hi.1).le) h2
    exact hB1 (hIB i hi hx1)
  have hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → holeGen p H i = holeGen p H j →
      Disjoint (tsupport (holeCutoff p H i)) (tsupport (holeCutoff p H j)) :=
    fun i hi j hj hne hg => hDis E η Lam n H hH i hi.1 j hj.1 hne.symm hg.symm
  have hconst : ∀ i ∈ I, EqOn (holeCutoff p H D)
      (fun _ => holeCutoff p H D i.rootCenter) (tsupport (holeCutoff p H i)) :=
    fun i hi => hLow E η Lam n H hH i hi.1 D (hIgen i hi)
  have hW (j : Hole d) (hj : j ∈ holeSet H) (hjw : ∀ {x}, x ∈ tsupport (holeCutoff p H j) →
      x ∈ eBall D.rootCenter (1.41 * D.rootRadius)) (x : Vec d)
      (hx : x ∉ eBall D.rootCenter (1.41 * D.rootRadius)) : holeCutoff p H j x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hjw h)
  have hbound : ∀ᵐ x ∂volume, ‖out.w x‖ ≤ M :=
    patch_w_ae_bound hI hdis hconst hM0 (W := eBall D.rootCenter (1.41 * D.rootRadius))
      (hdF'.mono fun x hx hxW => hx (hB1 hxW)) hdbar
      (hW D hD (fun h => eBall_mono_radius _
        (mul_le_mul_of_nonneg_right (by norm_num) hR₀.le) (hSupp E η Lam n H hH D hD h)))
      (fun i hi => hW i hi.1 (fun h => hIB i hi (eBall_mono_radius _
        (mul_le_mul_of_nonneg_right (by norm_num) (hR i hi.1).le)
        (hSupp E η Lam n H hH i hi.1 h))))
      (hw.mono fun x hx => hx.trans (by simp only [P, χ, ω, zero_add]))
  have := eLpNormEssSup_le_of_ae_bound hbound
  rw [eLpNorm_exponent_top hmeas, hMN]
  exact this

end IsotropicDrift.Foundations.PatchB

end
