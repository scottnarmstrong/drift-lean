/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Proofs.UpdateBounds.AverageBound
import IsotropicDrift.Foundations.PatchCore.CutoffGeometry
import IsotropicDrift.Foundations.PatchCore.CutoffSupport
import IsotropicDrift.Foundations.PatchCore.HoleGeometry
import IsotropicDrift.Foundations.PatchCore.WeightGeometry
import IsotropicDrift.Foundations.PatchCore.WeightIdentities
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# `p.update`, Step 2: the sup bound of the scalar of the compact correction (Section 11)

In the correction formula `e.patch` (Section 11), `w = v + Π χ d_F + Σ_{D'} χ(x_{D'}) ω_{D'} d̄_{D'}`:
`d_F` and its means carry nonnegative weights of sum `χ ≤ 1`, so
`‖w‖_∞ ≤ ‖v‖_∞ + ‖d_F‖_{L^∞(B_{1.8})}` (Section 11).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

/-- `‖w‖_∞ ≤ ‖v‖_∞ + ‖d_F‖_{L^∞(B_{1.8 R}(x_D))}` for the scalar of the compact correction. -/
theorem patch_out_w_sup (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (H : Set (Label d)),
        IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      ∀ (kit : Kit d) (tr : ℕ) (c : Vec d → Mat d) (F : Vec d → Vec d)
        (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d) (out : PatchOut d),
        IsPatchOut p kit n H tr D c F v Dv ξ out →
        ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
          IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius)) (fun x => (c x).transpose)
            (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
          (∀ (Av B : ℝ), 0 ≤ B → (∀ᵐ x ∂volume, |v x| ≤ Av) →
            (∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)), |dF x| ≤ B) →
            ∀ᵐ x ∂volume, |out.w x| ≤ Av + B) ∧
          (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.41 * D.rootRadius) → out.w x = 0) := by
  classical
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holeCutoff_tsupport_subset hd)
      (ForHierarchyScales.and (hole_gen_lt_and_radius_le_of_meets_patch_ball hd)
        (ForHierarchyScales.and (neighbor_ball_subset_of_meets_patch_ball hd)
          (ForHierarchyScales.and (patch_neighbors_finite hd)
            (ForHierarchyScales.and (patch_same_generation_disjoint_support hd)
              (holeCutoff_eqOn_tsupport_lower hd)))))))
  intro K α S ⟨hRoots, hSupp, hNear, hNb, hFin, hDisj, hLower⟩ E η Lam n H hH D hD p
    kit tr c F v Dv ξ out hout
  let I : Set (Hole d) := {i ∈ holeSet H | i ≠ D ∧
    (i.carrier ∩ eBall D.rootCenter (1.4 * D.rootRadius)).Nonempty}
  have hI : I.Finite := hFin n H hH D hD
  let χ := holeCutoff p H D
  let P := fun x => ∏ᶠ i ∈ I, (1 - holeCutoff p H i x)
  let ω := fun (i : Hole d) x => holeCutoff p H i x *
    ∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j), (1 - holeCutoff p H j x)
  obtain ⟨hData, dF, DdF, Dχ, Dω, hsol, _, _, _, hEval⟩ := hout
  let dbar := fun (i : Hole d) => ⨍ x in clearA i.rootCenter i.rootRadius \ obstacleSet (holeBalls p H), dF x
  have hw : out.w =ᵐ[volume] (fun x => v x + P x * χ x * dF x +
      ∑ᶠ i ∈ I, χ i.rootCenter * ω i x * dbar i) := hEval.1
  have hR (i : Hole d) (hi : i ∈ holeSet H) : 0 < i.rootRadius := by
    obtain ⟨⟨β, hβ, _, hr, _⟩, _⟩ := hRoots n H hH i hi
    rw [hr]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  have hR₀ := hR D hD
  refine ⟨dF, DdF, hsol, ?_, ?_⟩
  swap
  · obtain ⟨T, _, hTD, hvOutside⟩ := hData.2.2.2.2.2.1
    filter_upwards [hw, hvOutside] with x hx hvOut hOff
    have hv : v x = 0 := (hvOut fun h => hOff (eBall_mono_radius _
      (mul_le_mul_of_nonneg_right (by norm_num) (hR D hD).le)
      ((hRoots n H hH D hD).2.2.2 (hTD h)))).1
    have hχ : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hOff (eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) (hR D hD).le)
        (hSupp E η Lam n H hH D hD h))
    rw [hx, hv, hχ, mul_zero, zero_mul, zero_add, zero_add,
      finsum_mem_eq_finite_toFinset_sum _ hI]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := hI.mem_toFinset.mp hi
    have hζ : holeCutoff p H i x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hOff ((hNb n H hH D hD i hi'.1 hi'.2.1 hi'.2.2).2
        (eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) (hR i hi'.1).le)
          (hSupp E η Lam n H hH i hi'.1 h)))
    have hω0 : ω i x = 0 := by simp only [ω, hζ, zero_mul]
    rw [hω0, mul_zero, zero_mul]
  intro Av B hB hv hdF
  have hball : MeasurableSet (eBall D.rootCenter (1.8 * D.rootRadius)) :=
    (Foundations.HarnackCore.isOpen_eBall _ (by linarith only [hR₀])).measurableSet
  have hdF' : ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.8 * D.rootRadius) → |dF x| ≤ B :=
    (ae_restrict_iff' hball).mp hdF
  have hIgen (i : Hole d) (hi : i ∈ I) : holeGen p H i < holeGen p H D := by
    have hsub := eBall_mono_radius D.rootCenter
      (mul_le_mul_of_nonneg_right (by norm_num : (1.4 : ℝ) ≤ 2.2) hR₀.le)
    obtain ⟨x, hxi, hx⟩ := hi.2.2
    exact (hNear n H hH D hD i hi.1 hi.2.1 ⟨x, hxi, hsub hx⟩).1
  -- the means of `d_F`
  have hdbar (i : Hole d) (hi : i ∈ I) : |dbar i| ≤ B := by
    have hRi := hR i hi.1
    have hsubball : clearA i.rootCenter i.rootRadius \ obstacleSet (holeBalls p H) ⊆
        eBall D.rootCenter (1.8 * D.rootRadius) := by
      intro y hy
      have hy1 : vecEuclideanNorm (y - i.rootCenter) < 1.60 * i.rootRadius := hy.1.2
      have hyi : y ∈ eBall i.rootCenter (1.7 * i.rootRadius) := by
        show vecEuclideanNorm (y - i.rootCenter) < 1.7 * i.rootRadius
        linarith only [hy1, hRi]
      have h141 := (hNb n H hH D hD i hi.1 hi.2.1 hi.2.2).2 hyi
      exact eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR₀.le) h141
    refine abs_setAverage_le hB ?_ (ae_restrict_of_ae_restrict_of_subset hsubball hdF)
    refine lt_of_le_of_lt (measure_mono (hsubball.trans Set.Subset.rfl)) ?_
    exact lt_top_iff_ne_top.mpr
      (Foundations.HarnackCore.volume_eBall_ne_top _ (by linarith only [hR₀]))
  have hconst (i : Hole d) (hi : i ∈ I) :
      EqOn (holeCutoff p H D) (fun _ => holeCutoff p H D i.rootCenter)
        (tsupport (holeCutoff p H i)) :=
    hLower E η Lam n H hH i hi.1 D (hIgen i hi)
  have hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → holeGen p H i = holeGen p H j →
      Disjoint (tsupport (holeCutoff p H i)) (tsupport (holeCutoff p H j)) :=
    fun i hi j hj hij hg => hDisj E η Lam n H hH i hi.1 j hj.1 hij.symm hg.symm
  filter_upwards [hw, hv, hdF'] with x hx hvx hdFx
  obtain ⟨⟨hP0, hω0⟩, hPeq⟩ := patch_generation_weight_identities (p := p) (H := H) hI hdis x
  have hχ01 := holeCutoff_nonneg_le_one (p := p) (H := H) (D := D) x
  have hmul (i : Hole d) (hi : i ∈ I) : χ x * ω i x = χ i.rootCenter * ω i x :=
    patch_mul_generation_weight (hconst i hi) x
  have hterm1 : |P x * χ x * dF x| ≤ P x * χ x * B := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hP0 hχ01.1)]
    by_cases h0 : holeCutoff p H D x = 0
    · simp only [h0, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hP0 hχ01.1) hB
    · have hxs : x ∈ tsupport χ := subset_tsupport _ h0
      have hxb : x ∈ eBall D.rootCenter (1.8 * D.rootRadius) :=
        eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR₀.le)
          (hSupp E η Lam n H hH D hD hxs)
      exact mul_le_mul_of_nonneg_left (hdFx hxb) (mul_nonneg hP0 hχ01.1)
  have hχc (i : Hole d) : 0 ≤ χ i.rootCenter :=
    (holeCutoff_nonneg_le_one (p := p) (H := H) (D := D) i.rootCenter).1
  have hsum : |∑ᶠ i ∈ I, χ i.rootCenter * ω i x * dbar i| ≤ χ x * (∑ᶠ i ∈ I, ω i x) * B := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hI, finsum_mem_eq_finite_toFinset_sum _ hI,
      Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hi' := hI.mem_toFinset.mp hi
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hχc i) (hω0 i hi')), ← hmul i hi']
    exact mul_le_mul_of_nonneg_left (hdbar i hi') (mul_nonneg hχ01.1 (hω0 i hi'))
  have hident : P x * χ x * B + χ x * (∑ᶠ i ∈ I, ω i x) * B = χ x * B := by
    have : P x = 1 - ∑ᶠ i ∈ I, ω i x := hPeq
    rw [this]
    ring
  rw [hx]
  calc |v x + P x * χ x * dF x + ∑ᶠ i ∈ I, χ i.rootCenter * ω i x * dbar i|
      ≤ |v x| + |P x * χ x * dF x| + |∑ᶠ i ∈ I, χ i.rootCenter * ω i x * dbar i| := by
        refine (abs_add_le _ _).trans ?_
        exact add_le_add_left (abs_add_le _ _) _ |>.trans_eq (by ring)
    _ ≤ Av + (P x * χ x * B + χ x * (∑ᶠ i ∈ I, ω i x) * B) := by linarith only [hvx, hterm1, hsum]
    _ = Av + χ x * B := by rw [hident]
    _ ≤ Av + B := by nlinarith only [hχ01.2, hB]

end IsotropicDrift.Foundations.PatchCore

end
