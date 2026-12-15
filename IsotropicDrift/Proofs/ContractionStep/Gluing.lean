/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContractionStep.Tiles
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.SubadditiveMatrix
import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
import IsotropicDrift.Foundations.DriftLimit.CubeTiling

/-! # Coefficient agreement and subadditivity in Section 10 -/

public section

open Set MeasureTheory Matrix

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem detector_meets_child_frontier {B Q W : Set (PDE.Vec d)}
    (hB : IsPreconnected B) (hQ : IsOpen Q) (hW : IsOpen W) (hQW : Q ⊆ W)
    (hBQ : (B ∩ Q).Nonempty) (hBW : (B ∩ frontier W).Nonempty) :
    (B ∩ frontier Q).Nonempty := by
  by_contra h
  have hsub : B ⊆ Q := hB.subset_of_closure_inter_subset hQ hBQ (by
    rintro x ⟨hxC, hxB⟩
    by_contra hxQ
    exact h ⟨x, hxB, by rw [frontier, hQ.interior_eq]; exact ⟨hxC, hxQ⟩⟩)
  obtain ⟨x, hxB, hxF⟩ := hBW
  rw [frontier, hW.interior_eq] at hxF
  exact hxF.2 (hQW (hsub hxB))

/-- Away from the strip of width `b` around the child frontier, the parent
and child coefficients agree. Pending material is identical in both
coefficients, so this comparison only needs the detector and material sizes. -/
theorem cubeCoeff_eqOn_away_child_frontier (K : DimensionalConstants d)
    (D : Set (Hole d)) (st : State d) (ω : Realization d) (σ b : ℝ)
    {Q W : Set (PDE.Vec d)} (hQ : IsOpen Q) (hW : IsOpen W) (hQW : Q ⊆ W)
    (hr : ∀ β ∈ st.labels, 0 < β.radius)
    (hb : ∀ β ∈ st.labels, K.rSep * β.radius + 4 * (cRad d * β.radius) ≤ b) :
    EqOn (cubeCoeff K D st ω σ W) (cubeCoeff K D st ω σ Q)
      {x ∈ Q | ∀ y ∈ frontier Q, b ≤ dist x y} := by
  classical
  rintro x ⟨hxQ, hxFar⟩
  have hmaterial (β : Label d) (hβ : β ∈ st.labels)
      (hxB : x ∈ eBall β.center (4 * (cRad d * β.radius))) :
      ¬ (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty := by
    rintro ⟨y, hyB, hyF⟩
    have ht := PDE.vecEuclideanNorm_add_le (x - β.center) (β.center - y)
    rw [sub_add_sub_cancel, PDE.vecEuclideanNorm_sub_comm β.center y] at ht
    have hd := (PDE.norm_le_vecEuclideanNorm (x - y)).trans ht
    rw [← dist_eq_norm] at hd
    exact (not_lt_of_ge (hxFar y hyF))
      (hd.trans_lt ((add_lt_add hxB hyB).trans_le (by rw [add_comm]; exact hb β hβ)))
  have hparent (β : Label d) (hβ : β ∈ st.labels)
      (hxB : x ∈ eBall β.center (4 * (cRad d * β.radius))) :
      ¬ (eBall β.center (K.rSep * β.radius) ∩ frontier W).Nonempty := by
    intro h
    have hrad : 0 < cRad d := by unfold cRad; positivity
    have hsep : 0 < K.rSep := (mul_pos (by norm_num) hrad).trans_le K.rSep_ge
    have hsubrad : 4 * (cRad d * β.radius) ≤ K.rSep * β.radius := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((show 4 * cRad d ≤ 24 * cRad d by
        linarith only [hrad]).trans K.rSep_ge) (hr β hβ).le
    exact hmaterial β hβ hxB
      (detector_meets_child_frontier
        (ConstitutiveCore.isPreconnected_eBall _ (mul_pos hsep (hr β hβ)))
        hQ hW hQW ⟨x, hxB.trans_le hsubrad, hxQ⟩ h)
  unfold cubeCoeff faceModified
  rw [ite_eq_right, ite_eq_right]
  · intro hm
    obtain ⟨β, hβ, hdet, _, hmat⟩ := by simpa only [mem_iUnion] using hm
    exact hmaterial β hβ hmat hdet
  · intro hm
    obtain ⟨β, hβ, hdet, _, hmat⟩ := by simpa only [mem_iUnion] using hm
    exact hparent β hβ hmat hdet

private theorem coarseGrainedMatrix_congr {U : Set (PDE.Vec d)} (hU : MeasurableSet U)
    {a c : PDE.Vec d → PDE.Mat d} (heq : EqOn a c U) {A : Mat2 d}
    (hA : IsCoarseGrainedMatrix U a A) : IsCoarseGrainedMatrix U c A := by
  refine ⟨hA.1, fun p q => ?_⟩
  have hE (X Y : PDE.Vec d → PDE.Vec d) : cgEnergy U a X Y = cgEnergy U c X Y := by
    unfold cgEnergy
    apply setAverage_congr_fun hU
    exact Filter.Eventually.of_forall fun x hx => by rw [heq hx]
  simpa only [← hE] using hA.2 p q

/-- Step 1, second inequality of (Section 10), specialized to the contraction
tiling. The parent coefficient agrees with the individual tile coefficients
on their interiors. -/
theorem coarseGrained_le_contrTiles (p : ConstructionParams d) (n : ℕ) (y : PDE.Vec d)
    (c : PDE.Vec d → PDE.Mat d) (cs : (Fin d → ℤ) → PDE.Vec d → PDE.Mat d)
    (A : Mat2 d) (As : (Fin d → ℤ) → Mat2 d)
    (hc : IsCGData (cube y (p.S.r (n + 1))) c)
    (hA : IsCoarseGrainedMatrix (cube y (p.S.r (n + 1))) c A)
    (hcs : ∀ j ∈ contrTiles p n,
      let V := cube (y + contrSide p n • latticePoint j) (contrSide p n)
      EqOn (cs j) c V ∧ IsCoarseGrainedMatrix V (cs j) (As j)) :
    LoewnerLE A ((contrSide p n / p.S.r (n + 1)) ^ d • ∑ j ∈ contrTiles p n, As j) := by
  let U := cube y (p.S.r (n + 1))
  let V (j : ↥(contrTiles p n)) := cube (y + contrSide p n • latticePoint j.val) (contrSide p n)
  obtain ⟨hU, hUb, μ, M, hell⟩ := isCGData_iff_exists_ellipticOn.mp hc
  obtain ⟨hsub, hdisj, hcover⟩ := contrTiles_partition p n y
  have hVo (j : ↥(contrTiles p n)) : IsOpen (V j) := DriftLimit.isOpen_cube _ _
  have hfull : volume (U \ ⋃ j, V j) = 0 := by
    have heq : (⋃ j, V j) = ⋃ j ∈ contrTiles p n,
        cube (y + contrSide p n • latticePoint j) (contrSide p n) := by
      ext x
      simp only [mem_iUnion, Subtype.exists, V, exists_prop]
    rw [heq]
    exact hcover
  have hh := coarseGrained_le_sum_posSemidef (V := V) hU hUb hell hVo
    (fun j => hsub j.val j.property)
    (fun i j hij => hdisj i.property j.property (fun he => hij (Subtype.ext he))) hfull
    ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hA)
    (fun j => (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp
      (coarseGrainedMatrix_congr (hVo j).measurableSet (hcs j j.property).1 (hcs j j.property).2))
  have hH : 0 ≤ contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  have hT : 0 ≤ p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  have hw (j : ↥(contrTiles p n)) : volume.real (V j) / volume.real U =
      (contrSide p n / p.S.r (n + 1)) ^ d := by
    simp only [V, U, Measure.real, DriftLimit.volume_cube, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hH, ENNReal.toReal_ofReal hT, div_pow]
  change ((∑ j, (volume.real (V j) / volume.real U) • As j.val) - A).PosSemidef at hh
  simp_rw [hw] at hh
  rw [← Finset.smul_sum, Finset.sum_coe_sort] at hh
  intro v
  have hv := quadratic_of_posSemidef hh v
  rwa [sub_mulVec, dotProduct_sub, sub_nonneg] at hv

end IsotropicDrift.Construction
