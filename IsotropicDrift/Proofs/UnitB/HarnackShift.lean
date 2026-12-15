/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.BallUnion
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.Affine
import PDEFoundation.Measure.AffineNormalizedVolume
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Translating a hierarchy

Theorem `t.harnack` is centered at the origin.  Moving the center to `x` translates the hierarchy
by `-x`.  Admissibility, the ball unions and their closures, and normalized norms are
translation-covariant.
-/

public section

open MeasureTheory PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The label with its center moved by `-c`. -/
@[expose] def harnack_shiftLabel (c : Vec d) (β : Label d) : Label d :=
  { β with center := β.center - c }

/-- The hierarchy translated so that the point `c` moves to the origin. -/
@[expose] def harnack_shiftHier (c : Vec d) (H : Set (Label d)) : Set (Label d) :=
  harnack_shiftLabel c '' H

theorem harnack_shiftHier_mem_iff {c : Vec d} {H : Set (Label d)} {β : Label d} :
    β ∈ harnack_shiftHier c H ↔ ∃ β' ∈ H, harnack_shiftLabel c β' = β := Iff.rfl

theorem harnack_isAdmissibleHierarchy_shift {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)} (c : Vec d)
    (h : IsAdmissibleHierarchy S n H) : IsAdmissibleHierarchy S n (harnack_shiftHier c H) := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact h1 β hβ
  · intro T hT
    have hb : Bornology.IsBounded ((fun y : Vec d => y + c) '' T) :=
      (IsometryEquiv.addRight c).isometry.lipschitzWith.isBounded_image hT
    refine ((h2 _ hb).image (harnack_shiftLabel c)).subset ?_
    rintro _ ⟨⟨β, hβ, rfl⟩, hT'⟩
    exact ⟨β, ⟨hβ, ⟨_, hT', by simp [harnack_shiftLabel]⟩⟩, rfl⟩
  · rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩ hne hgen
    have hne' : β ≠ β' := fun e => hne (e ▸ rfl)
    have := h3 β hβ β' hβ' hne' hgen
    simpa [harnack_shiftLabel] using this
  · rintro _ ⟨β, hβ, rfl⟩
    exact h4 β hβ
  · intro k y
    refine (Set.encard_mono ?_).trans ((Set.encard_image_le (harnack_shiftLabel c)
      {β ∈ H | β.generation = k ∧ β.center ∈ cube (y + c) (S.r k)}).trans (h5 k (y + c)))
    rintro _ ⟨⟨β, hβ, rfl⟩, hg, hc⟩
    refine ⟨β, ⟨hβ, hg, ?_⟩, rfl⟩
    intro i _
    have := hc i (mem_univ i)
    simp only [harnack_shiftLabel, Pi.sub_apply, mem_Ioo] at this
    simp only [Pi.add_apply, mem_Ioo]
    constructor <;> linarith [this.1, this.2]

theorem harnack_mem_eBall_iff {x w : Vec d} {r : ℝ} : w ∈ eBall x r ↔ vecEuclideanNorm (w - x) < r :=
  Iff.rfl

theorem harnack_translateSet_eBall (z x : Vec d) (r : ℝ) :
    translateSet z (eBall x r) = eBall (x + z) r := by
  ext w
  rw [mem_translateSet_iff_sub_mem, harnack_mem_eBall_iff, harnack_mem_eBall_iff, sub_sub, add_comm z x]

theorem harnack_mem_ballUnion_shift {θ : ℝ} {c : Vec d} {H : Set (Label d)} {w : Vec d} :
    w ∈ ballUnion θ (harnack_shiftHier c H) ↔ w + c ∈ ballUnion θ H := by
  simp only [ballUnion, mem_iUnion, exists_prop, harnack_shiftHier, mem_image]
  constructor
  · rintro ⟨_, ⟨β, hβ, rfl⟩, h⟩
    refine ⟨β, hβ, ?_⟩
    simpa [harnack_mem_eBall_iff, harnack_shiftLabel, sub_sub_eq_add_sub] using h
  · rintro ⟨β, hβ, h⟩
    refine ⟨_, ⟨β, hβ, rfl⟩, ?_⟩
    simpa [harnack_mem_eBall_iff, harnack_shiftLabel, sub_sub_eq_add_sub] using h

theorem harnack_ballUnion_shift (θ : ℝ) (c : Vec d) (H : Set (Label d)) :
    ballUnion θ (harnack_shiftHier c H) = (fun w => w + c) ⁻¹' ballUnion θ H :=
  Set.ext fun _ => harnack_mem_ballUnion_shift

theorem harnack_mem_closure_ballUnion_shift {θ : ℝ} {c : Vec d} {H : Set (Label d)} {w : Vec d} :
    w ∈ closure (ballUnion θ (harnack_shiftHier c H)) ↔ w + c ∈ closure (ballUnion θ H) := by
  rw [harnack_ballUnion_shift]
  exact (Set.ext_iff.mp ((Homeomorph.addRight c).preimage_closure (ballUnion θ H)) w).symm

/-- Normalized norms are translation covariant. -/
theorem harnack_avgLpNorm_translateSet (z : Vec d) (U : Set (Vec d)) (f : Vec d → ℝ) (p : ENNReal) :
    avgLpNorm p (translateSet z U) f = avgLpNorm p U (fun w => f (w + z)) := by
  have hmp := measurePreserving_addRight_normalizedVolumeOn_translateSet z U
  change eLpNorm f p (normalizedVolumeOn (translateSet z U)) =
    eLpNorm (fun w => f (w + z)) p (normalizedVolumeOn U)
  rw [← hmp.map_eq]
  exact (Homeomorph.addRight z).measurableEmbedding.eLpNorm_map_measure

end IsotropicDrift.Construction

end
