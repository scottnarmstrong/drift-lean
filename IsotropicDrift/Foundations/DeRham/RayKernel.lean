/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PDEFoundation.Measure.RestrictedVolume

/-!
# Supported skew homotopy kernel

The change-of-variables kernel in (e.homotopy) of Section 4 of an earlier version and the support
geometry of the Costabel–McIntosh construction.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The scalar ray integral in the supported homotopy after changing variables
from the averaging centre to the source point. -/
noncomputable def rayWeight {d : ℕ} (θ : Vec d → ℝ) (x z : Vec d) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v * (1 + v) ^ (d - 2) * θ (x + v • (x - z))

/-- The vector kernel multiplying the current in the supported homotopy. -/
noncomputable def rayKernel {d : ℕ} (θ : Vec d → ℝ) (x z : Vec d) : Vec d :=
  rayWeight θ x z • (x - z)

/-- The skew potential defined by the transformed kernel. -/
noncomputable def skewHomotopy {d : ℕ} (θ : Vec d → ℝ) (J : Vec d → Vec d)
    (x : Vec d) : Mat d :=
  fun i j => ∫ z, rayKernel θ x z i * J z j - rayKernel θ x z j * J z i

/-- The transformed integral is skew in its two matrix indices. -/
theorem skewHomotopy_apply_swap {d : ℕ} (θ : Vec d → ℝ) (J : Vec d → Vec d)
    (x : Vec d) (i j : Fin d) :
    skewHomotopy θ J x j i = -skewHomotopy θ J x i j := by
  simp only [skewHomotopy, ← integral_neg]
  congr 1
  funext z
  exact (neg_sub _ _).symm

/-- The transformed source point, observation point, and averaging centre are
collinear, with the observation point on the segment joining the other two. -/
theorem mem_segment_ray {d : ℕ} (x z : Vec d) {v : ℝ} (hv : 0 ≤ v) :
    x ∈ segment ℝ (x + v • (x - z)) z := by
  have hden : 0 < 1 + v := by linarith
  refine ⟨(1 + v)⁻¹, v / (1 + v), by positivity, by positivity, ?_, ?_⟩
  · field_simp
  · ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- The set swept out by the segments from averaging centres to current sources. -/
def segmentRegion {d : ℕ} (B K : Set (Vec d)) : Set (Vec d) :=
  {x | ∃ y ∈ B, ∃ z ∈ K, x ∈ segment ℝ y z}

private theorem segmentRegion_eq_image {d : ℕ} (B K : Set (Vec d)) :
    segmentRegion B K =
      Set.image (fun p : (Vec d × Vec d) × ℝ => (1 - p.2) • p.1.1 + p.2 • p.1.2)
        ((B ×ˢ K) ×ˢ Icc 0 1) := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, a, b, ha, hb, hab, h⟩
    have hb1 : b ≤ 1 := by linarith
    have he : 1 - b = a := by linarith
    exact ⟨((y, z), b), ⟨⟨hy, hz⟩, hb, hb1⟩, by simpa only [he] using h⟩
  · rintro ⟨⟨⟨y, z⟩, b⟩, ⟨⟨hy, hz⟩, hb, hb1⟩, rfl⟩
    exact ⟨y, hy, z, hz, 1 - b, b, sub_nonneg.mpr hb1, hb, by ring, rfl⟩

/-- Compact sets of averaging centres and sources sweep out a compact set. -/
theorem isCompact_segmentRegion {d : ℕ} {B K : Set (Vec d)}
    (hB : IsCompact B) (hK : IsCompact K) : IsCompact (segmentRegion B K) := by
  rw [segmentRegion_eq_image]
  exact ((hB.prod hK).prod isCompact_Icc).image (by fun_prop)

/-- The potential vanishes outside all segments joining a centre in the
support of the averaging density to a source in the support of the current. -/
theorem skewHomotopy_eq_zero_of_notMem_segmentRegion {d : ℕ}
    (θ : Vec d → ℝ) (J : Vec d → Vec d) {x : Vec d}
    (hx : x ∉ segmentRegion (Function.support θ) (Function.support J)) :
    skewHomotopy θ J x = 0 := by
  ext i j
  change (∫ z, rayKernel θ x z i * J z j - rayKernel θ x z j * J z i) = 0
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun z => by
    by_cases hz : z ∈ Function.support J
    · have hweight : rayWeight θ x z = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro v hv
        have hθ : x + v • (x - z) ∉ Function.support θ := fun hy =>
          hx ⟨_, hy, z, hz, mem_segment_ray x z (le_of_lt hv)⟩
        rw [Function.notMem_support.mp hθ, mul_zero]
      simp [rayKernel, hweight]
    · simp only [Function.notMem_support.mp hz, Pi.zero_apply, mul_zero, sub_zero]

/-- If the domain contains every segment from the averaging support to the
current support, the potential has compact support inside the domain. In
particular this applies when the domain is star-shaped about the averaging
ball, with both topological supports lying inside the domain. -/
theorem tsupport_skewHomotopy_subset {d : ℕ} {U : Set (Vec d)}
    {θ : Vec d → ℝ} {J : Vec d → Vec d}
    (hθ : HasCompactSupport θ) (hJ : HasCompactSupport J)
    (hseg : ∀ y ∈ tsupport θ, ∀ z ∈ tsupport J, segment ℝ y z ⊆ U) :
    HasCompactSupport (skewHomotopy θ J) ∧ tsupport (skewHomotopy θ J) ⊆ U := by
  have hK := isCompact_segmentRegion hθ.isCompact hJ.isCompact
  have hsub : Function.support (skewHomotopy θ J) ⊆
      segmentRegion (tsupport θ) (tsupport J) := by
    intro x hx
    by_contra h
    apply hx
    apply skewHomotopy_eq_zero_of_notMem_segmentRegion
    rintro ⟨y, hy, z, hz, hs⟩
    exact h ⟨y, subset_closure hy, z, subset_closure hz, hs⟩
  have hclosed : tsupport (skewHomotopy θ J) ⊆
      segmentRegion (tsupport θ) (tsupport J) := closure_minimal hsub hK.isClosed
  exact ⟨hK.of_isClosed_subset isClosed_closure hclosed,
    fun x hx => by
      obtain ⟨y, hy, z, hz, hs⟩ := hclosed hx
      exact hseg y hy z hz hs⟩

/-- The compact interior support property on an arbitrary round ball. -/
theorem tsupport_skewHomotopy_subset_euclideanBall {d : ℕ} {c : Vec d} {R : ℝ}
    {θ : Vec d → ℝ} {J : Vec d → Vec d}
    (hθ : HasCompactSupport θ) (hJ : HasCompactSupport J)
    (hθB : tsupport θ ⊆ euclideanBall c R) (hJB : tsupport J ⊆ euclideanBall c R) :
    HasCompactSupport (skewHomotopy θ J) ∧
      tsupport (skewHomotopy θ J) ⊆ euclideanBall c R :=
  tsupport_skewHomotopy_subset hθ hJ fun _ hy _ hz =>
    (convex_euclideanBall c R).segment_subset (hθB hy) (hJB hz)

end IsotropicDrift.Foundations.DeRham
