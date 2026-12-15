/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
public import IsotropicDrift.Frozen.Defs.EBall
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Geometry.EuclideanBall.Topology
import PDEFoundation.Measure.BallVolume

/-!
# The region left by the retained grid cubes

The paper, Section 15.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

private theorem closure_eBall_subset {a : Vec d} {r : ℝ} :
    closure (eBall a r) ⊆ {y | vecEuclideanNorm (y - a) ≤ r} :=
  closure_minimal (fun y hy => (show vecEuclideanNorm (y - a) < r from hy).le)
    (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const)

/-- Away from the boundary strip, a point outside the twice-enlarged exceptional
balls belongs almost everywhere to a retained cube, Section 15. -/
theorem ae_mem_retained_of_not_strip_or_cover [Nonempty (Fin d)]
    (y₀ : Fin d → ℤ) (xU : Vec d) (R : ℝ) {l ρ : ℝ} (hl : 0 < l)
    (hlρ : Real.sqrt d * l < ρ) (centers : Finset (Vec d)) :
    let U := cube xU R
    let Bstar := ⋃ c ∈ centers, eBall c ρ
    let B₂ := ⋃ c ∈ centers, eBall c (2 * ρ)
    ∀ᵐ x ∂volume, x ∈ U → x ∉ Strips.cubeBoundaryStrip xU R (3 * l) → x ∉ B₂ →
      ∃ k : Fin d → ℤ, let Q := cube (latticePoint y₀ + l • latticePoint k) l
        x ∈ Q ∧ Q ⊆ U ∧ Disjoint Q (U ∩ closure Bstar) ∧
          ∀ q ∈ Q, ∀ b ∈ frontier U, 2 * l ≤ dist q b := by
  intro U Bstar B₂
  filter_upwards [ae_mem_retained_of_not_boundaryStrip y₀ xU R hl] with x hx hxU hxS hxB
  obtain ⟨k, hxQ, hQU, hdist⟩ := hx ⟨hxU, hxS⟩
  let o := latticePoint y₀ + l • latticePoint k
  let Q := cube o l
  refine ⟨k, hxQ, hQU, ?_, hdist⟩
  apply disjoint_left.mpr
  intro y hyQ hyZ
  have hyB : y ∈ closure Bstar := hyZ.2
  rw [show Bstar = ⋃ c ∈ centers, eBall c ρ from rfl, centers.closure_biUnion] at hyB
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp hyB
  have hyρ : vecEuclideanNorm (y - c) ≤ ρ := closure_eBall_subset hyc
  apply hxB
  refine mem_iUnion₂.mpr ⟨c, hc, ?_⟩
  have hxy : vecEuclideanNorm (x - y) ≤ Real.sqrt d * l :=
    PoincareForms.hasEuclideanDiameterLE_cube o hl hxQ hyQ
  have htri := vecEuclideanNorm_add_le (x - y) (y - c)
  rw [sub_add_sub_cancel] at htri
  change vecEuclideanNorm (x - c) < 2 * ρ
  linarith only [htri, hxy, hlρ, hyρ]

/-- The enlarged cover in Section 15 has measure at most the number
of centers times the volume of one Euclidean ball of radius 2ρ. -/
theorem volume_enlarged_cover_le (centers : Finset (Vec d)) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (⋃ c ∈ centers, eBall c (2 * ρ)) ≤
      centers.card * volume (eBall (0 : Vec d) (2 * ρ)) := by
  classical
  have hball (c : Vec d) : eBall c (2 * ρ) = euclideanBall c (2 * ρ) := by
    ext x
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos two_pos hρ)).symm
  simp_rw [hball]
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [volume_euclideanBall_eq_unit_mul_of_pos _ (mul_pos two_pos hρ),
    Finset.sum_const, nsmul_eq_mul, le_refl]

end IsotropicDrift.Foundations.DirichletCore
