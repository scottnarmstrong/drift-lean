/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchBounds.Geometry
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Foundations.PatchBounds.ExtensionOscillation
import IsotropicDrift.Foundations.PatchCore.CutoffGradient
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Foundations.PatchCore.Masks

/-!
# Gradients of the patch weights

The weak gradients of `χ` and `ω_i` occurring in `IsPatchOut` (Section 11) are, a.e.,
multiples of the classical gradients of the cutoffs `ζ_{D_j}`, with factors in `[0, 1]`; these are
supported in `A_j` off the holes (Section 11).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)} {D j : Hole d}

/-- The factor `b_i = ∏_{k_{i'} > k_i} (1 - ζ_{D_{i'}}(x_i))` of the weight `ω_i`. -/
@[expose] noncomputable def patchFactor (p : ConstructionParams d) (H : Set (Label d))
    (D i : Hole d) : ℝ :=
  ∏ᶠ (j ∈ patchNeighbors p H D) (_ : holeGen p H i < holeGen p H j),
    (1 - holeCutoff p H j i.rootCenter)

/-- The factor `b_i` lies in `[0, 1]`. -/
theorem patchFactor_nonneg_le_one (g : PatchGeometry p n H D) (i : Hole d) :
    0 ≤ patchFactor p H D i ∧ patchFactor p H D i ≤ 1 :=
  patch_generation_weight_factor_bounds g.finite i

/-- The weight `ω_i` is the multiple `b_i ζ_{D_i}` of its cutoff (Section 11). -/
theorem patch_weight_eq (g : PatchGeometry p n H D) {i : Hole d}
    (hi : i ∈ patchNeighbors p H D) (x : Vec d) :
    holeCutoff p H i x *
        ∏ᶠ (j ∈ patchNeighbors p H D) (_ : holeGen p H i < holeGen p H j),
          (1 - holeCutoff p H j x) =
      patchFactor p H D i * holeCutoff p H i x :=
  patch_generation_weight_eq_mul_cutoff i
    (fun j _ hij => g.const_support i hi.1 j hij) x

/-- The cutoff gradient has size at most `7/R_j`. -/
theorem patch_norm_classicalGradient_le (g : PatchGeometry p n H D)
    (hj : j ∈ insert D (patchNeighbors p H D)) (x : Vec d) :
    vecEuclideanNorm (classicalGradient (holeCutoff p H j) x) ≤ 7 / j.rootRadius :=
  (holeCutoff_hasWeakGradientOn (g.radius_pos j (g.hole j hj))).2.2 x

/-- The cutoff gradient is supported in the annulus `A_j`, off every hole (Section 11). -/
theorem patch_classicalGradient_support (g : PatchGeometry p n H D)
    (hj : j ∈ insert D (patchNeighbors p H D)) {x : Vec d}
    (hx : classicalGradient (holeCutoff p H j) x ≠ 0) :
    x ∈ clearA j.rootCenter j.rootRadius ∧ x ∉ ⋃ D' ∈ holes p H, D'.carrier := by
  have hR := g.radius_pos j (g.hole j hj)
  refine ⟨?_, ?_⟩
  · by_contra h
    exact hx (holeCutoff_gradient_eq_zero_off_clearA hR (g.support j hj) h)
  · intro h
    obtain ⟨D', hD', hxD'⟩ := mem_iUnion₂.mp h
    obtain ⟨b, hb⟩ := g.const_on_component j (g.hole j hj) D' hD'
    exact hx (holeCutoff_gradient_eq_zero_on_hole hD' hb hxD')

/-- Almost everywhere the cutoff gradient is supported in `A_j ∖ K`. -/
theorem patch_ae_classicalGradient_support (g : PatchGeometry p n H D)
    (hj : j ∈ insert D (patchNeighbors p H D)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), classicalGradient (holeCutoff p H j) x ≠ 0 →
      x ∈ clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H) := by
  filter_upwards [g.null] with x hx hne
  have h := patch_classicalGradient_support g hj hne
  refine ⟨h.1, fun hK => h.2 ?_⟩
  rw [g.carrier_balls]
  exact hx hK

private theorem patch_hasWeakGradientOn_const_mul {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : HasWeakGradientOn univ u Du) (b : ℝ) :
    HasWeakGradientOn univ (fun x => b * u x) (fun x => b • Du x) := by
  intro i φ hφ hc ht
  have h' := h i φ hφ hc ht
  have h1 : (∫ x in univ, b * u x * (fderiv ℝ φ x) (basisVec i)) =
      b * ∫ x in univ, u x * (fderiv ℝ φ x) (basisVec i) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h2 : (∫ x in univ, (b • Du x) i * φ x) = b * ∫ x in univ, Du x i * φ x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
  rw [h1, h2, h', mul_neg]

/-- The classical gradient of a cutoff is a bounded weak gradient. -/
theorem patch_cutoff_gradient (g : PatchGeometry p n H D)
    (hj : j ∈ insert D (patchNeighbors p H D)) :
    HasWeakGradientOn univ (holeCutoff p H j) (classicalGradient (holeCutoff p H j)) ∧
      VecMemLp ⊤ univ (classicalGradient (holeCutoff p H j)) :=
  have h := holeCutoff_hasWeakGradientOn (g.radius_pos j (g.hole j hj))
  ⟨h.1, h.2.1⟩

/-- Every weak gradient of `χ` is a.e. the classical gradient. -/
theorem patch_chi_gradient_ae (g : PatchGeometry p n H D) {Dχ : Vec d → Vec d}
    (hm : VecMemLp ⊤ univ Dχ) (hw : HasWeakGradientOn univ (holeCutoff p H D) Dχ) :
    Dχ =ᵐ[volume] classicalGradient (holeCutoff p H D) := by
  have h := patch_cutoff_gradient g (mem_insert D _)
  exact patch_weakGradient_ae_eq le_top hw h.1 hm h.2

/-- Every weak gradient of `ω_i` is a.e. `b_i ∇ζ_{D_i}`. -/
theorem patch_omega_gradient_ae (g : PatchGeometry p n H D) {i : Hole d}
    (hi : i ∈ patchNeighbors p H D) {Dω : Vec d → Vec d} (hm : VecMemLp ⊤ univ Dω)
    (hw : HasWeakGradientOn univ (fun x => holeCutoff p H i x *
      ∏ᶠ (j ∈ patchNeighbors p H D) (_ : holeGen p H i < holeGen p H j),
        (1 - holeCutoff p H j x)) Dω) :
    Dω =ᵐ[volume] fun x => patchFactor p H D i • classicalGradient (holeCutoff p H i) x := by
  have h := patch_cutoff_gradient g (mem_insert_of_mem D hi)
  have he : (fun x => holeCutoff p H i x *
      ∏ᶠ (j ∈ patchNeighbors p H D) (_ : holeGen p H i < holeGen p H j),
        (1 - holeCutoff p H j x)) = fun x => patchFactor p H D i * holeCutoff p H i x :=
    funext (patch_weight_eq g hi)
  rw [he] at hw
  refine patch_weakGradient_ae_eq le_top hw
    (patch_hasWeakGradientOn_const_mul h.1 _) hm fun k => ?_
  exact (h.2 k).const_mul (patchFactor p H D i)

end IsotropicDrift.Foundations.PatchBounds
