/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Geometry
public import PDEFoundation.Sobolev.ClassicalGradient
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Foundations.PatchCore.CutoffGradient
import IsotropicDrift.Foundations.PatchCore.Masks
import IsotropicDrift.Foundations.PatchCore.WeightIdentities
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# Cutoffs, masks and their gradients on one hole

The identities of Section 11 for `χ`, `Π_D` and `ω_i`, and the location of the supports of
the cutoff gradients: in the annuli `A_j` and off the holes.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE PDE.Ch4Infra PatchCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d}

/-- Every member of `I₀ = {D} ∪ I` is a hole. -/
theorem PatchGeom.mem_of_mem_insert (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ insert D (patchI p H D)) : j ∈ holes p H := by
  rcases mem_insert_iff.mp hj with rfl | h
  · exact G.mem
  · exact h.1

/-- The distinguished hole is not one of the neighbors. -/
theorem notMem_patchI_self : D ∉ patchI p H D := fun h => h.2.1 rfl

/-- The annulus `A_j` of every `j ∈ I₀` lies in `B_{1.65}`. -/
theorem PatchGeom.clearA_subset (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ insert D (patchI p H D)) :
    clearA j.rootCenter j.rootRadius ⊆ eBall D.rootCenter (1.65 * D.rootRadius) := by
  intro x hx
  have hR := G.radius_pos D G.mem
  have hRj := G.radius_pos j (G.mem_of_mem_insert hj)
  have hx' : vecEuclideanNorm (x - j.rootCenter) < 1.60 * j.rootRadius := hx.2
  rcases mem_insert_iff.mp hj with rfl | h
  · change vecEuclideanNorm (x - j.rootCenter) < 1.65 * j.rootRadius
    linarith only [hx', hR]
  · have h17 : x ∈ eBall j.rootCenter (1.7 * j.rootRadius) := by
      change vecEuclideanNorm (x - j.rootCenter) < 1.7 * j.rootRadius
      linarith only [hx', hRj]
    have h141 : vecEuclideanNorm (x - D.rootCenter) < 1.41 * D.rootRadius :=
      G.neighbor_ball j h h17
    change vecEuclideanNorm (x - D.rootCenter) < 1.65 * D.rootRadius
    linarith only [h141, hR]

/-- The padded annulus `A_j^+` of every `j ∈ I₀` has closure-independent containment in
`B_{1.65}`. -/
theorem PatchGeom.clearAplus_subset (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ insert D (patchI p H D)) :
    clearAplus j.rootCenter j.rootRadius ⊆ eBall D.rootCenter (1.65 * D.rootRadius) := by
  intro x hx
  have hR := G.radius_pos D G.mem
  have hRj := G.radius_pos j (G.mem_of_mem_insert hj)
  have hx' : vecEuclideanNorm (x - j.rootCenter) < 1.62 * j.rootRadius := hx.2
  rcases mem_insert_iff.mp hj with rfl | h
  · change vecEuclideanNorm (x - j.rootCenter) < 1.65 * j.rootRadius
    linarith only [hx', hR]
  · have h17 : x ∈ eBall j.rootCenter (1.7 * j.rootRadius) := by
      change vecEuclideanNorm (x - j.rootCenter) < 1.7 * j.rootRadius
      linarith only [hx', hRj]
    have h141 : vecEuclideanNorm (x - D.rootCenter) < 1.41 * D.rootRadius :=
      G.neighbor_ball j h h17
    change vecEuclideanNorm (x - D.rootCenter) < 1.65 * D.rootRadius
    linarith only [h141, hR]

/-- The ball `B_{1.65}` lies in the equation ball `B_{1.8}`. -/
theorem PatchGeom.ball165_subset (G : PatchGeom κ p n H tr D) :
    eBall D.rootCenter (1.65 * D.rootRadius) ⊆ eBall D.rootCenter (1.8 * D.rootRadius) := by
  intro x hx
  have hR := G.radius_pos D G.mem
  change vecEuclideanNorm (x - D.rootCenter) < 1.65 * D.rootRadius at hx
  change vecEuclideanNorm (x - D.rootCenter) < 1.8 * D.rootRadius
  linarith only [hx, hR]

/-- The cutoff supports of `I₀` lie in `B_{1.65}`. -/
theorem PatchGeom.tsupport_subset (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ insert D (patchI p H D)) :
    tsupport (holeCutoff p H j) ⊆ eBall D.rootCenter (1.65 * D.rootRadius) := by
  intro x hx
  have hR := G.radius_pos D G.mem
  have hRj := G.radius_pos j (G.mem_of_mem_insert hj)
  have hx' : vecEuclideanNorm (x - j.rootCenter) < 1.39 * j.rootRadius :=
    G.support j (G.mem_of_mem_insert hj) hx
  rcases mem_insert_iff.mp hj with rfl | h
  · change vecEuclideanNorm (x - j.rootCenter) < 1.65 * j.rootRadius
    linarith only [hx', hR]
  · have h17 : x ∈ eBall j.rootCenter (1.7 * j.rootRadius) := by
      change vecEuclideanNorm (x - j.rootCenter) < 1.7 * j.rootRadius
      linarith only [hx', hRj]
    have h141 : vecEuclideanNorm (x - D.rootCenter) < 1.41 * D.rootRadius :=
      G.neighbor_ball j h h17
    change vecEuclideanNorm (x - D.rootCenter) < 1.65 * D.rootRadius
    linarith only [h141, hR]

/-- The cutoff of a hole is Euclidean Lipschitz with constant `7 / r`. -/
theorem PatchGeom.eucLip (G : PatchGeom κ p n H tr D) {j : Hole d} (hj : j ∈ holes p H) :
    EucLip (7 / j.rootRadius) (holeCutoff p H j) :=
  abs_holeCutoff_sub_le (G.radius_pos j hj)

/-- The Lipschitz constant is nonnegative. -/
theorem PatchGeom.lip_nonneg (G : PatchGeom κ p n H tr D) {j : Hole d} (hj : j ∈ holes p H) :
    0 ≤ 7 / j.rootRadius :=
  div_nonneg (by norm_num) (G.radius_pos j hj).le

/-- The cutoffs are continuous. -/
theorem PatchGeom.continuous_cutoff (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ holes p H) : Continuous (holeCutoff p H j) :=
  (G.eucLip hj).continuous (G.lip_nonneg hj)

/-- The cutoffs have absolute value at most one. -/
theorem abs_holeCutoff_le_one (j : Hole d) (x : Vec d) : |holeCutoff p H j x| ≤ 1 := by
  have h := holeCutoff_nonneg_le_one (p := p) (H := H) (D := j) x
  exact abs_le.mpr ⟨by linarith only [h.1], h.2⟩

/-- The cutoffs have compact support. -/
theorem PatchGeom.hasCompactSupport_cutoff (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ holes p H) : HasCompactSupport (holeCutoff p H j) := by
  refine HasCompactSupport.intro (K := Metric.closedBall j.rootCenter (1.39 * j.rootRadius))
    (isCompact_closedBall _ _) fun x hx => ?_
  refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
  have h' : vecEuclideanNorm (x - j.rootCenter) < 1.39 * j.rootRadius := G.support j hj h
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm _).trans h'.le

/-- The gradient `∇χ_j` vanishes off the annulus `A_j`. -/
theorem PatchGeom.gradient_off_clearA (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ holes p H) {x : Vec d} (hx : x ∉ clearA j.rootCenter j.rootRadius) :
    classicalGradient (holeCutoff p H j) x = 0 :=
  holeCutoff_gradient_eq_zero_off_clearA (G.radius_pos j hj) (G.support j hj) hx

/-- The gradient `∇χ_j` vanishes on every hole. -/
theorem PatchGeom.gradient_on_hole (G : PatchGeom κ p n H tr D) {j D' : Hole d}
    (hj : j ∈ holes p H) (hD' : D' ∈ holes p H) {x : Vec d} (hx : x ∈ D'.carrier) :
    classicalGradient (holeCutoff p H j) x = 0 := by
  obtain ⟨b, hb⟩ := G.const j hj D' hD'
  exact holeCutoff_gradient_eq_zero_on_hole hD' hb hx

/-- The gradient `∇χ_j` vanishes almost everywhere on the fixed obstacle `K`. -/
theorem PatchGeom.ae_gradient_on_obstacle (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ holes p H) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ obstacleSet (holeBalls p H) →
      classicalGradient (holeCutoff p H j) x = 0 := by
  filter_upwards [G.boundary] with x hx hxK
  have h := hx hxK
  rw [G.union_eq] at h
  obtain ⟨D', hD', hxD'⟩ := mem_iUnion₂.mp h
  exact G.gradient_on_hole hj hD' hxD'

/-- A hole is contained in the fixed obstacle. -/
theorem PatchGeom.hole_subset_obstacle (G : PatchGeom κ p n H tr D) {D' : Hole d}
    (hD' : D' ∈ holes p H) : D'.carrier ⊆ obstacleSet (holeBalls p H) := by
  refine Subset.trans ?_ subset_closure
  rw [G.union_eq]
  exact subset_iUnion₂ (s := fun (D'' : Hole d) (_ : D'' ∈ holes p H) => D''.carrier) D' hD'

/-- The identity `Π_D χ = χ - ∑_i χ(x_i) ω_i` (Section 11). -/
theorem PatchGeom.pi_mul_eq (G : PatchGeom κ p n H tr D) (x : Vec d) :
    patchPi p H D x * holeCutoff p H D x = holeCutoff p H D x -
      ∑ᶠ i ∈ patchI p H D, holeCutoff p H D i.rootCenter * patchOmega p H D i x :=
  patch_masked_cutoff_eq_sub_sum G.finite D G.disjoint
    (fun i hi => G.const_lower i hi.1 D (G.gen_lt i hi)) x

/-- The weight `ω_i` is a constant multiple of the cutoff `ζ_{D_i}`. -/
theorem PatchGeom.omega_eq (G : PatchGeom κ p n H tr D) {i : Hole d} (hi : i ∈ patchI p H D)
    (x : Vec d) : patchOmega p H D i x = patchCoef p H D i * holeCutoff p H i x :=
  patch_generation_weight_eq_mul_cutoff (I := patchI p H D) i
    (fun j _ hg => G.const_lower i hi.1 j hg) x

/-- The constant factor of `ω_i` lies in `[0, 1]`. -/
theorem PatchGeom.coef_bounds (G : PatchGeom κ p n H tr D) (i : Hole d) :
    0 ≤ patchCoef p H D i ∧ patchCoef p H D i ≤ 1 :=
  patch_generation_weight_factor_bounds G.finite i

/-- `Π_D` is a finite product. -/
theorem PatchGeom.pi_eq_prod (G : PatchGeom κ p n H tr D) :
    patchPi p H D = fun x => ∏ i ∈ G.finite.toFinset, (1 - holeCutoff p H i x) := by
  funext x
  exact finprod_mem_eq_finite_toFinset_prod _ G.finite

/-- `Π_D` is continuous. -/
theorem PatchGeom.continuous_pi (G : PatchGeom κ p n H tr D) : Continuous (patchPi p H D) := by
  rw [G.pi_eq_prod]
  exact continuous_finsetProd _ fun i hi =>
    continuous_const.sub (G.continuous_cutoff (G.finite.mem_toFinset.mp hi).1)

/-- `Π_D` takes values in `[0, 1]`. -/
theorem PatchGeom.abs_pi_le_one (G : PatchGeom κ p n H tr D) (x : Vec d) :
    |patchPi p H D x| ≤ 1 := by
  rw [G.pi_eq_prod]
  have h (i : Hole d) : 0 ≤ 1 - holeCutoff p H i x ∧ 1 - holeCutoff p H i x ≤ 1 := by
    have h' := holeCutoff_nonneg_le_one (p := p) (H := H) (D := i) x
    exact ⟨sub_nonneg.mpr h'.2, sub_le_self _ h'.1⟩
  change |∏ i ∈ G.finite.toFinset, (1 - holeCutoff p H i x)| ≤ 1
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (h i).1)]
  exact Finset.prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)

/-- The mask `Π_D χ` takes values in `[-1, 1]`. -/
theorem PatchGeom.abs_mask_le_one (G : PatchGeom κ p n H tr D) (x : Vec d) :
    |patchPi p H D x * holeCutoff p H D x| ≤ 1 := by
  rw [abs_mul]
  calc |patchPi p H D x| * |holeCutoff p H D x| ≤ 1 * 1 :=
        mul_le_mul (G.abs_pi_le_one x) (abs_holeCutoff_le_one D x) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The mask `Π_D χ` vanishes off `B_{1.65}`. -/
theorem PatchGeom.mask_eq_zero_off (G : PatchGeom κ p n H tr D) {x : Vec d}
    (hx : x ∉ eBall D.rootCenter (1.65 * D.rootRadius)) :
    patchPi p H D x * holeCutoff p H D x = 0 := by
  rw [image_eq_zero_of_notMem_tsupport fun h =>
    hx (G.tsupport_subset (mem_insert D _) h), mul_zero]

/-- The mask `Π_D χ` equals one on `D`. -/
theorem PatchGeom.mask_eq_one (G : PatchGeom κ p n H tr D) {x : Vec d} (hx : x ∈ D.carrier) :
    patchPi p H D x * holeCutoff p H D x = 1 := by
  have hP : patchPi p H D x = 1 := by
    rw [G.pi_eq_prod]
    refine Finset.prod_eq_one fun i hi => ?_
    have hi' := G.finite.mem_toFinset.mp hi
    rw [G.zero_on i hi'.1 D G.mem hi'.2.1.symm (G.gen_lt i hi').le hx, sub_zero]
  rw [hP, G.eq_one D G.mem hx, mul_one]

/-- The mask `Π_D χ` vanishes on every other hole. -/
theorem PatchGeom.mask_eq_zero_on (G : PatchGeom κ p n H tr D) {D' : Hole d}
    (hD' : D' ∈ holes p H) (hne : D' ≠ D) {x : Vec d} (hx : x ∈ D'.carrier) :
    patchPi p H D x * holeCutoff p H D x = 0 := by
  by_cases hi : D' ∈ patchI p H D
  · have hP : patchPi p H D x = 0 := by
      rw [G.pi_eq_prod]
      refine Finset.prod_eq_zero (G.finite.mem_toFinset.mpr hi) ?_
      rw [G.eq_one D' hD' hx, sub_self]
    rw [hP, zero_mul]
  · have hχ : holeCutoff p H D x = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => hi ⟨hD', hne, x, hx, ?_⟩
      have h' : vecEuclideanNorm (x - D.rootCenter) < 1.39 * D.rootRadius :=
        G.support D G.mem h
      change vecEuclideanNorm (x - D.rootCenter) < 1.4 * D.rootRadius
      linarith only [h', G.radius_pos D G.mem]
    rw [hχ, mul_zero]

/-- The classical gradient of a cutoff is bounded componentwise. -/
theorem PatchGeom.memLp_gradient (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ holes p H) (m : Fin d) :
    MemLp (fun x => classicalGradient (holeCutoff p H j) x m) ⊤ volume := by
  have h := (holeCutoff_hasWeakGradientOn (p := p) (H := H) (G.radius_pos j hj)).2.1 m
  simpa only [Measure.restrict_univ] using h

private theorem ae_eq_of_weakGradient {f : Vec d → ℝ} {F F' : Vec d → Vec d}
    (h : HasWeakGradientOn univ f F) (hm : VecMemLp ⊤ univ F)
    (h' : HasWeakGradientOn univ f F') (hm' : VecMemLp ⊤ univ F') :
    F =ᵐ[volume] F' := by
  have hi (i : Fin d) : ∀ᵐ x ∂(volume : Measure (Vec d)), F x i = F' x i := by
    have hl {G : Vec d → Vec d} (hG : VecMemLp ⊤ univ G) :
        LocallyIntegrableOn (fun x => G x i) univ volume := by
      have hG' : MemLp (fun x => G x i) ⊤ volume := by
        simpa only [Measure.restrict_univ] using hG i
      exact (hG'.locallyIntegrable le_top).locallyIntegrableOn _
    have he := HasWeakPartialDerivOn.ae_eq isOpen_univ (hl hm) (hl hm') (h i) (h' i)
    rw [volumeOn, Measure.restrict_univ] at he
    exact he
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact funext hx

/-- Any bounded weak gradient of a cutoff is its classical gradient almost everywhere. -/
theorem PatchGeom.ae_eq_classicalGradient (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ holes p H) {Dχ : Vec d → Vec d} (hm : VecMemLp ⊤ univ Dχ)
    (h : HasWeakGradientOn univ (holeCutoff p H j) Dχ) :
    Dχ =ᵐ[volume] classicalGradient (holeCutoff p H j) := by
  have hc := holeCutoff_hasWeakGradientOn (p := p) (H := H) (G.radius_pos j hj)
  exact ae_eq_of_weakGradient h hm hc.1 hc.2.1

/-- The weight `ω_i` has the weak gradient `b_i ∇ζ_{D_i}`. -/
theorem PatchGeom.omega_weakGradient (G : PatchGeom κ p n H tr D) {i : Hole d}
    (hi : i ∈ patchI p H D) :
    VecMemLp ⊤ univ (fun x => patchCoef p H D i • classicalGradient (holeCutoff p H i) x) ∧
      HasWeakGradientOn univ (patchOmega p H D i)
        (fun x => patchCoef p H D i • classicalGradient (holeCutoff p H i) x) := by
  have hc := holeCutoff_hasWeakGradientOn (p := p) (H := H) (G.radius_pos i hi.1)
  refine ⟨fun k => (hc.2.1 k).const_mul (patchCoef p H D i), fun k φ hφ hφc hs => ?_⟩
  have h := hc.1 k φ hφ hφc hs
  simp only [G.omega_eq hi, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, h, mul_neg]

/-- Any bounded weak gradient of `ω_i` equals `b_i ∇ζ_{D_i}` almost everywhere. -/
theorem PatchGeom.ae_eq_omegaGradient (G : PatchGeom κ p n H tr D) {i : Hole d}
    (hi : i ∈ patchI p H D) {Dω : Vec d → Vec d} (hm : VecMemLp ⊤ univ Dω)
    (h : HasWeakGradientOn univ (patchOmega p H D i) Dω) :
    Dω =ᵐ[volume] fun x => patchCoef p H D i • classicalGradient (holeCutoff p H i) x := by
  have hc := G.omega_weakGradient hi
  exact ae_eq_of_weakGradient h hm hc.2 hc.1

end IsotropicDrift.Foundations.PatchA
