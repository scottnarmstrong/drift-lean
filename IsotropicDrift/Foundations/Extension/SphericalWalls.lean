/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.TransverseWalls

/-!
# Extension and density on finite spherical wall configurations

Section 4 of an earlier version. Signed squared distances describe ball interiors and
exteriors. Positive inward dot products through incident walls give the
graph criterion for lenses, unions of obstacle balls and clipped collars.
-/

public section

namespace IsotropicDrift.Foundations.Extension

open PDE Set
open scoped ENNReal NNReal

variable {n : ℕ} {ι κ : Type*}

/-- Finite clauses of spherical inequalities. A positive sign selects the
exterior of a ball and a negative sign selects the interior. -/
@[expose] def sphericalWallDomain (c : ι → Vec (n + 1)) (r σ : ι → ℝ) (s : κ → Finset ι) :
    Set (Vec (n + 1)) :=
  ⋃ j, {x | ∀ k ∈ s j, 0 < σ k * (euclideanSqDist x (c k) - (r k) ^ 2)}

private theorem contDiff_wall (c : Vec (n + 1)) (r σ : ℝ) :
    ContDiff ℝ 1 (fun x => σ * (euclideanSqDist x c - r ^ 2)) :=
  contDiff_const.mul ((contDiff_euclideanSqDist_left c).of_le (by simp) |>.sub contDiff_const)

/-- Spherical wall configurations are open. -/
theorem isOpen_sphericalWallDomain (c : ι → Vec (n + 1)) (r σ : ι → ℝ) (s : κ → Finset ι) :
    IsOpen (sphericalWallDomain c r σ s) := by
  unfold sphericalWallDomain
  apply isOpen_iUnion
  intro j
  rw [show {x | ∀ k ∈ s j, 0 < σ k * (euclideanSqDist x (c k) - (r k) ^ 2)} =
      ⋂ k : s j, {x | 0 < σ k.1 * (euclideanSqDist x (c k.1) - (r k.1) ^ 2)} from by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const (contDiff_wall (c k.1) (r k.1) (σ k.1)).continuous

variable [Fintype ι] [Fintype κ]

/-- A common strict inward direction at each active spherical wall gives
Lipschitz charts for the wall configuration. -/
theorem hasLipschitzGraphBoundary_sphericalWallDomain
    (c : ι → Vec (n + 1)) (r σ : ι → ℝ) (s : κ → Finset ι)
    (hσ : ∀ k, σ k ≠ 0)
    (hin : ∀ x ∈ frontier (sphericalWallDomain c r σ s),
      ∃ e : Vec (n + 1), e ≠ 0 ∧ ∀ k, euclideanSqDist x (c k) = (r k) ^ 2 →
        0 < σ k * vecDot (x - c k) e) :
    HasLipschitzGraphBoundary (sphericalWallDomain c r σ s) := by
  let f (k : ι) (x : Vec (n + 1)) := σ k * (euclideanSqDist x (c k) - (r k) ^ 2)
  apply hasLipschitzGraphBoundary_iUnion_of_active_inward_directions f s
    (fun k => contDiff_wall (c k) (r k) (σ k))
  intro x hx
  obtain ⟨e, he, hdir⟩ := hin x hx
  refine ⟨e, he, fun k hk => ?_⟩
  have hwall : euclideanSqDist x (c k) = (r k) ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (hσ k))
  have hdiff := ((contDiff_euclideanSqDist_left (c k)).differentiable (by simp) x).hasFDerivAt
  have hd := (hdiff.sub_const ((r k) ^ 2)).const_mul (σ k)
  rw [show fderiv ℝ (f k) x = _ from hd.fderiv]
  change 0 < σ k * fderiv ℝ (fun y => euclideanSqDist y (c k)) x e
  rw [fderiv_euclideanSqDist_apply, mul_left_comm]
  exact mul_pos two_pos (hdir k hwall)

/-- Bounded patches described by finitely many transverse spherical walls admit
bounded linear whole-space extension in every finite Sobolev exponent. -/
theorem exists_w1p_extension_sphericalWallDomain
    (c : ι → Vec (n + 1)) (r σ : ι → ℝ) (s : κ → Finset ι)
    (hb : Bornology.IsBounded (sphericalWallDomain c r σ s))
    (hσ : ∀ k, σ k ≠ 0)
    (hin : ∀ x ∈ frontier (sphericalWallDomain c r σ s),
      ∃ e : Vec (n + 1), e ≠ 0 ∧ ∀ k, euclideanSqDist x (c k) = (r k) ^ 2 →
        0 < σ k * vecDot (x - c k) e)
    {p : ℝ} (hp : 1 ≤ p) :
    haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ (C : ℝ≥0)
      (E : W1pFunction (sphericalWallDomain c r σ s) (ENNReal.ofReal p) →ₗ[ℝ]
        W1pFunction (univ : Set (Vec (n + 1))) (ENNReal.ofReal p)),
      ∀ u, EqOn (E u).toFun u.toFun (sphericalWallDomain c r σ s) ∧
        EqOn (E u).grad u.grad (sphericalWallDomain c r σ s) ∧
          w1pNorm univ p (E u) ≤ (C : ℝ≥0∞) * w1pNorm (sphericalWallDomain c r σ s) p u :=
  exists_w1p_extension_of_lipschitz_graph_boundary (isOpen_sphericalWallDomain c r σ s) hb
    (hasLipschitzGraphBoundary_sphericalWallDomain c r σ s hσ hin) hp

/-- Restrictions of ambient compactly supported smooth functions are dense on
bounded patches of transverse spherical walls, including in H¹. -/
theorem exists_compact_smooth_approx_sphericalWallDomain
    (c : ι → Vec (n + 1)) (r σ : ι → ℝ) (s : κ → Finset ι)
    (hb : Bornology.IsBounded (sphericalWallDomain c r σ s))
    (hσ : ∀ k, σ k ≠ 0)
    (hin : ∀ x ∈ frontier (sphericalWallDomain c r σ s),
      ∃ e : Vec (n + 1), e ≠ 0 ∧ ∀ k, euclideanSqDist x (c k) = (r k) ^ 2 →
        0 < σ k * vecDot (x - c k) e)
    {p : ℝ} (hp : 1 ≤ p) (u : W1pFunction (sphericalWallDomain c r σ s) (ENNReal.ofReal p))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : Vec (n + 1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      w1pPairNorm (sphericalWallDomain c r σ s) p (φ - u.toFun)
        (classicalGradient φ - u.grad) < ε :=
  exists_compact_smooth_approx_of_local_inward_directions (isOpen_sphericalWallDomain c r σ s) hb
    (hasLipschitzGraphBoundary_sphericalWallDomain c r σ s hσ hin).hasLocalInwardDirections hp u hε

/-- A nonempty intersection of finitely many open balls has Lipschitz graph
boundary. This includes the convex lenses between intersecting spheres. -/
theorem hasLipschitzGraphBoundary_iInter_euclideanBall
    (c : ι → Vec (n + 1)) (r : ι → ℝ)
    (hne : (⋂ k, euclideanBall (c k) (r k)).Nonempty) :
    HasLipschitzGraphBoundary (⋂ k, euclideanBall (c k) (r k)) := by
  classical
  let s : Unit → Finset ι := fun _ => Finset.univ
  have hV : sphericalWallDomain c r (fun _ => -1) s = ⋂ k, euclideanBall (c k) (r k) := by
    ext x
    simp only [sphericalWallDomain, s, mem_iUnion, mem_ofPred_eq, Finset.mem_univ,
      true_implies, exists_const, mem_iInter, euclideanBall, neg_mul, one_mul, neg_pos, sub_neg]
  rw [← hV]
  apply hasLipschitzGraphBoundary_sphericalWallDomain c r (fun _ => -1) s (fun _ => neg_ne_zero.mpr one_ne_zero)
  intro x hx
  obtain ⟨y, hy⟩ := hne
  have hx' : x ∉ (⋂ k, euclideanBall (c k) (r k)) := by
    rw [hV] at hx
    exact (((isOpen_iInter_of_finite fun k => isOpen_euclideanBall (c k) (r k))).frontier_eq ▸ hx).2
  refine ⟨y - x, sub_ne_zero.mpr (fun h => hx' (h ▸ hy)), fun k hk => ?_⟩
  have hyk : euclideanSqDist y (c k) < (r k) ^ 2 := mem_iInter.1 hy k
  have hexpand : euclideanSqDist y (c k) = euclideanSqDist x (c k) +
      2 * vecDot (x - c k) (y - x) + vecNormSq (y - x) := by
    change vecNormSq (y - c k) = vecNormSq (x - c k) +
      2 * vecDot (x - c k) (y - x) + vecNormSq (y - x)
    have h : y - c k = (x - c k) + (y - x) := by abel
    conv_lhs => rw [h, vecNormSq_add_expand]
  rw [hexpand, hk] at hyk
  linarith [vecNormSq_nonneg (y - x)]

end IsotropicDrift.Foundations.Extension
