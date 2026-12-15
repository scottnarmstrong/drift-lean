/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ComponentExtension
public import IsotropicDrift.Foundations.Extension.SphericalWalls
import IsotropicDrift.Foundations.Gluing.LevelInterface

/-!
# Euclidean extension for components bounded by spherical walls

Finite transverse spherical walls give the local density used in the
component construction. The quantitative bounds come from the Euclidean
root and uniform paths, including the geometry of Section 4 of an earlier version.
-/

public section

open Set Metric MeasureTheory PDE Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Extension

private theorem frontier_sphericalWallDomain_subset {n : ℕ} {ι κ : Type*} [Fintype ι]
    (c : ι → Vec (n + 1)) (r σ : ι → ℝ) (s : κ → Finset ι) :
    frontier (sphericalWallDomain c r σ s) ⊆ ⋃ k, euclideanSphere (c k) (r k) := by
  intro x hx
  by_contra h
  have hwall (k : ι) : euclideanSqDist x (c k) - (r k) ^ 2 ≠ 0 :=
    fun he => h (mem_iUnion_of_mem k (sub_eq_zero.mp he))
  let f (k : ι) (y : Vec (n + 1)) := σ k * (euclideanSqDist y (c k) - (r k) ^ 2)
  have hsides (k : ι) : ∀ᶠ y in 𝓝 x, (0 < f k y) ↔ (0 < f k x) := by
    have hf : Continuous (f k) :=
      continuous_const.mul ((contDiff_euclideanSqDist_left (c k)).continuous.sub continuous_const)
    rcases eq_or_ne (σ k) 0 with hzero | hzero
    · simp [f, hzero]
    rcases lt_or_gt_of_ne (mul_ne_zero hzero (hwall k)) with hneg | hpos
    · filter_upwards [(isOpen_lt hf continuous_const).mem_nhds hneg] with y hy
      exact iff_of_false hy.not_gt hneg.not_gt
    · filter_upwards [(isOpen_lt continuous_const hf).mem_nhds hpos] with y hy
      exact iff_of_true hy hpos
  have hev : ∀ᶠ y in 𝓝 x, ∀ k, (0 < f k y) ↔ (0 < f k x) :=
    Filter.eventually_all.mpr hsides
  have hV := isOpen_sphericalWallDomain c r σ s
  rw [hV.frontier_eq] at hx
  have hnot : (sphericalWallDomain c r σ s)ᶜ ∈ 𝓝 x := by
    filter_upwards [hev] with y hy
    intro hm
    apply hx.2
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    exact mem_iUnion_of_mem j (fun k hk => (hy k).1 (hj k hk))
  exact (mem_closure_iff_frequently.mp hx.1) hnot

/-- Finite spherical walls have null frontier. -/
theorem volume_frontier_sphericalWallDomain {n : ℕ} {ι κ : Type*} [Fintype ι]
    (c : ι → Vec (n + 1)) (r σ : ι → ℝ) (s : κ → Finset ι) (hr : ∀ k, 0 < r k) :
    volume (frontier (sphericalWallDomain c r σ s)) = 0 :=
  measure_mono_null (frontier_sphericalWallDomain_subset c r σ s)
    (measure_iUnion_null fun k => Gluing.volume_euclideanSphere (c k) (hr k))

/-- The scale-uniform component extension with Euclidean root radius and
Euclidean path hypotheses. The constant is independent of the wall atlas. -/
theorem exists_component_extension_of_euclidean (n : ℕ) {A κ M p : ℝ}
    (hA : 0 ≤ A) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hM : 0 ≤ M) (hp : 1 < p) :
    haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {V : Set (Vec (n + 1))} {a : Vec (n + 1)} {b : ℝ},
      IsOpen V → Bornology.IsBounded V → HasLocalInwardDirections V →
      volume (frontier V) = 0 → HasEuclideanUniformPaths V A κ →
      0 < b → euclideanBall a b ⊆ V → (∀ x ∈ V, vecEuclideanNorm (x - a) ≤ M * b) →
      ∃ E : W1pFunction V (ENNReal.ofReal p) →ₗ[ℝ] (Vec (n + 1) → ℝ),
        (∀ u c, u.toFun = (fun _ => c) → E u = (fun _ => c)) ∧
        ∀ u, EqOn (E u) u.toFun V ∧
          ∃ G : Vec (n + 1) → Vec (n + 1),
            HasWeakGradientOn univ (E u) G ∧ EqOn G u.grad V ∧
            eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal p) volume +
                (ENNReal.ofReal b)⁻¹ *
                  eLpNorm (fun x => E u x - integralAverage V u.toFun) (ENNReal.ofReal p) volume ≤
              C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn V) ∧
            ∀ B : Set (Vec (n + 1)), IsOpen B → Bornology.IsBounded B →
              ∃ w : W1pFunction B (ENNReal.ofReal p), w.toFun = E u ∧ w.grad = G := by
  let D := Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hD₁ : 1 ≤ D := by
    dsimp only [D]
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by norm_cast; omega)
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  obtain ⟨C, hC, h⟩ := exists_component_extension n (p := p)
    (mul_nonneg hA hD.le) (div_pos hκ hD) ((div_le_one hD).2 (hκ₁.trans hD₁))
    (mul_nonneg hM hD.le) hp
  refine ⟨C, hC, ?_⟩
  intro V a b hV hbnd hin hnul hpath hb hball hrad
  have ha : a ∈ V := hball (center_mem_euclideanBall a hb)
  have hne : Vᶜ.Nonempty := by
    by_contra h
    have he : V = univ := eq_univ_iff_forall.mpr fun x => by
      by_contra hx
      exact h ⟨x, hx⟩
    exact NormedSpace.unbounded_univ ℝ (Vec (n + 1)) (he ▸ hbnd)
  have had : b / D ≤ infDist a Vᶜ := by
    rw [le_infDist hne]
    intro z hz
    by_contra! hh
    apply hz
    apply hball
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hb).2
    have hc : vecEuclideanNorm (z - a) ≤ D * ‖z - a‖ :=
      vecEuclideanNorm_le_sqrt_natCast_mul_norm _
    rw [dist_comm, dist_eq_norm, lt_div_iff₀ hD] at hh
    exact hc.trans_lt (by simpa only [mul_comm] using hh)
  have hrad' (x : Vec (n + 1)) (hx : x ∈ V) : dist x a ≤ (M * D) * (b / D) := by
    calc
      dist x a ≤ vecEuclideanNorm (x - a) := by rw [dist_eq_norm]; exact norm_le_vecEuclideanNorm _
      _ ≤ M * b := hrad x hx
      _ = _ := by field_simp
  obtain ⟨E, hc, hE⟩ := h hV hbnd hin hnul
    (hasUniformPaths_of_euclidean (Nat.succ_pos n) hA hne hpath) ha (div_pos hb hD) had hrad'
  refine ⟨E, hc, fun u => ?_⟩
  obtain ⟨hu, G, hG, hGV, hnorm, hloc⟩ := hE u
  refine ⟨hu, G, hG, hGV, ?_, hloc⟩
  have hle : ENNReal.ofReal (b / D) ≤ ENNReal.ofReal b :=
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ hD).2 (by nlinarith only [mul_le_mul_of_nonneg_left hD₁ hb.le]))
  exact (add_le_add le_rfl (mul_le_mul_left (ENNReal.inv_le_inv.mpr hle) _)).trans hnorm

/-- Uniform extension on finite transverse spherical wall domains.
The wall data provide density and the null frontier. The quantitative
constant depends on the Euclidean path bounds and root geometry. -/
theorem exists_component_extension_sphericalWallDomain (n : ℕ) {A κ M p : ℝ}
    (hA : 0 ≤ A) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hM : 0 ≤ M) (hp : 1 < p) :
    haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {ι ι' : Type*} [Fintype ι] [Fintype ι']
        (c : ι → Vec (n + 1)) (r σ : ι → ℝ) (s : ι' → Finset ι),
      let V := sphericalWallDomain c r σ s
      ∀ {a : Vec (n + 1)} {b : ℝ},
      Bornology.IsBounded V → (∀ k, 0 < r k) → (∀ k, σ k ≠ 0) →
      (∀ x ∈ frontier V, ∃ e : Vec (n + 1), e ≠ 0 ∧
        ∀ k, euclideanSqDist x (c k) = (r k) ^ 2 → 0 < σ k * vecDot (x - c k) e) →
      HasEuclideanUniformPaths V A κ →
      0 < b → euclideanBall a b ⊆ V → (∀ x ∈ V, vecEuclideanNorm (x - a) ≤ M * b) →
      ∃ E : W1pFunction V (ENNReal.ofReal p) →ₗ[ℝ] (Vec (n + 1) → ℝ),
        (∀ u c, u.toFun = (fun _ => c) → E u = (fun _ => c)) ∧
        ∀ u, EqOn (E u) u.toFun V ∧
          ∃ G : Vec (n + 1) → Vec (n + 1),
            HasWeakGradientOn univ (E u) G ∧ EqOn G u.grad V ∧
            eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal p) volume +
                (ENNReal.ofReal b)⁻¹ *
                  eLpNorm (fun x => E u x - integralAverage V u.toFun) (ENNReal.ofReal p) volume ≤
              C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn V) ∧
            ∀ B : Set (Vec (n + 1)), IsOpen B → Bornology.IsBounded B →
              ∃ w : W1pFunction B (ENNReal.ofReal p), w.toFun = E u ∧ w.grad = G := by
  obtain ⟨C, hC, h⟩ := exists_component_extension_of_euclidean n hA hκ hκ₁ hM hp
  refine ⟨C, hC, ?_⟩
  intro ι ι' _ _ c r σ s
  dsimp only
  intro a b hbnd hr hσ hin hpath hb hroot hrad
  exact h (isOpen_sphericalWallDomain c r σ s) hbnd
    (hasLipschitzGraphBoundary_sphericalWallDomain c r σ s hσ hin).hasLocalInwardDirections
    (volume_frontier_sphericalWallDomain c r σ s hr) hpath hb hroot hrad

end IsotropicDrift.Foundations.Extension
