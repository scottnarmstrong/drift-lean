/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.GeomTopo.CoverGraph
import IsotropicDrift.Foundations.GeomTopo.CapEuclid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PDEFoundation.Measure.RestrictedVolume
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice

/-!
# A uniform chain of comparison balls around a core

The sphere of radius 3.5 is preconnected and compact. A finite open cover
by balls of radius .04 therefore connects each pair of points; scaling the
cover gives the dimensional constant in Section 13.
-/

public section

open PDE MeasureTheory Set Filter

namespace IsotropicDrift.Foundations.UnitCore

private theorem exists_oscillation_chain_bound {X ι : Type*} (B : ι → Set X) (c : ι → X)
    (hc : ∀ i, c i ∈ B i) {i j : ι}
    (hp : Relation.ReflTransGen (fun i j => (B i ∩ B j).Nonempty) i j) :
    ∃ n : ℕ, ∀ (f : X → ℝ) (A : ℝ),
      (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, |f x - f y| ≤ A) →
        |f (c i) - f (c j)| ≤ n * A := by
  induction hp with
  | refl => exact ⟨0, fun _ _ _ => by simp⟩
  | @tail u v _ huv ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨z, hzu, hzv⟩ := huv
    refine ⟨n + 2, fun f A hA => ?_⟩
    calc
      |f (c i) - f (c v)| ≤ |f (c i) - f (c u)| + |f (c u) - f (c v)| :=
        abs_sub_le _ _ _
      _ ≤ n * A + (|f (c u) - f z| + |f z - f (c v)|) :=
        add_le_add (hn f A hA) (abs_sub_le _ _ _)
      _ ≤ (n + 2 : ℕ) * A := by
        push_cast
        linarith only [hA u (c u) (hc u) z hzu, hA v z hzv (c v) (hc v)]

/-- A dimensional number of ball comparisons of radius .04 times the core
radius suffice on the sphere of radius 3.5 times that radius, as used at
Section 13. -/
theorem exists_annulus_oscillation_constant (d : ℕ) (hd : 3 ≤ d) :
    ∃ M : ℕ, ∀ (c : Vec d) (r : ℝ), 0 < r →
      ∀ (f : Vec d → ℝ) (A : ℝ), 0 ≤ A →
      (∀ z ∈ euclideanSphere c (3.5 * r),
        ∀ x ∈ euclideanBall z (0.04 * r), ∀ y ∈ euclideanBall z (0.04 * r),
          |f x - f y| ≤ A) →
      ∀ x ∈ euclideanSphere c (3.5 * r), ∀ y ∈ euclideanSphere c (3.5 * r),
        |f x - f y| ≤ M * A := by
  classical
  let S := euclideanSphere (0 : Vec d) 3.5
  have hSsub : S ⊆ euclideanClosedBall (0 : Vec d) 4 := by
    intro z hz
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by norm_num)]
    exact ((mem_euclideanSphere_iff_norm (by norm_num)).mp hz).le.trans (by norm_num)
  have hS : IsPreconnected S := by
    simpa only [inter_eq_self_of_subset_left hSsub, S] using
      isPreconnected_euclideanSphere_inter_closedBall hd (0 : Vec d)
        (w := 3.5) (by norm_num) (ρ := 4) (by norm_num)
  have hSc : IsCompact S := (isCompact_euclideanClosedBall (0 : Vec d) (show (0 : ℝ) ≤ 4 by norm_num))
    |>.of_isClosed_subset (isClosed_euclideanSphere _ _) hSsub
  obtain ⟨s, hs⟩ := hSc.elim_finite_subcover (fun z : S => euclideanBall z.1 0.04)
    (fun _ => isOpen_euclideanBall _ _) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, center_mem_euclideanBall _ (by norm_num)⟩)
  let I := {i : S // i ∈ s}
  let center : I → Vec d := fun i => i.1.1
  let B := fun i => euclideanBall (center i) (0.04 : ℝ)
  have hc (i : I) : center i ∈ B i := center_mem_euclideanBall _ (by norm_num)
  have hcov (x : Vec d) (hx : x ∈ S) : ∃ i, x ∈ B i := by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨⟨i, hi⟩, hx⟩
  have hchain (i j : I) : Relation.ReflTransGen (fun i j => (B i ∩ B j).Nonempty) i j := by
    have hh := reflTransGen_of_preconnected_cover hS (univ : Set I) B
      (fun _ _ => isOpen_euclideanBall _ _) (by
        intro x hx
        obtain ⟨q, hq⟩ := hcov x hx
        exact mem_iUnion₂.mpr ⟨q, mem_univ _, hq⟩)
      (fun q _ => ⟨center q, q.1.2, hc q⟩) (fun i j => (B i ∩ B j).Nonempty)
      (fun _ _ _ _ h => h) i (mem_univ i) j (mem_univ j)
    simpa only [mem_univ, true_and] using hh
  choose N hN using fun i j : I => exists_oscillation_chain_bound B center hc (hchain i j)
  let M := Finset.univ.sup fun p : I × I => N p.1 p.2
  have hmax (i j : I) : N i j ≤ M := Finset.le_sup (f := fun p : I × I => N p.1 p.2)
    (Finset.mem_univ (i, j))
  refine ⟨M + 2, ?_⟩
  intro c r hr f A hA hlocal x hx y hy
  let φ := fun z : Vec d => c + r • z
  let g := f ∘ φ
  have hn (a b : Vec d) : vecEuclideanNorm (φ a - φ b) = r * vecEuclideanNorm (a - b) := by
    rw [show φ a - φ b = r • (a - b) by dsimp [φ]; rw [smul_sub]; abel,
      vecEuclideanNorm_smul, abs_of_pos hr]
  have hφS (z : Vec d) (hz : z ∈ S) : φ z ∈ euclideanSphere c (3.5 * r) := by
    apply (mem_euclideanSphere_iff_norm (by positivity)).mpr
    have hh := hn z 0
    have hz' : vecEuclideanNorm z = 3.5 := by
      simpa only [sub_zero] using (mem_euclideanSphere_iff_norm (by norm_num)).mp hz
    rw [show φ 0 = c by simp [φ], sub_zero, hz'] at hh
    exact hh.trans (mul_comm _ _)
  have hφB {i : I} {z : Vec d} (hz : z ∈ B i) :
      φ z ∈ euclideanBall (φ (center i)) (0.04 * r) := by
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) hr)).mpr
    rw [hn, mul_comm (0.04 : ℝ)]
    exact mul_lt_mul_of_pos_left ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)).mp hz) hr
  have hg (i : I) (x : Vec d) (hx : x ∈ B i) (y : Vec d) (hy : y ∈ B i) :
      |g x - g y| ≤ A := hlocal _ (hφS _ i.1.2) _ (hφB hx) _ (hφB hy)
  have hpre (w : Vec d) (hw : w ∈ euclideanSphere c (3.5 * r)) :
      ∃ z ∈ S, φ z = w := by
    let z := r⁻¹ • (w - c)
    refine ⟨z, ?_, ?_⟩
    · apply (mem_euclideanSphere_iff_norm (by norm_num)).mpr
      rw [sub_zero, show z = _ from rfl, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hr),
        (mem_euclideanSphere_iff_norm (by positivity)).mp hw, mul_comm (3.5 : ℝ),
        inv_mul_cancel_left₀ hr.ne']
    · dsimp [φ, z]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
  obtain ⟨x', hx', rfl⟩ := hpre x hx
  obtain ⟨y', hy', rfl⟩ := hpre y hy
  obtain ⟨i, hxi⟩ := hcov x' hx'
  obtain ⟨j, hyj⟩ := hcov y' hy'
  have hM : (N i j : ℝ) * A ≤ (M : ℝ) * A :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmax i j) hA
  change |g x' - g y'| ≤ (M + 2 : ℕ) * A
  calc
    _ ≤ |g x' - g (center i)| + |g (center i) - g y'| := abs_sub_le _ _ _
    _ ≤ |g x' - g (center i)| + (|g (center i) - g (center j)| + |g (center j) - g y'|) :=
      add_le_add_right (abs_sub_le _ _ _) _
    _ ≤ _ := by
      push_cast
      linarith only [hg i x' hxi _ (hc i), (hN i j g A hg).trans hM, hg j _ (hc j) y' hyj]

private theorem band_of_continuous_of_ae {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) {f : Vec d → ℝ} (hf : ContinuousOn f U) {lo hi : ℝ}
    (hband : ∀ᵐ x ∂volumeOn U, f x ∈ Icc lo hi) :
    ∀ x ∈ U, f x ∈ Icc lo hi := by
  have hlow : (fun x => max (lo - f x) 0) =ᵐ[volumeOn U] 0 :=
    hband.mono fun x hx => max_eq_right (sub_nonpos.mpr hx.1)
  have hhigh : (fun x => max (f x - hi) 0) =ᵐ[volumeOn U] 0 :=
    hband.mono fun x hx => max_eq_right (sub_nonpos.mpr hx.2)
  have h₁ := Measure.eqOn_open_of_ae_eq hlow hU
    ((continuousOn_const.sub hf).sup continuousOn_const) continuousOn_const
  have h₂ := Measure.eqOn_open_of_ae_eq hhigh hU
    ((hf.sub continuousOn_const).sup continuousOn_const) continuousOn_const
  intro x hx
  exact ⟨sub_nonpos.mp ((le_max_left _ _).trans_eq (h₁ hx)),
    sub_nonpos.mp ((le_max_left _ _).trans_eq (h₂ hx))⟩

/-- The local t.harnack bands on the comparison balls imply the shell ratio
in Section 13. The band of width 2 C_H is the local conclusion
of Section 4 with zero weighted interior drift
and exterior drift budget at most one. -/
theorem exists_shell_ratio_of_annular_harnack (d : ℕ) (hd : 3 ≤ d)
    (CH : ℝ) (hCH : 0 ≤ CH) :
    ∃ S : ℝ, 2 ≤ S ∧
    ∀ S' : ℝ, S ≤ S' →
    ∀ (U : Set (Vec d)) (c : Vec d) (r : ℝ), 0 < r →
    ∀ u : Vec d → ℝ, ContinuousOn u U → (∀ x ∈ U, 0 < u x) →
      (∀ z ∈ euclideanSphere c (3.5 * r), euclideanBall z (0.04 * r) ⊆ U) →
      (∀ z ∈ euclideanSphere c (3.5 * r), ∃ lo hi : ℝ, hi - lo ≤ 2 * CH ∧
        ∀ᵐ x ∂volumeOn (euclideanBall z (0.04 * r)), Real.log (u x) ∈ Icc lo hi) →
      ∀ x ∈ euclideanSphere c (3.5 * r), ∀ y ∈ euclideanSphere c (3.5 * r),
        u x ≤ S' * u y := by
  obtain ⟨M, hM⟩ := exists_annulus_oscillation_constant d hd
  let S := max 2 (Real.exp (M * (2 * CH)))
  refine ⟨S, le_max_left _ _, ?_⟩
  intro S' hS U c r hr u hu hp hsub hband x hx y hy
  let f := Real.log ∘ u
  have hf : ContinuousOn f U := Real.continuousOn_log.comp hu fun z hz => (hp z hz).ne'
  have hlocal (z : Vec d) (hz : z ∈ euclideanSphere c (3.5 * r)) :
      ∀ v ∈ euclideanBall z (0.04 * r), ∀ w ∈ euclideanBall z (0.04 * r),
        |f v - f w| ≤ 2 * CH := by
    obtain ⟨l, k, hwidth, hband⟩ := hband z hz
    have hb := band_of_continuous_of_ae (isOpen_euclideanBall _ _) (hf.mono (hsub z hz)) hband
    intro v hv w hw
    obtain ⟨hv₀, hv₁⟩ := hb v hv
    obtain ⟨hw₀, hw₁⟩ := hb w hw
    exact abs_le.mpr ⟨by linarith only [hv₀, hw₁, hwidth],
      by linarith only [hv₁, hw₀, hwidth]⟩
  have hlog := (le_abs_self (f x - f y)).trans
    (hM c r hr f (2 * CH) (mul_nonneg zero_le_two hCH) hlocal x hx y hy)
  have hxs := hsub x hx (center_mem_euclideanBall x (mul_pos (by norm_num) hr))
  have hys := hsub y hy (center_mem_euclideanBall y (mul_pos (by norm_num) hr))
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hlog)
  change Real.exp (Real.log (u x)) ≤ Real.exp (M * (2 * CH) + Real.log (u y)) at he
  rw [Real.exp_add, Real.exp_log (hp x hxs), Real.exp_log (hp y hys)] at he
  exact he.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hS) (hp y hys).le)

end IsotropicDrift.Foundations.UnitCore
