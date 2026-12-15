/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.RoundAnnulus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A finite cover of a round annulus by sets visible from interior balls

The cover used for the annular Poincaré estimates and Section 7 of an earlier version comes from compactness of the sphere.
For points in each patch and in its associated interior ball, the straight
segment stays outside the inner sphere by projection on the radial direction.
-/

public section

open Set Metric
open scoped Pointwise Topology

namespace IsotropicDrift.Foundations

open PDE

/-- Normalize a nonzero vector to an outward unit direction. -/
@[expose] noncomputable def radialUnit {d : ℕ} (x : Vec d) : Vec d :=
  (vecEuclideanNorm x)⁻¹ • x

/-- The normalized direction of a nonzero vector has Euclidean norm one. -/
theorem norm_radialUnit {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    vecEuclideanNorm (radialUnit x) = 1 := by
  have h := vecEuclideanNorm_pos_iff.mpr hx
  rw [radialUnit, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr h),
    inv_mul_cancel₀ h.ne']

private theorem norm_smul_radialUnit {d : ℕ} {x : Vec d}
    (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    vecEuclideanNorm (t • radialUnit x) = t := by
  rw [vecEuclideanNorm_smul, abs_of_pos ht, norm_radialUnit hx, mul_one]

/-- The radius times the normalized direction recovers the original vector. -/
theorem norm_smul_radialUnit_self {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    vecEuclideanNorm x • radialUnit x = x := by
  rw [radialUnit, smul_smul, mul_inv_cancel₀ (vecEuclideanNorm_pos_iff.mpr hx).ne', one_smul]

/-- Positive dilation preserves the normalized direction. -/
theorem radialUnit_smul {d : ℕ} (x : Vec d) {a : ℝ} (ha : 0 < a) :
    radialUnit (a • x) = radialUnit x := by
  rw [radialUnit, vecEuclideanNorm_smul, abs_of_pos ha, smul_smul, mul_inv, mul_comm a⁻¹,
    mul_assoc, inv_mul_cancel₀ ha.ne', mul_one, radialUnit]

private theorem continuousOn_radialUnit {d : ℕ} :
    ContinuousOn (radialUnit (d := d)) {x | x ≠ 0} := by
  unfold radialUnit
  refine (continuous_vecEuclideanNorm.continuousOn.inv₀ ?_).smul continuous_id.continuousOn
  exact fun _ hx => (vecEuclideanNorm_pos_iff.mpr hx).ne'

/-- A concentric open round annulus of positive inner radius is preconnected in dimension at
least two. The ambient product norm is used only for the topology of the parameter sphere. -/
theorem isPreconnected_roundAnnulus_zero {d : ℕ} (hd : 2 ≤ d) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) : IsPreconnected (roundAnnulus (0 : Vec d) r R) := by
  have hfin : Module.finrank ℝ (Vec d) = d := by simp [Vec]
  have hrank : 1 < Module.rank ℝ (Vec d) := by
    rw [← Module.finrank_eq_rank, hfin]
    exact_mod_cast (show 1 < d by omega)
  let S := Metric.sphere (0 : Vec d) 1 ×ˢ Ioo r R
  let f : (Vec d × ℝ) → Vec d := fun p => p.2 • radialUnit p.1
  have hnonzero {v : Vec d} (hv : v ∈ Metric.sphere (0 : Vec d) 1) : v ≠ 0 := by
    rintro rfl
    exact zero_ne_one (by simpa only [Metric.mem_sphere, dist_self] using hv)
  have hS : IsPreconnected S :=
    (isConnected_sphere hrank (0 : Vec d) zero_le_one).isPreconnected.prod isPreconnected_Ioo
  have hf : ContinuousOn f S :=
    continuous_snd.continuousOn.smul
      (continuousOn_radialUnit.comp continuous_fst.continuousOn fun _ hp => hnonzero hp.1)
  have heq : Set.image f S = roundAnnulus (0 : Vec d) r R := by
    ext x
    rw [mem_roundAnnulus hr.le (hr.trans hrR)]
    simp only [sub_zero]
    constructor
    · rintro ⟨⟨v, t⟩, hp, rfl⟩
      change r < vecEuclideanNorm (t • radialUnit v) ∧ vecEuclideanNorm (t • radialUnit v) < R
      rw [norm_smul_radialUnit (hnonzero hp.1) (hr.trans hp.2.1)]
      exact hp.2
    · intro hx
      have hx0 : x ≠ 0 := vecEuclideanNorm_pos_iff.mp (hr.trans hx.1)
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨(‖x‖⁻¹ • x, vecEuclideanNorm x), ⟨?_, hx⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
      · change vecEuclideanNorm x • radialUnit (‖x‖⁻¹ • x) = x
        rw [radialUnit_smul x (inv_pos.mpr hn), norm_smul_radialUnit_self hx0]
  rw [← heq]
  exact hS.image f hf

private theorem continuous_vecDot_right {d : ℕ} (v : Vec d) :
    Continuous (fun x : Vec d => vecDot x v) := by
  unfold vecDot
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

private theorem vecDot_smul {d : ℕ} (a : ℝ) (x y : Vec d) :
    vecDot x (a • y) = a * vecDot x y := by
  unfold vecDot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem vecDot_add {d : ℕ} (x y z : Vec d) :
    vecDot x (y + z) = vecDot x y + vecDot x z := by
  unfold vecDot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, mul_add]

private theorem vecDot_radialUnit_self {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    vecDot (radialUnit x) x = vecEuclideanNorm x := by
  rw [vecDot_comm, radialUnit, vecDot_smul, ← vecNormSq, ← vecEuclideanNorm_sq]
  have h := (vecEuclideanNorm_pos_iff.mpr hx).ne'
  field_simp

private theorem norm_lt_add_of_mem_ball {d : ℕ} {x y : Vec d} {e : ℝ} (he : 0 < e)
    (hy : y ∈ euclideanBall x e) : vecEuclideanNorm y < vecEuclideanNorm x + e := by
  have h := (mem_euclideanBall_iff_vecEuclideanNorm_lt he).mp hy
  calc
    vecEuclideanNorm y = vecEuclideanNorm ((y - x) + x) := by rw [sub_add_cancel]
    _ ≤ vecEuclideanNorm (y - x) + vecEuclideanNorm x := vecEuclideanNorm_add_le _ _
    _ < vecEuclideanNorm x + e := by linarith

private theorem dot_le_norm_of_unit {d : ℕ} {v x : Vec d} (hv : vecEuclideanNorm v = 1) :
    vecDot v x ≤ vecEuclideanNorm x := by
  have h := abs_vecDot_le_vecEuclideanNorm_mul v x
  rw [hv, one_mul] at h
  exact (le_abs_self _).trans h

private theorem dot_anchor_lt {d : ℕ} {v x b : Vec d} {e : ℝ}
    (hv : vecEuclideanNorm v = 1) (he : 0 < e) (hb : b ∈ euclideanBall x e) :
    vecDot v x < vecDot v b + e := by
  have hs := dot_le_norm_of_unit (x := x - b) hv
  have hnorm := (mem_euclideanBall_iff_vecEuclideanNorm_lt he).mp hb
  rw [vecEuclideanNorm_sub_comm] at hnorm
  have hsum : vecDot v x = vecDot v (x - b) + vecDot v b := by
    rw [← vecDot_add, sub_add_cancel]
  linarith

private theorem segment_mem_of_dot {d : ℕ} {v x b : Vec d} {r R t : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) (ht : t ∈ Icc (0 : ℝ) 1)
    (hv : vecEuclideanNorm v = 1) (hx : vecEuclideanNorm x < R)
    (hb : vecEuclideanNorm b < R) (hxd : r < vecDot v x) (hbd : r < vecDot v b) :
    (1 - t) • x + t • b ∈ roundAnnulus (0 : Vec d) r R := by
  rw [mem_roundAnnulus hr hR, sub_zero]
  by_cases ht0 : t = 0
  · subst t
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using
      And.intro (hxd.trans_le (dot_le_norm_of_unit hv)) hx
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hsum : (1 - t) + t = 1 := sub_add_cancel _ _
  constructor
  · refine lt_of_lt_of_le ?_ (dot_le_norm_of_unit hv)
    rw [vecDot_add, vecDot_smul, vecDot_smul]
    have h := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxd.le ht')
      (mul_lt_mul_of_pos_left hbd htpos)
    rwa [← add_mul, hsum, one_mul] at h
  · refine (vecEuclideanNorm_add_le _ _).trans_lt ?_
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_nonneg ht', abs_of_nonneg ht.1]
    have h := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le ht')
      (mul_lt_mul_of_pos_left hb htpos)
    rwa [← add_mul, hsum, one_mul] at h

/-- A centred round annulus has a finite open cover whose patches each see an interior
round ball along straight segments. The cover and balls depend only on the radii and dimension. -/
theorem exists_segment_cover_roundAnnulus {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ∃ (ι : Type) (_ : Fintype ι) (A B : ι → Set (Vec d)),
      (⋃ i, A i) = roundAnnulus (0 : Vec d) r R ∧
      (∀ i, IsOpen (A i) ∧ (A i).Nonempty) ∧
      (∀ i, ∃ c e, 0 < e ∧ B i = euclideanBall c e ∧ B i ⊆ roundAnnulus (0 : Vec d) r R) ∧
      ∀ i x, x ∈ A i → ∀ b, b ∈ B i → ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • x + t • b ∈ roundAnnulus (0 : Vec d) r R := by
  classical
  let W := roundAnnulus (0 : Vec d) r R
  let E := {x : Vec d | vecEuclideanNorm x = 1}
  let m := (r + R) / 2
  let ε := (R - r) / 4
  have hm : 0 < m := by dsimp [m]; linarith
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hrm : r + ε < m := by dsimp [m, ε]; linarith
  have hmR : m + ε < R := by dsimp [m, ε]; linarith
  have hR : 0 < R := hr.trans hrR
  let V (v : E) : Set (Vec d) := {y | r + ε < vecDot y (m • (v : Vec d))}
  have hV (v : E) : IsOpen (V v) :=
    isOpen_lt continuous_const (continuous_vecDot_right _)
  have hd (v : E) : vecDot (v : Vec d) (m • (v : Vec d)) = m := by
    rw [vecDot_smul, ← vecNormSq, ← vecEuclideanNorm_sq, v.property, one_pow, mul_one]
  have hE : IsCompact E := by
    refine (isCompact_euclideanClosedBall (0 : Vec d) (R := 1) zero_le_one).of_isClosed_subset
      (isClosed_eq continuous_vecEuclideanNorm continuous_const) ?_
    intro x hx
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one, sub_zero]
    exact hx.le
  have hcov : E ⊆ ⋃ v, V v := fun y hy => mem_iUnion.mpr
    ⟨⟨y, hy⟩, show r + ε < vecDot y (m • y) from (hd ⟨y, hy⟩).symm ▸ hrm⟩
  obtain ⟨I, hI⟩ := hE.elim_finite_subcover V hV hcov
  let A (v : ↥I) := W ∩ radialUnit ⁻¹' V v
  let B (v : ↥I) := euclideanBall (m • (v.1 : Vec d)) ε
  have hWopen : IsOpen W := isOpen_roundAnnulus _ _ _
  have hWmem {x : Vec d} (hx : x ∈ W) :
      r < vecEuclideanNorm x ∧ vecEuclideanNorm x < R := by
    simpa only [sub_zero] using (mem_roundAnnulus hr.le hR).mp hx
  have hnz {x : Vec d} (hx : x ∈ W) : x ≠ 0 :=
    vecEuclideanNorm_pos_iff.mp (hr.trans (hWmem hx).1)
  have hAm (v : ↥I) : IsOpen (A v) :=
    (continuousOn_radialUnit.mono fun _ hx => hnz hx).isOpen_inter_preimage hWopen (hV v)
  have hnv (v : ↥I) : vecEuclideanNorm (m • (v.1 : Vec d)) = m := by
    rw [vecEuclideanNorm_smul, abs_of_pos hm, v.1.property, mul_one]
  refine ⟨↥I, inferInstance, A, B, ?_, ?_, ?_, ?_⟩
  · refine subset_antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hI (norm_radialUnit (hnz hx)))
    obtain ⟨hvI, hvx⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨⟨v, hvI⟩, hx, hvx⟩
  · intro v
    refine ⟨hAm v, m • (v.1 : Vec d), ?_, ?_⟩
    · rw [mem_roundAnnulus hr.le hR, sub_zero, hnv]
      exact ⟨by linarith, by linarith⟩
    · change radialUnit (m • (v.1 : Vec d)) ∈ V v
      rw [radialUnit_smul _ hm, radialUnit, v.1.property, inv_one, one_smul]
      change r + ε < vecDot (v.1 : Vec d) (m • (v.1 : Vec d))
      rwa [hd]
  · intro v
    refine ⟨_, ε, hε, rfl, fun b hb => ?_⟩
    rw [mem_roundAnnulus hr.le hR, sub_zero]
    have hlo := dot_anchor_lt (x := m • (v.1 : Vec d)) v.1.property hε hb
    rw [hd] at hlo
    have hup := norm_lt_add_of_mem_ball hε hb
    rw [hnv] at hup
    exact ⟨lt_of_lt_of_le (by linarith) (dot_le_norm_of_unit v.1.property), hup.trans hmR⟩
  · intro v x hx b hb t ht
    have hx' := hWmem hx.1
    have hv := norm_radialUnit (hnz hx.1)
    have hxd := vecDot_radialUnit_self (hnz hx.1)
    have hbd := dot_anchor_lt (x := m • (v.1 : Vec d)) hv hε hb
    have hVx : r + ε < vecDot (radialUnit x) (m • (v.1 : Vec d)) := hx.2
    have hup := norm_lt_add_of_mem_ball hε hb
    rw [hnv] at hup
    exact segment_mem_of_dot hr.le hR ht hv hx'.2 (hup.trans hmR) (hxd.symm ▸ hx'.1)
      (by linarith)

/-- At the boundary of a round hole, a convex open neighborhood contains an
open reference set visible from all exterior points sufficiently near the boundary point. -/
theorem exists_segment_patch_outside_euclideanClosedBall {d : ℕ} {D : Set (Vec d)}
    (hD : IsOpen D) (hDc : Convex ℝ D) {x p : Vec d} (hxD : x ∈ D)
    {r : ℝ} (hr : 0 < r) (hx : vecEuclideanNorm (x - p) = r) :
    ∃ A B : Set (Vec d), IsOpen A ∧ x ∈ A ∧ IsOpen B ∧ B.Nonempty ∧
      B ⊆ D \ euclideanClosedBall p r ∧
      ∀ y ∈ A, y ∉ euclideanClosedBall p r → ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • y + t • b ∈ D \ euclideanClosedBall p r := by
  let v := radialUnit (x - p)
  have hxp : x - p ≠ 0 := vecEuclideanNorm_pos_iff.mp (hx ▸ hr)
  have hv : vecEuclideanNorm v = 1 := norm_radialUnit hxp
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.mp hD x hxD
  let c : Vec d := x + (ε / 2) • v
  have hc : c ∈ D := by
    apply hεD
    rw [Metric.mem_ball, dist_eq_norm, show c - x = (ε / 2) • v by dsimp [c]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε / 2)]
    have hv' : ‖v‖ ≤ 1 := hv ▸ norm_le_vecEuclideanNorm v
    exact (mul_le_of_le_one_right (by positivity) hv').trans_lt (by linarith)
  have hdot : r < vecDot v (c - p) := by
    have heq : c - p = (x - p) + (ε / 2) • v := by dsimp [c]; abel
    rw [heq, vecDot_add, vecDot_smul, vecDot_radialUnit_self hxp, hx,
      ← vecNormSq, ← vecEuclideanNorm_sq, hv, one_pow, mul_one]
    linarith
  let f : (Vec d × Vec d) → ℝ :=
    fun z => vecDot (radialUnit (z.1 - p)) (z.2 - p)
  have hfc : ContinuousAt f (x, c) := by
    have hdir : ContinuousAt (fun y : Vec d => radialUnit (y - p)) x := by
      have hc := continuousAt_id.sub (continuousAt_const (y := p)) (x := x)
      have hcn := continuous_vecEuclideanNorm.continuousAt.comp hc
      exact (hcn.inv₀ (vecEuclideanNorm_pos_iff.mpr hxp).ne').smul hc
    have hl : ContinuousAt (fun z : Vec d × Vec d => radialUnit (z.1 - p)) (x, c) := by
      change ContinuousAt ((fun y : Vec d => radialUnit (y - p)) ∘ Prod.fst) (x, c)
      apply ContinuousAt.comp
      · exact hdir
      · exact continuous_fst.continuousAt
    have hr : ContinuousAt (fun z : Vec d × Vec d => z.2 - p) (x, c) :=
      (continuous_snd.sub continuous_const).continuousAt
    have hpair : Continuous (fun z : Vec d × Vec d => vecDot z.1 z.2) := by
      unfold vecDot
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
    exact hpair.continuousAt.comp (hl.prodMk hr)
  have hN : {z : Vec d × Vec d | r < f z} ∩ (D ×ˢ D) ∈ 𝓝 (x, c) :=
    Filter.inter_mem (hfc (isOpen_Ioi.mem_nhds hdot)) (prod_mem_nhds (hD.mem_nhds hxD) (hD.mem_nhds hc))
  obtain ⟨A, B, hA, hAx, hB, hBc, hsub⟩ := mem_nhds_prod_iff'.mp hN
  refine ⟨A, B, hA, hAx, hB, ⟨c, hBc⟩, ?_, ?_⟩
  · intro b hb
    have h := hsub (mk_mem_prod hAx hb)
    refine ⟨h.2.2, ?_⟩
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr.le, not_le]
    exact h.1.trans_le (dot_le_norm_of_unit hv)
  · intro y hy hyout b hb t ht
    obtain ⟨hvb, hyD, hbD⟩ := hsub (mk_mem_prod hy hb)
    have hys : r < vecEuclideanNorm (y - p) :=
      not_le.mp (fun h => hyout ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr.le).mpr h))
    have hy0 : y - p ≠ 0 := vecEuclideanNorm_pos_iff.mp (hr.trans hys)
    have hunit : vecEuclideanNorm (radialUnit (y - p)) = 1 := norm_radialUnit hy0
    refine ⟨hDc hyD hbD (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _), ?_⟩
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr.le, not_le]
    have heq : (1 - t) • y + t • b - p = (1 - t) • (y - p) + t • (b - p) := by module
    rw [heq]
    refine lt_of_lt_of_le ?_ (dot_le_norm_of_unit hunit)
    rw [vecDot_add, vecDot_smul, vecDot_smul, vecDot_radialUnit_self hy0]
    by_cases ht0 : t = 0
    · simpa only [ht0, sub_zero, one_mul, zero_mul, add_zero] using hys
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have h := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hys.le (sub_nonneg.mpr ht.2))
      (mul_lt_mul_of_pos_left (show r < vecDot (radialUnit (y - p)) (b - p) from hvb) htpos)
    rwa [← add_mul, sub_add_cancel, one_mul] at h

/-- Intersecting a concentric annulus with a convex region stable under positive
dilation preserves preconnectedness, provided the region excludes the origin. -/
theorem isPreconnected_roundAnnulus_inter_cone {d : ℕ} {K : Set (Vec d)}
    (hK : Convex ℝ K) (hK₀ : (0 : Vec d) ∉ K)
    (hScale : ∀ x ∈ K, ∀ a : ℝ, 0 < a → a • x ∈ K)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsPreconnected (roundAnnulus (0 : Vec d) r R ∩ K) := by
  let S := K ×ˢ Ioo r R
  let f : (Vec d × ℝ) → Vec d := fun p => p.2 • radialUnit p.1
  have hnz (x : Vec d) (hx : x ∈ K) : x ≠ 0 := fun he => hK₀ (he ▸ hx)
  have hf : ContinuousOn f S :=
    continuous_snd.continuousOn.smul
      (continuousOn_radialUnit.comp continuous_fst.continuousOn fun p hp => hnz p.1 hp.1)
  have he : Set.image f S = roundAnnulus (0 : Vec d) r R ∩ K := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have hx0 := hnz x hx
      have ht0 := hr.trans ht.1
      refine ⟨?_, hScale _ (hScale x hx _ (inv_pos.mpr (vecEuclideanNorm_pos_iff.mpr hx0)))
        t ht0⟩
      rw [mem_roundAnnulus hr.le (hr.trans hrR), sub_zero, norm_smul_radialUnit hx0 ht0]
      exact ht
    · rintro ⟨hy, hyK⟩
      have hyR := (mem_roundAnnulus hr.le (hr.trans hrR)).mp hy
      simp only [sub_zero] at hyR
      exact ⟨⟨y, vecEuclideanNorm y⟩, ⟨hyK, hyR⟩, norm_smul_radialUnit_self (hnz y hyK)⟩
  rw [← he]
  exact (hK.isPreconnected.prod isPreconnected_Ioo).image f hf

/-- The round annulus intersected with an open convex cone admits a finite
cover by patches visible from interior balls. This handles the straightened
orthant sectors of Section 4 of an earlier version without reflection across their faces. -/
theorem exists_segment_cover_roundAnnulus_inter_cone {d : ℕ} {K : Set (Vec d)}
    (hK : IsOpen K) (hKc : Convex ℝ K) (hK₀ : (0 : Vec d) ∉ K)
    (hScale : ∀ x ∈ K, ∀ a : ℝ, 0 < a → a • x ∈ K)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (ι : Type) (_ : Fintype ι) (A B : ι → Set (Vec d)),
      (⋃ i, A i) = roundAnnulus (0 : Vec d) r R ∩ K ∧
      (∀ i, IsOpen (A i) ∧ (A i).Nonempty) ∧
      (∀ i, ∃ c e, 0 < e ∧ B i = euclideanBall c e ∧
        B i ⊆ roundAnnulus (0 : Vec d) r R ∩ K) ∧
      ∀ i x, x ∈ A i → ∀ b, b ∈ B i → ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • x + t • b ∈ roundAnnulus (0 : Vec d) r R ∩ K := by
  classical
  let W := roundAnnulus (0 : Vec d) r R ∩ K
  let S := {x : Vec d | vecEuclideanNorm x = 1}
  let E := closure (S ∩ K)
  have hES : E ⊆ S := closure_minimal inter_subset_left
    (isClosed_eq continuous_vecEuclideanNorm continuous_const)
  have hS : IsCompact S := by
    refine (isCompact_euclideanClosedBall (0 : Vec d) (R := 1) zero_le_one).of_isClosed_subset
      (isClosed_eq continuous_vecEuclideanNorm continuous_const) ?_
    intro x hx
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one, sub_zero]
    exact hx.le
  have hE : IsCompact E := hS.of_isClosed_subset isClosed_closure hES
  have hW : IsOpen W := (isOpen_roundAnnulus _ _ _).inter hK
  have hR := hr.trans hrR
  have hWmem {x : Vec d} (hx : x ∈ W) :
      r < vecEuclideanNorm x ∧ vecEuclideanNorm x < R := by
    simpa only [sub_zero] using (mem_roundAnnulus hr.le hR).mp hx.1
  have hnz (x : Vec d) (hx : x ∈ W) : x ≠ 0 := fun he => hK₀ (he ▸ hx.2)
  let m := (r + R) / 2
  have hmr : r < m := by dsimp [m]; linarith only [hrR]
  have hmR : m < R := by dsimp [m]; linarith only [hrR]
  have hm0 : 0 < m := hr.trans hmr
  have hlocal (v : E) : ∃ c : Vec d, ∃ ε : ℝ, 0 < ε ∧ c ∈ W ∧
      euclideanBall c ε ⊆ W ∧ r + ε < vecDot (v : Vec d) c := by
    let O : Set (Vec d) := {y | r < vecDot (v : Vec d) (m • y)}
    have hdot' : Continuous (fun y : Vec d => vecDot (v : Vec d) (m • y)) := by
      simp only [vecDot_comm (v : Vec d)]
      exact (continuous_vecDot_right (v : Vec d)).comp ((continuous_id : Continuous (id : Vec d → Vec d)).const_smul m)
    have hO : IsOpen O := isOpen_lt continuous_const hdot'
    have hvO : (v : Vec d) ∈ O := by
      change r < vecDot (v : Vec d) (m • (v : Vec d))
      rw [vecDot_smul, ← vecNormSq, ← vecEuclideanNorm_sq, show vecEuclideanNorm
        (v : Vec d) = 1 from hES v.property, one_pow, mul_one]
      exact hmr
    obtain ⟨w, hwO, hw⟩ := mem_closure_iff.mp v.property O hO hvO
    let c : Vec d := m • w
    have hc : c ∈ W := by
      refine ⟨?_, hScale w hw.2 m hm0⟩
      rw [mem_roundAnnulus hr.le hR, sub_zero, vecEuclideanNorm_smul, abs_of_pos hm0,
        show vecEuclideanNorm w = 1 from hw.1, mul_one]
      exact ⟨hmr, hmR⟩
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hW c hc
    change r < vecDot (v : Vec d) c at hwO
    let ε := min δ ((vecDot (v : Vec d) c - r) / 2)
    have hε : 0 < ε := lt_min hδ (half_pos (sub_pos.mpr hwO))
    refine ⟨c, ε, hε, hc, ?_, ?_⟩
    · exact (euclideanBall_subset_supBall hε).trans
        ((Metric.ball_subset_ball (min_le_left _ _)).trans hδW)
    · have h : ε ≤ (vecDot (v : Vec d) c - r) / 2 := min_le_right _ _
      linarith only [h, hwO]
  choose c ε hε hc hball hdot using hlocal
  let V (v : E) : Set (Vec d) := {y | r + ε v < vecDot y (c v)}
  have hV (v : E) : IsOpen (V v) :=
    isOpen_lt continuous_const (continuous_vecDot_right _)
  have hcov : E ⊆ ⋃ v, V v := fun y hy => mem_iUnion.mpr
    ⟨⟨y, hy⟩, hdot ⟨y, hy⟩⟩
  obtain ⟨I, hI⟩ := hE.elim_finite_subcover V hV hcov
  let A (v : ↥I) := W ∩ radialUnit ⁻¹' V v.1
  let B (v : ↥I) := euclideanBall (c v.1) (ε v.1)
  refine ⟨↥I, inferInstance, A, B, ?_, ?_, ?_, ?_⟩
  · refine subset_antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    have hxE : radialUnit x ∈ E :=
      subset_closure ⟨norm_radialUnit (hnz x hx),
        hScale x hx.2 _ (inv_pos.mpr (vecEuclideanNorm_pos_iff.mpr (hnz x hx)))⟩
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hI hxE)
    obtain ⟨hvI, hvx⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨⟨v, hvI⟩, hx, hvx⟩
  · intro v
    have hv₀ := hES v.1.property
    refine ⟨(continuousOn_radialUnit.mono hnz).isOpen_inter_preimage hW (hV v.1),
      c v.1, hc v.1, ?_⟩
    change r + ε v.1 < vecDot (radialUnit (c v.1)) (c v.1)
    rw [vecDot_radialUnit_self (hnz _ (hc v.1))]
    exact (hdot v.1).trans_le (dot_le_norm_of_unit hv₀)
  · exact fun v => ⟨c v.1, ε v.1, hε v.1, rfl, hball v.1⟩
  · intro v x hx b hb t ht
    have hx' := hWmem hx.1
    have hb' := hball v.1 hb
    have hd := dot_anchor_lt (x := c v.1) (norm_radialUnit (hnz _ hx.1)) (hε v.1) hb
    have hVx : r + ε v.1 < vecDot (radialUnit x) (c v.1) := hx.2
    refine ⟨segment_mem_of_dot hr.le hR ht (norm_radialUnit (hnz _ hx.1))
      hx'.2 (hWmem hb').2 (by rw [vecDot_radialUnit_self (hnz _ hx.1)]; exact hx'.1)
      (by linarith only [hd, hVx]), ?_⟩
    exact hKc hx.1.2 hb'.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

end IsotropicDrift.Foundations
