/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.ConvexDomain
public import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Star-shaped sectors of a round annulus

Section 7 of an earlier version and the annular lift of
Section 2 of an earlier version. The projection on the source direction provides
the inner clearance of every segment to a ball of averaging centres.
-/

public section

open Set

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The open annulus on the native Euclidean carrier. -/
@[expose] def roundAnnulus {d : ℕ} (c : Vec d) (r R : ℝ) : Set (Vec d) :=
  {x | r < vecEuclideanNorm (x - c) ∧ vecEuclideanNorm (x - c) < R}

/-- The region of the annulus within the cone about direction `n` whose
cosine threshold is `α`. -/
@[expose] def annularSector {d : ℕ} (c : Vec d) (r R : ℝ) (n : Vec d) (α : ℝ) : Set (Vec d) :=
  {x | x ∈ roundAnnulus c r R ∧ α * vecEuclideanNorm (x - c) < vecDot (x - c) n}

private theorem vecDot_add_left' {d : ℕ} (x y z : Vec d) :
    vecDot (x + y) z = vecDot x z + vecDot y z := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem vecDot_smul_left' {d : ℕ} (a : ℝ) (x y : Vec d) :
    vecDot (a • x) y = a * vecDot x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem vecDot_self_eq_sq {d : ℕ} (x : Vec d) :
    vecDot x x = vecEuclideanNorm x ^ 2 := by
  rw [vecEuclideanNorm, Real.sq_sqrt (vecNormSq_nonneg x)]
  rfl

private theorem vecDot_le_norm_mul {d : ℕ} (x y : Vec d) :
    vecDot x y ≤ vecEuclideanNorm x * vecEuclideanNorm y :=
  (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul x y)

/-- A round sector is open. -/
theorem isOpen_annularSector {d : ℕ} (c : Vec d) (r R : ℝ) (n : Vec d) (α : ℝ) :
    IsOpen (annularSector c r R n α) := by
  have hnorm : Continuous (fun x : Vec d => vecEuclideanNorm (x - c)) :=
    continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  have hdot : Continuous (fun x : Vec d => vecDot (x - c) n) := by
    unfold vecDot
    fun_prop
  exact (isOpen_lt continuous_const hnorm).inter (isOpen_lt hnorm continuous_const) |>.inter
    (isOpen_lt (continuous_const.mul hnorm) hdot)

private theorem le_dot_of_mem_centerBall {d : ℕ} {c : Vec d} {n y v : Vec d}
    {m δ : ℝ} (hδ : 0 < δ)
    (hy : y ∈ euclideanBall (c + m • n) δ) :
    m * vecDot n v - δ * vecEuclideanNorm v ≤ vecDot (y - c) v := by
  let e := y - (c + m • n)
  have he : vecEuclideanNorm e < δ := (mem_euclideanBall_iff_vecEuclideanNorm_lt hδ).mp hy
  have hparts : y - c = m • n + e := by dsimp only [e]; abel
  rw [hparts, vecDot_add_left', vecDot_smul_left']
  have hdot := abs_vecDot_le_vecEuclideanNorm_mul e v
  have hbd := (mul_le_mul_of_nonneg_right he.le (vecEuclideanNorm_nonneg v))
  linarith only [hdot, hbd, neg_abs_le (vecDot e v)]

private theorem norm_le_of_mem_centerBall {d : ℕ} {c n y : Vec d} {m δ : ℝ}
    (hm : 0 ≤ m) (hn : vecEuclideanNorm n = 1) (hδ : 0 < δ)
    (hy : y ∈ euclideanBall (c + m • n) δ) :
    vecEuclideanNorm (y - c) < m + δ := by
  have he := (mem_euclideanBall_iff_vecEuclideanNorm_lt hδ).mp hy
  have h := vecEuclideanNorm_add_le (m • n) (y - (c + m • n))
  rw [vecEuclideanNorm_smul, abs_of_nonneg hm, hn, mul_one,
    show m • n + (y - (c + m • n)) = y - c by abel] at h
  exact h.trans_lt (add_lt_add_right he _)

/-- The ball of centres sits in the sector when its radius is smaller than
the radial and angular clearances of the centre. -/
theorem euclideanBall_subset_annularSector {d : ℕ} {c n : Vec d} {r R m δ α : ℝ}
    (hm : 0 ≤ m) (hn : vecEuclideanNorm n = 1) (hδ : 0 < δ)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hin : r < m * α - δ) (hout : m + δ < R) (hcone : α * (m + δ) < m - δ) :
    euclideanBall (c + m • n) δ ⊆ annularSector c r R n α := by
  intro y hy
  have hdot := le_dot_of_mem_centerBall (v := n) hδ hy
  rw [vecDot_self_eq_sq, hn, one_pow, mul_one, mul_one] at hdot
  have hN := norm_le_of_mem_centerBall hm hn hδ hy
  have hNv := vecDot_le_norm_mul (y - c) n
  rw [hn, mul_one] at hNv
  have h₁ := mul_le_of_le_one_right hm hα₁
  have h₂ := mul_le_mul_of_nonneg_left hN.le hα₀
  exact ⟨⟨by linarith only [hin, h₁, hdot, hNv], hN.trans hout⟩,
    by linarith only [h₂, hcone, hdot]⟩

private theorem lt_convexCombination {L x y a b : ℝ} (hx : L < x) (hy : L < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : L < a * x + b * y := by
  have hmin : L < min x y := lt_min hx hy
  calc
    L < min x y := hmin
    _ = a * min x y + b * min x y := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)

/-- Every segment joining a source in the sector to a point of the
centre ball stays in the sector. -/
theorem segment_subset_annularSector {d : ℕ} {c n x y : Vec d} {r R m δ α : ℝ}
    (hr : 0 ≤ r) (hm : 0 < m) (hn : vecEuclideanNorm n = 1) (hδ : 0 < δ)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hin : r < m * α - δ) (hout : m + δ < R) (hcone : α * (m + δ) < m - δ)
    (hx : x ∈ annularSector c r R n α) (hy : y ∈ euclideanBall (c + m • n) δ) :
    segment ℝ x y ⊆ annularSector c r R n α := by
  have hysec := euclideanBall_subset_annularSector hm.le hn hδ hα₀ hα₁ hin hout hcone hy
  have hxN : 0 < vecEuclideanNorm (x - c) := hr.trans_lt hx.1.1
  let v := x - c
  have hdoty := le_dot_of_mem_centerBall (v := v) hδ hy
  have hxd : r * vecEuclideanNorm v < vecDot (x - c) v := by
    change _ < vecDot v v
    rw [vecDot_self_eq_sq, pow_two]
    exact mul_lt_mul_of_pos_right hx.1.1 hxN
  have hyd : r * vecEuclideanNorm v < vecDot (y - c) v := by
    have h₁ := mul_lt_mul_of_pos_right hin hxN
    have h₂ := mul_lt_mul_of_pos_left (show α * vecEuclideanNorm v < vecDot n v by
      rw [vecDot_comm n v]
      exact hx.2) hm
    nlinarith only [h₁, h₂, hdoty]
  rintro w ⟨a, b, ha, hb, hab, rfl⟩
  have hw : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    rw [smul_sub, smul_sub]
    have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
    calc
      a • x + b • y - c = a • x + b • y - (a • c + b • c) := by rw [hc]
      _ = _ := by abel
  have hnorm := vecEuclideanNorm_add_le (a • (x - c)) (b • (y - c))
  rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb] at hnorm
  rw [← hw] at hnorm
  have hproj : r * vecEuclideanNorm v < vecDot (a • x + b • y - c) v := by
    rw [hw, vecDot_add_left', vecDot_smul_left', vecDot_smul_left']
    exact lt_convexCombination hxd hyd ha hb hab
  have hclear : r < vecEuclideanNorm (a • x + b • y - c) :=
    (mul_lt_mul_iff_of_pos_right hxN).mp (hproj.trans_le (vecDot_le_norm_mul _ _))
  have houter := (lt_convexCombination (neg_lt_neg hx.1.2) (neg_lt_neg hysec.1.2) ha hb hab)
  have hangular : α * vecEuclideanNorm (a • x + b • y - c) <
      vecDot (a • x + b • y - c) n := by
    have hmixed : 0 < a * (vecDot (x - c) n - α * vecEuclideanNorm (x - c)) +
        b * (vecDot (y - c) n - α * vecEuclideanNorm (y - c)) :=
      lt_convexCombination (sub_pos.mpr hx.2) (sub_pos.mpr hysec.2) ha hb hab
    have hbnd := mul_le_mul_of_nonneg_left hnorm hα₀
    rw [hw, vecDot_add_left', vecDot_smul_left', vecDot_smul_left']
    rw [hw] at hbnd
    nlinarith only [hmixed, hbnd]
  exact ⟨⟨hclear, by linarith only [hnorm, houter]⟩, hangular⟩

/-- A finite set of directions covers every annulus by sectors with
the same prescribed cosine threshold smaller than one. -/
theorem exists_finset_annularSector_cover {d : ℕ} (c : Vec d) {r R α : ℝ}
    (hr : 0 ≤ r) (hα : α < 1) :
    ∃ t : Finset {n : Vec d // vecEuclideanNorm n = 1},
      ∀ x ∈ roundAnnulus c r R, ∃ n ∈ t, x ∈ annularSector c r R n.1 α := by
  let S : Set (Vec d) := {u | vecEuclideanNorm u = 1}
  have hS : IsCompact S := by
    apply (isCompact_euclideanClosedBall (0 : Vec d) zero_le_one).of_isClosed_subset
    · exact isClosed_eq continuous_vecEuclideanNorm continuous_const
    · intro u hu
      rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one, sub_zero]
      exact (show vecEuclideanNorm u = 1 from hu).le
  let cap (n : S) : Set (Vec d) := {u | α < vecDot u n.1}
  have hcap (n : S) : IsOpen (cap n) := by
    have hc : Continuous (fun u : Vec d => vecDot u n.1) := by
      unfold vecDot
      fun_prop
    exact isOpen_lt continuous_const hc
  have hcover : S ⊆ ⋃ n : S, cap n := by
    intro u hu
    refine mem_iUnion.mpr ⟨⟨u, hu⟩, ?_⟩
    change α < vecDot u u
    rw [vecDot_self_eq_sq, show vecEuclideanNorm u = 1 from hu, one_pow]
    exact hα
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover cap hcap hcover
  refine ⟨t, fun x hx => ?_⟩
  let q := vecEuclideanNorm (x - c)
  have hq : 0 < q := hr.trans_lt hx.1
  let u : Vec d := q⁻¹ • (x - c)
  have hu : u ∈ S := by
    change vecEuclideanNorm (q⁻¹ • (x - c)) = 1
    rw [vecEuclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hq.le)]
    exact inv_mul_cancel₀ hq.ne'
  obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hu)
  obtain ⟨hnt, hnu⟩ := mem_iUnion.mp hn
  refine ⟨n, hnt, hx, ?_⟩
  change α < vecDot (q⁻¹ • (x - c)) n.1 at hnu
  rw [vecDot_smul_left', ← div_eq_inv_mul] at hnu
  exact (lt_div_iff₀ hq).mp hnu

/-- A round annulus admits a finite sector cover with a common
positive centre radius and star-shaped segments on every patch. -/
theorem exists_starShaped_annularSector_cover {d : ℕ} (c : Vec d) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) :
    ∃ (m δ α : ℝ) (t : Finset {n : Vec d // vecEuclideanNorm n = 1}), 0 < δ ∧
      (∀ x ∈ roundAnnulus c r R, ∃ n ∈ t, x ∈ annularSector c r R n.1 α) ∧
      ∀ n ∈ t, euclideanBall (c + m • n.1) δ ⊆ annularSector c r R n.1 α ∧
        ∀ x ∈ annularSector c r R n.1 α, ∀ y ∈ euclideanBall (c + m • n.1) δ,
          segment ℝ x y ⊆ annularSector c r R n.1 α := by
  let m := (r + R) / 2
  have hrm : r < m := by dsimp only [m]; linarith only [hrR]
  have hmR : m < R := by dsimp only [m]; linarith only [hrR]
  have hm : 0 < m := hr.trans_lt hrm
  let α := (r / m + 1) / 2
  have hrdiv : r / m < 1 := (div_lt_iff₀ hm).2 (by simpa only [one_mul] using hrm)
  have hα₀ : 0 ≤ α := by dsimp only [α]; positivity
  have hα₁ : α < 1 := by dsimp only [α]; linarith only [hrdiv]
  have hαrm : r < m * α := by
    rw [mul_comm]
    apply (div_lt_iff₀ hm).mp
    dsimp only [α]
    linarith only [hrdiv]
  have hαm : 0 < m - α * m := sub_pos.mpr (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hα₁ hm)
  let δ := min (m * α - r) (min (R - m) ((m - α * m) / (α + 1))) / 2
  have hαd : 0 < α + 1 := by positivity
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact div_pos (lt_min (sub_pos.mpr hαrm)
      (lt_min (sub_pos.mpr hmR) (div_pos hαm hαd))) (by norm_num)
  have hδmin : δ < min (m * α - r) (min (R - m) ((m - α * m) / (α + 1))) := by
    dsimp only [δ] at hδ ⊢
    linarith only [hδ]
  have hδ₁ := hδmin.trans_le (min_le_left (m * α - r) _)
  have hδ₂ := (hδmin.trans_le (min_le_right (m * α - r) _)).trans_le (min_le_left (R - m) _)
  have hδ₃ := (hδmin.trans_le (min_le_right (m * α - r) _)).trans_le (min_le_right (R - m) _)
  have hcone : α * (m + δ) < m - δ := by
    have h := (lt_div_iff₀ hαd).mp hδ₃
    nlinarith only [h]
  obtain ⟨t, ht⟩ := exists_finset_annularSector_cover c (R := R) hr hα₁
  refine ⟨m, δ, α, t, hδ, ht, fun n _ => ?_⟩
  exact ⟨euclideanBall_subset_annularSector hm.le n.2 hδ hα₀ hα₁.le
      (by linarith only [hδ₁]) (by linarith only [hδ₂]) hcone,
    fun x hx y hy => segment_subset_annularSector hr hm n.2 hδ hα₀ hα₁.le
      (by linarith only [hδ₁]) (by linarith only [hδ₂]) hcone hx hy⟩

end IsotropicDrift.Foundations.Bogovskii
