/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Enlargement.MoveProgress
import IsotropicDrift.Proofs.Enlargement.LifetimeGeometry
import IsotropicDrift.Proofs.Enlargement.ExteriorRay
import IsotropicDrift.Proofs.Enlargement.Contacts
import IsotropicDrift.Foundations.GeomGram.LeastNorm
import IsotropicDrift.Foundations.GeomGram.Radial
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith

/-!
# Root and attachment tests for a retained trial

The common direction moves both an interior point and an exterior witness
away from every contact ball. If the interior point were in no contact ball,
the resulting three segments could not cross the boundary of the union.
-/

public section

open Set PDE IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem open_ballsUnion (U : Set (LBall d)) : IsOpen (ballsUnion U) :=
  isOpen_iUnion fun B => isOpen_iUnion fun _ => enlargement_isOpen_eBall B.center B.radius

private theorem attachment_frontier_carrier {U : Set (LBall d)} {q : Vec d × ℝ} {z : Vec d}
    (hz : z ∈ frontier (ballsUnion U)) (hzw : z ∈ eBall q.1 (10 * Real.sqrt d * q.2))
    (hfin : (ballsMeeting (eBall q.1 (10 * Real.sqrt d * q.2)) U).Finite) :
    ∃ C ∈ contactBalls U q, z ∈ frontier C.ball := by
  let W := eBall q.1 (10 * Real.sqrt d * q.2)
  let I := ballsMeeting W U
  have hW : IsOpen W := enlargement_isOpen_eBall _ _
  let : Finite I := hfin
  have hcl : z ∈ closure (⋃ C : I, C.val.ball) := by
    apply mem_closure_iff_nhds'.2
    intro V hV
    obtain ⟨x, hx⟩ := mem_closure_iff_nhds'.1 hz.1 (V ∩ W)
      (Filter.inter_mem hV (hW.mem_nhds hzw))
    obtain ⟨C, hc, hxc⟩ := mem_iUnion₂.mp x.property
    exact ⟨⟨x, mem_iUnion.mpr ⟨⟨C, hc, x, hxc, hx.2⟩, hxc⟩⟩, hx.1⟩
  rw [closure_iUnion_of_finite] at hcl
  obtain ⟨C, hc⟩ := mem_iUnion.mp hcl
  have hC : z ∈ frontier C.val.ball := by
    change z ∈ frontier (eBall C.val.center C.val.radius)
    rw [(enlargement_isOpen_eBall _ _).frontier_eq]
    exact ⟨hc, fun hn => ((open_ballsUnion U).frontier_eq ▸ hz).2
      (mem_iUnion₂_of_mem C.property.1 hn)⟩
  exact ⟨C, ⟨C.property.1, z, ⟨hC, hz⟩, hzw⟩, hC⟩

private theorem norm_lt_of_segment {x y p : Vec d} {r : ℝ} (hx : x ∈ eBall p r) (hy : y ∈ eBall p r) :
    segment ℝ x y ⊆ eBall p r := by
  intro z hz
  rw [segment_eq_image'] at hz
  obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := hz
  change vecEuclideanNorm (x + t • (y - x) - p) < r
  have he : x + t • (y - x) - p = (1 - t) • (x - p) + t • (y - p) := by
    rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
    abel
  rw [he]
  have htri := vecEuclideanNorm_add_le ((1 - t) • (x - p)) (t • (y - p))
  rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr ht₁),
    abs_of_nonneg ht₀] at htri
  change vecEuclideanNorm (x - p) < r at hx
  change vecEuclideanNorm (y - p) < r at hy
  rcases ht₀.eq_or_lt with heq | hp
  · simp only [← heq, sub_zero, one_mul, zero_mul, add_zero] at htri
    simpa only [← heq, sub_zero, one_smul, zero_smul, add_zero] using htri.trans_lt hx
  · have ha := mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht₁)
    have hb := mul_lt_mul_of_pos_left hy hp
    linarith only [htri, ha, hb]

private theorem inside_of_segment_avoids_frontier {U : Set (Vec d)} {x y : Vec d}
    (hU : IsOpen U) (hx : x ∈ U)
    (ha : ∀ z ∈ segment ℝ x y, z ∉ frontier U) : y ∈ U := by
  have hsub : segment ℝ x y ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases h : z ∈ U
    · exact Or.inl h
    · exact Or.inr fun hcl => ha z hz (hU.frontier_eq ▸ ⟨hcl, h⟩)
  have hp : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  have hf := hp.subset_or_subset hU isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun z hz hu => hu (subset_closure hz)) hsub
  exact hf.elim (fun h => h (right_mem_segment ℝ x y))
    (fun h => (h (left_mem_segment ℝ x y) (subset_closure hx)).elim)

private theorem least_direction {U P : Set (LBall d)} {q : Vec d × ℝ}
    (hP : P ⊆ contactBalls U q) (hPne : P.Nonempty) (hPfin : P.Finite)
    (hcenter : ∀ C ∈ contactBalls U q, q.1 ≠ C.center)
    (hpair : ((fun C : LBall d => unitNormal C.center q.1) '' contactBalls U q).Pairwise
      fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v) :
    ∃ u : Vec d, vecEuclideanNorm u = 1 ∧
      ∀ C ∈ P, (Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ < vecDot (unitNormal C.center q.1) u := by
  let A := (fun C : LBall d => unitNormal C.center q.1) '' P
  obtain ⟨v, ⟨hv, hmin⟩, _⟩ := existsUnique_least_norm_convexHull (S := A) (hPfin.image _)
    (hPne.image _)
  have hunit : ∀ z ∈ A, vecEuclideanNorm z = 1 := by
    rintro _ ⟨C, hC, rfl⟩
    exact vecEuclideanNorm_radialDir (hcenter _ (hP hC))
  obtain ⟨hu, hdot⟩ := inv_sqrt_lt_vecDot_normalized_least_norm hunit
    (hpair.mono (image_mono hP)) hv hmin
  exact ⟨_, hu, fun C hc => (hdot _ (mem_image_of_mem _ hc)).2⟩

private theorem displacement_direction {U : Set (LBall d)} {q : Vec d × ℝ} {u : Vec d}
    (hR : 0 < q.2) (hu : vecEuclideanNorm u = 1)
    (hdot : ∀ C ∈ contactBalls U q,
      (Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ < vecDot (unitNormal C.center q.1) u) :
    let v := ((mAttach d - 2) * q.2) • u
    vecEuclideanNorm v = (mAttach d - 2) * q.2 ∧
      ∀ C ∈ contactBalls U q, 4 * q.2 < vecDot v (unitNormal C.center q.1) := by
  let a := Real.sqrt (2 * ((d : ℝ) + 1))
  have ha : 0 < a := by positivity
  have hfac : (mAttach d - 2) * q.2 = 4 * a * q.2 := by unfold mAttach; dsimp [a]; ring
  have hpos : 0 < (mAttach d - 2) * q.2 := by rw [hfac]; positivity
  dsimp only
  constructor
  · rw [vecEuclideanNorm_smul, hu, mul_one, abs_of_pos hpos]
  · intro C hc
    rw [vecDot_eq_dotProduct, smul_dotProduct, smul_eq_mul, ← vecDot_eq_dotProduct, vecDot_comm, hfac]
    have h := mul_lt_mul_of_pos_left (hdot C hc) (show 0 < 4 * a * q.2 by positivity)
    have he : (4 * a * q.2) * a⁻¹ = 4 * q.2 := by field_simp
    rwa [he] at h

private theorem contact_outward_shift {U : Set (LBall d)} {q : Vec d × ℝ} {v : Vec d}
    (hd : 3 ≤ d) (hR : 0 < q.2)
    (hv : vecEuclideanNorm v = (mAttach d - 2) * q.2)
    (hdot : ∀ C ∈ contactBalls U q, 4 * q.2 < vecDot v (unitNormal C.center q.1))
    (hscale : ∀ C ∈ contactBalls U q, q.2 ≤ enlargementRadiusRatio d * C.radius) :
    (∀ z ∈ eBall q.1 (2.5 * q.2), ∀ t ∈ Icc (0 : ℝ) 1,
      z + t • v ∈ eBall q.1 (10 * Real.sqrt d * q.2)) ∧
    ∀ z ∈ eBall q.1 (10 * Real.sqrt d * q.2), ∀ C ∈ contactBalls U q,
      ∀ t : ℝ, 0 ≤ t →
      vecEuclideanNorm (z - C.center) + t * (3.99 * q.2) ≤
        vecEuclideanNorm (z + t • v - C.center) := by
  have hs := mAttach_add_one_le_contactFactor hd
  have hmul := mul_le_mul_of_nonneg_right hs hR.le
  have hv' : vecEuclideanNorm v ≤ 10 * Real.sqrt d * q.2 := by linarith only [hv, hmul, hR]
  constructor
  · intro z hz t ht
    have htri := vecEuclideanNorm_add_le (z - q.1) (t • v)
    rw [show z - q.1 + t • v = z + t • v - q.1 by abel, vecEuclideanNorm_smul,
      abs_of_nonneg ht.1] at htri
    have ht' := mul_le_of_le_one_left (vecEuclideanNorm_nonneg v) ht.2
    change vecEuclideanNorm (z - q.1) < 2.5 * q.2 at hz
    change vecEuclideanNorm (z + t • v - q.1) < 10 * Real.sqrt d * q.2
    linarith only [htri, hv, hmul, hR, hz, ht']
  · intro z hz C hc t ht
    have he := enlargement_dot_unitNormal_change hR (hscale C hc)
      (enlargement_norm_lower_of_contact hc) hz hv'
    have ht' := mul_le_mul_of_nonneg_left (show 3.99 * q.2 ≤ vecDot v (unitNormal C.center z)
      by linarith only [he, hdot C hc]) ht
    have hn := zero_le_norm_add_sub_sub_vecDot C.center z (t • v)
    change 0 ≤ vecEuclideanNorm (z + t • v - C.center) - vecEuclideanNorm (z - C.center) -
      vecDot (t • v) (unitNormal C.center z) at hn
    rw [vecDot_eq_dotProduct, smul_dotProduct, smul_eq_mul, ← vecDot_eq_dotProduct] at hn
    linarith only [ht', hn]

private theorem near_covers_of_direction {U : Set (LBall d)} {q : Vec d × ℝ} {v : Vec d}
    (hd : 3 ≤ d) (hR : 0 < q.2) (hn : ¬ eBall q.1 q.2 ⊆ ballsUnion U)
    (hfin : (ballsMeeting (eBall q.1 (10 * Real.sqrt d * q.2)) U).Finite)
    (hv : vecEuclideanNorm v = (mAttach d - 2) * q.2)
    (hdot : ∀ C ∈ contactBalls U q, 4 * q.2 < vecDot v (unitNormal C.center q.1))
    (hscale : ∀ C ∈ contactBalls U q, q.2 ≤ enlargementRadiusRatio d * C.radius) :
    ∀ z ∈ eBall q.1 (2.5 * q.2), z ∈ ballsUnion U → z ∈ ballsUnion (nearBalls U q) := by
  let W := eBall q.1 (10 * Real.sqrt d * q.2)
  have hU := open_ballsUnion U
  obtain ⟨w, hw, hwout⟩ := not_subset.mp hn
  have hw' : w ∈ eBall q.1 (2.5 * q.2) := by
    change vecEuclideanNorm (w - q.1) < q.2 at hw
    change vecEuclideanNorm (w - q.1) < 2.5 * q.2
    linarith only [hw, hR]
  obtain ⟨hPath, hGain⟩ := contact_outward_shift hd hR hv hdot hscale
  have hzero : (0 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hone : (1 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hIn (z : Vec d) (hz : z ∈ eBall q.1 (2.5 * q.2)) : z ∈ W := by
    simpa only [zero_smul, add_zero] using hPath z hz 0 hzero
  have hEnd (z : Vec d) (hz : z ∈ eBall q.1 (2.5 * q.2)) : z + v ∈ W := by
    simpa only [one_smul] using hPath z hz 1 hone
  have hwOut : w + v ∉ ballsUnion U := by
    have h := segment_outside_ballsUnion hwout (hPath w hw') hfin
    have hDir (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (C : LBall d) (hc : C ∈ contactBalls U q) :
        0 ≤ vecDot v (unitNormal C.center (w + t • v)) := by
      have hsb := mul_le_mul_of_nonneg_right (mAttach_add_one_le_contactFactor hd) hR.le
      have hv' : vecEuclideanNorm v ≤ 10 * Real.sqrt d * q.2 := by linarith only [hv, hsb, hR]
      have he := enlargement_dot_unitNormal_change hR (hscale C hc)
        (enlargement_norm_lower_of_contact hc) (hPath w hw' t ht) hv'
      linarith only [he, hdot C hc, hR]
    simpa only [one_smul] using h (fun t ht C hc _ => hDir t ht C hc) 1 hone
  intro z hz hzU
  by_contra! hzNear
  have hzNot (C : LBall d) (hc : C ∈ contactBalls U q) : C.radius ≤ vecEuclideanNorm (z - C.center) := by
    refine le_of_not_gt fun hh => hzNear ?_
    exact mem_iUnion₂_of_mem (show C ∈ nearBalls U q from ⟨hc, z, hh, hz⟩) hh
  have hzExit : z + v ∈ ballsUnion U := by
    apply inside_of_segment_avoids_frontier hU hzU
    intro y hy hY
    rw [segment_eq_image'] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    change z + t • (z + v - z) ∈ frontier (ballsUnion U) at hY
    rw [add_sub_cancel_left] at hY
    rcases ht.1.eq_or_lt with he | hp
    · rw [← he, zero_smul, add_zero] at hY
      exact (hU.frontier_eq ▸ hY).2 hzU
    obtain ⟨C, hc, hcf⟩ := attachment_frontier_carrier hY (hPath z hz t ht) hfin
    have hi := hGain z (hIn z hz) C hc t ht.1
    have hn := norm_eq_radius_of_frontier hcf
    have hprod : 0 < t * (3.99 * q.2) := by positivity
    linarith only [hi, hn, hzNot C hc, hprod]
  refine hwOut (inside_of_segment_avoids_frontier hU hzExit ?_)
  intro y hy hY
  have hyW := norm_lt_of_segment (hEnd z hz) (hEnd w hw') hy
  obtain ⟨C, hc, hcf⟩ := attachment_frontier_carrier hY hyW hfin
  have hnorm := norm_eq_radius_of_frontier hcf
  have hfar := hGain z (hIn z hz) C hc 1 zero_le_one
  rw [one_mul, one_smul] at hfar
  rw [segment_eq_image'] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have he : w + v - (z + v) = w - z := by abel
  rw [he] at hnorm
  have htDist : vecEuclideanNorm (t • (w - z)) ≤ vecEuclideanNorm (w - z) := by
    rw [vecEuclideanNorm_smul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) ht.2
  have hzw := vecEuclideanNorm_add_le (w - q.1) (q.1 - z)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm q.1 z] at hzw
  have htri := vecEuclideanNorm_add_le (z + v + t • (w - z) - C.center) (-(t • (w - z)))
  rw [show z + v + t • (w - z) - C.center + -(t • (w - z)) = z + v - C.center by abel,
    vecEuclideanNorm_neg] at htri
  change vecEuclideanNorm (w - q.1) < q.2 at hw
  change vecEuclideanNorm (z - q.1) < 2.5 * q.2 at hz
  linarith only [hnorm, hfar, htDist, hzw, htri, hw, hz, hzNot C hc, hR]

private theorem near_covers_retained {U : Set (LBall d)} {q : Vec d × ℝ}
    (hd : 3 ≤ d) (hR : 0 < q.2) (hn : ¬ eBall q.1 q.2 ⊆ ballsUnion U)
    (hfin : (ballsMeeting (eBall q.1 (10 * Real.sqrt d * q.2)) U).Finite)
    (hTfin : (contactBalls U q).Finite)
    (hcenter : ∀ C ∈ contactBalls U q, q.1 ≠ C.center)
    (hpair : ((fun C : LBall d => unitNormal C.center q.1) '' contactBalls U q).Pairwise
      fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v)
    (hscale : ∀ C ∈ contactBalls U q, q.2 ≤ enlargementRadiusRatio d * C.radius) :
    ∀ z ∈ eBall q.1 (2.5 * q.2), z ∈ ballsUnion U → z ∈ ballsUnion (nearBalls U q) := by
  rcases (contactBalls U q).eq_empty_or_nonempty with he | he
  · intro z hz hzU
    obtain ⟨w, hw, hwout⟩ := not_subset.mp hn
    exfalso
    have hs : 2.5 ≤ 10 * Real.sqrt d :=
      by linarith only [mAttach_add_one_le_contactFactor hd, mAttach_ge_two d]
    have hsmul := mul_le_mul_of_nonneg_right hs hR.le
    have hwW : w ∈ eBall q.1 (10 * Real.sqrt d * q.2) :=
      (show vecEuclideanNorm (w - q.1) < q.2 from hw).trans_le (by linarith only [hsmul, hR])
    have hzW : z ∈ eBall q.1 (10 * Real.sqrt d * q.2) :=
      (show vecEuclideanNorm (z - q.1) < 2.5 * q.2 from hz).trans_le hsmul
    refine hwout (inside_of_segment_avoids_frontier (open_ballsUnion U) hzU ?_)
    intro y hy hf
    obtain ⟨C, hc, _⟩ := attachment_frontier_carrier hf (norm_lt_of_segment hzW hwW hy) hfin
    rw [he] at hc
    exact notMem_empty C hc
  · obtain ⟨u, hu, hdot⟩ := least_direction subset_rfl he hTfin hcenter hpair
    obtain ⟨hv, hvd⟩ := displacement_direction hR hu hdot
    exact near_covers_of_direction hd hR hn hfin hv hvd hscale

private theorem parent_angle_margin {d : ℕ} (hd : 3 ≤ d) :
    0.16 ≤ Real.sqrt d * ((Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ / 2 - varthetaD d) := by
  let D := (d : ℝ) + 1
  let a := Real.sqrt (2 * D)
  let t := Real.sqrt (d : ℝ)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < D := by positivity
  have ha : 0 < a := by positivity
  have h₁ : 0.61 * a ≤ t := by
    refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
    rw [mul_pow, show a^2 = 2 * D from Real.sq_sqrt (by positivity)]
    dsimp only [D]
    linarith only [hd']
  have h₂ : t ≤ 0.435 * D := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by
      dsimp only [D]
      nlinarith only [hd', sq_nonneg ((d : ℝ) - 3)]⟩
  have h₁' : 0.61 ≤ t / a := (le_div_iff₀ ha).2 (by simpa only [mul_comm] using h₁)
  have h₂' : t / (3 * D) ≤ 0.145 := (div_le_iff₀ (by positivity)).2 (by linarith only [h₂])
  change _ ≤ t * (a⁻¹ / 2 - 1 / (3 * D))
  rw [mul_sub, ← mul_div_assoc, ← div_eq_mul_inv, mul_one_div]
  linarith only [h₁', h₂']

private theorem attachment_quadratic_error {R H L : ℝ} (hd : 3 ≤ d) (hR : 0 < R)
    (hsize : R ≤ enlargementRadiusRatio d * H) (hL : H - 10 * Real.sqrt d * R ≤ L) :
    R / 2 < L ∧ (R / 2)^2 / (2 * (L - R / 2)) ≤ 0.01 * R / Real.sqrt d := by
  let s := Real.sqrt (d : ℝ)
  let M := mAttach d
  have hs : 1 ≤ s := (Real.le_sqrt (by norm_num) (by positivity)).2 (by exact_mod_cast
    (show 1 ≤ d by omega))
  have hsp : 0 < s := zero_lt_one.trans_le hs
  have h1 := enlargement_distance_budget hR hsize hL
  change 200 * (10 * s + 1)^2 * M * R + (10 * s) * R ≤ L at h1
  have hM := mAttach_ge_two d
  have hA : s ≤ (10 * s + 1)^2 * M := by
    exact (show s ≤ (10 * s + 1)^2 by nlinarith only [hs, sq_nonneg s]).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hM]))
  have hA' := mul_le_mul_of_nonneg_right hA hR.le
  have hS := mul_le_mul_of_nonneg_right hs hR.le
  have hL' : R / 2 < L := by linarith only [h1, hA', hS, hR]
  refine ⟨hL', ?_⟩
  change _ ≤ 0.01 * R / s
  rw [div_le_div_iff₀ (by linarith only [hL']) hsp]
  have h' : 100 * s * R ≤ L - R / 2 := by linarith only [h1, hA', hS, hR]
  have hh := mul_le_mul_of_nonneg_left h' (show 0 ≤ 0.02 * R by positivity)
  have hp : 0 ≤ s * R^2 := by positivity
  nlinarith only [hh, hp]

private theorem parent_geometry {U : Set (LBall d)} {q : Vec d × ℝ} {C : LBall d} {u : Vec d}
    (hd : 3 ≤ d) (hR : 0 < q.2) (hc : C ∈ nearBalls U q)
    (hsize : q.2 ≤ enlargementRadiusRatio d * C.radius) (hu : vecEuclideanNorm u = 1)
    (ha : (Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ < vecDot (unitNormal C.center q.1) u)
    (hr : IsRetainedTrial U q) :
    vecEuclideanNorm (q.1 - C.center) ≤ C.radius + varthetaD d * q.2 ∧
    vecEuclideanNorm (q.1 - C.center) / Real.sqrt (2 * ((d : ℝ) + 1)) ≤ vecDot (q.1 - C.center) u ∧
    eBall (q.1 - (1 / 2 * q.2) • u) (q.2 / (7 * Real.sqrt d)) ⊆ C.ball := by
  let L := vecEuclideanNorm (q.1 - C.center)
  let a := Real.sqrt (2 * ((d : ℝ) + 1))
  let s := Real.sqrt (d : ℝ)
  let v := (1 / 2 * q.2) • u
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  have hnormv : vecEuclideanNorm v = q.2 / 2 := by
    dsimp only [v]
    rw [vecEuclideanNorm_smul, hu, mul_one, abs_of_pos (by positivity)]
    ring
  obtain ⟨hL, hcurv⟩ := attachment_quadratic_error hd hR hsize
    (enlargement_norm_lower_of_contact hc.1)
  have htest := hr.2 C hc
  refine ⟨by linarith only [htest], ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right ha.le (vecEuclideanNorm_nonneg (q.1 - C.center))
    rw [inv_mul_eq_div] at hmul
    change L / a ≤ vecDot (radialDir C.center q.1) u * L at hmul
    rw [mul_comm, vecDot_comm, vecEuclideanNorm_mul_vecDot_radialDir] at hmul
    rwa [vecDot_comm]
  · have hv' : vecEuclideanNorm (-v) < L := by rw [vecEuclideanNorm_neg, hnormv]; exact hL
    have hlin := norm_add_sub_sub_vecDot_le hv'
    rw [vecEuclideanNorm_neg, hnormv, ← sub_eq_add_neg] at hlin
    change vecEuclideanNorm (q.1 - v - C.center) - L -
      vecDot (-v) (unitNormal C.center q.1) ≤ _ at hlin
    have hdv : vecDot (-v) (unitNormal C.center q.1) ≤ -(q.2 * (a⁻¹ / 2)) := by
      dsimp only [v]
      rw [vecDot_eq_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul, ← vecDot_eq_dotProduct,
        vecDot_comm]
      have h := mul_le_mul_of_nonneg_left ha.le (show 0 ≤ 1 / 2 * q.2 by positivity)
      linarith only [h]
    have hmargin : 0.16 / s ≤ a⁻¹ / 2 - varthetaD d := (div_le_iff₀ hs).2 (by
      have hh := parent_angle_margin hd
      change 0.16 ≤ s * (a⁻¹ / 2 - varthetaD d) at hh
      linarith only [hh])
    have hclear := mul_le_mul_of_nonneg_left hmargin hR.le
    have hc' : q.2 / (7 * s) ≤ 0.16 / s * q.2 - 0.01 * q.2 / s := by
      rw [← div_div, div_mul_eq_mul_div, ← sub_div, div_le_div_iff_of_pos_right hs]
      linarith only [hR]
    have hend : vecEuclideanNorm (q.1 - v - C.center) + q.2 / (7 * s) ≤ C.radius := by
      change -(varthetaD d * q.2) ≤ C.radius - L at htest
      linarith only [hlin, hcurv, hdv, hclear, htest, hc']
    intro x hx
    have ht := vecEuclideanNorm_add_le (x - (q.1 - v)) (q.1 - v - C.center)
    rw [sub_add_sub_cancel] at ht
    change vecEuclideanNorm (x - (q.1 - v)) < q.2 / (7 * s) at hx
    change vecEuclideanNorm (x - C.center) < C.radius
    linarith only [ht, hx, hend]

/-- A retained trial satisfies the root or attachment alternative. -/
theorem retained_trial_root_or_attached {W : Set (LBall d)} {B : LBall d}
    (hd : 3 ≤ d) (hR : 0 < B.radius)
    (hr : IsRetainedTrial {C ∈ W | B.label.generation < C.label.generation} (B.center, B.radius))
    (hfin : (ballsMeeting (eBall B.center (10 * Real.sqrt d * B.radius))
      {C ∈ W | B.label.generation < C.label.generation}).Finite)
    (hscale : ∀ C ∈ contactBalls {C ∈ W | B.label.generation < C.label.generation} (B.center, B.radius),
      0 < C.radius ∧ B.radius ≤ enlargementRadiusRatio d * C.radius)
    (hpair : ((fun C : LBall d => unitNormal C.center B.center) ''
      contactBalls {C ∈ W | B.label.generation < C.label.generation} (B.center, B.radius)).Pairwise
      fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v) :
    IsRootBall W B ∨ ∃ (P : Set (LBall d)) (u : Vec d), IsAttachedVia (varthetaD d) W B P u := by
  let U := {C ∈ W | B.label.generation < C.label.generation}
  let q : Vec d × ℝ := (B.center, B.radius)
  let P := nearBalls U q
  have hTfin : (contactBalls U q).Finite := hfin.subset fun C hC => by
    obtain ⟨z, ⟨hzC, _⟩, hzq⟩ := hC.2
    exact ⟨hC.1, (closure_inter_open_nonempty_iff (enlargement_isOpen_eBall _ _)).mp ⟨z, hzC.1, hzq⟩⟩
  have hcenter : ∀ C ∈ contactBalls U q, q.1 ≠ C.center := by
    apply contact_center_ne_of_scale
    intro C hc
    obtain ⟨hp, hsmall⟩ := hscale C hc
    have h := enlargement_ratio_contact hp.le hsmall
    have hcoef : 1 / (12 * ((d : ℝ) + 1)) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      have hd' := Nat.cast_nonneg (α := ℝ) d
      linarith only [hd']
    have hn := h.trans (mul_le_of_le_one_left hp.le hcoef)
    linarith only [hn, hp]
  have hcov := near_covers_retained hd hR hr.1 hfin hTfin hcenter hpair
    (fun C hc => (hscale C hc).2)
  rcases P.eq_empty_or_nonempty with he | he
  · left
    apply eq_empty_iff_forall_notMem.2
    rintro x ⟨hx, hxU⟩
    have hx' : x ∈ eBall q.1 (2.5 * q.2) := by
      change vecEuclideanNorm (x - B.center) < 2.4 * B.radius at hx
      change vecEuclideanNorm (x - B.center) < 2.5 * B.radius
      linarith only [hR, hx]
    obtain ⟨C, hc, _⟩ := mem_iUnion₂.mp (hcov x hx' hxU)
    change C ∈ P at hc
    rw [he] at hc
    exact notMem_empty C hc
  · right
    have hsub : P ⊆ contactBalls U q := fun _ hc => hc.1
    obtain ⟨u, hu, hdots⟩ := least_direction hsub he (hTfin.subset hsub) hcenter hpair
    refine ⟨P, u, he, fun C hc => hc.1.1, hu, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨hx, hxU⟩
        refine ⟨hx, hcov x ?_ hxU⟩
        change vecEuclideanNorm (x - B.center) < 2 * B.radius at hx
        change vecEuclideanNorm (x - B.center) < 2.5 * B.radius
        linarith only [hx, hR]
      · rintro ⟨hx, hxP⟩
        obtain ⟨C, hc, hxc⟩ := mem_iUnion₂.mp hxP
        exact ⟨hx, mem_iUnion₂_of_mem hc.1.1 hxc⟩
    · exact fun C hc => parent_geometry hd hR hc (hscale C hc.1).2 hu (hdots C hc) hr

end IsotropicDrift.Construction

end
