/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.Contacts
import IsotropicDrift.Proofs.Enlargement.ExteriorRay
public import IsotropicDrift.Proofs.Enlargement.MoveProgress
import IsotropicDrift.Proofs.Enlargement.TrialBounds
import IsotropicDrift.Proofs.Enlargement.TriggerDepth
import IsotropicDrift.Foundations.GeomGram.LeastNorm
import IsotropicDrift.Foundations.GeomGram.Radial
import Mathlib.Tactic.Linarith

/-!
# Trigger geometry across moves

An earlier trigger is used at the center and radius it had when it triggered.
Only containment of that open ball in the current higher union is needed.
-/

public section

open Set PDE IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem norm_sub_triangle (a b c : Vec d) :
    vecEuclideanNorm (a - c) ≤ vecEuclideanNorm (a - b) + vecEuclideanNorm (b - c) := by
  simpa only [sub_add_sub_cancel] using vecEuclideanNorm_add_le (a - b) (b - c)

private theorem radius_budget {R H : ℝ} (hR : 0 ≤ R)
    (hsmall : R ≤ enlargementRadiusRatio d * H) :
    (10000 * (10 * Real.sqrt d + 1)^2 * mAttach d) * R ≤ H := by
  let s := 10 * Real.sqrt (d : ℝ)
  let M := mAttach d
  let D := (d : ℝ) + 1
  have hM : 0 < M := two_pos.trans_le (mAttach_ge_two d)
  have hs : 0 ≤ s := by positivity
  have hD : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg d)
  change R ≤ 1 / (100000 * (s + 1)^2 * M * D) * H at hsmall
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hsmall
  have hbase : 0 ≤ 100000 * (s + 1)^2 * M := by positivity
  calc
    _ ≤ (100000 * (s + 1)^2 * M) * R := by
      apply mul_le_mul_of_nonneg_right _ hR
      gcongr; norm_num
    _ ≤ (100000 * (s + 1)^2 * M * D) * R :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hbase hD) hR
    _ ≤ H := by rwa [mul_comm]

theorem enlargement_distance_budget {R H L : ℝ} (hR : 0 < R)
    (hsmall : R ≤ enlargementRadiusRatio d * H)
    (hL : H - (10 * Real.sqrt d) * R ≤ L) :
    (200 * (10 * Real.sqrt d + 1)^2 * mAttach d) * R + (10 * Real.sqrt d) * R ≤ L := by
  let s := 10 * Real.sqrt (d : ℝ)
  let M := mAttach d
  have hs : 0 ≤ s := by positivity
  have hA : 0 ≤ (s + 1)^2 * M := by
    have := mAttach_ge_two d
    positivity
  have hsq : s ≤ (s + 1)^2 * M := by
    apply (show s ≤ (s + 1)^2 by nlinarith only [hs, sq_nonneg s]).trans
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith only [mAttach_ge_two d])
  have hB := radius_budget hR.le hsmall
  change (10000 * (s + 1)^2 * M) * R ≤ H at hB
  change H - s * R ≤ L at hL
  change 200 * (s + 1)^2 * M * R + s * R ≤ L
  have hh := mul_le_mul_of_nonneg_right hsq hR.le
  have ha := mul_nonneg hA hR.le
  linarith only [hB, hL, hh, ha]

private theorem quadratic_error {R H L V : ℝ} (hR : 0 < R)
    (hsmall : R ≤ enlargementRadiusRatio d * H)
    (hL : H - (10 * Real.sqrt d) * R ≤ L)
    (hV : 0 ≤ V) (hVR : V ≤ (10 * Real.sqrt d) * R) :
    V < L ∧ V^2 / (2 * (L - V)) ≤ 0.01 * R := by
  let s := 10 * Real.sqrt (d : ℝ)
  let M := mAttach d
  have hs : 0 ≤ s := by positivity
  have hM : 0 < M := two_pos.trans_le (mAttach_ge_two d)
  have hA : 0 < 200 * (s + 1)^2 * M * R := by positivity
  have hB := enlargement_distance_budget hR hsmall hL
  change 200 * (s + 1)^2 * M * R + s * R ≤ L at hB
  change V ≤ s * R at hVR
  have hlt : V < L := by linarith only [hB, hVR, hA]
  refine ⟨hlt, (div_le_iff₀ (by linarith only [hlt])).2 ?_⟩
  have hv := pow_le_pow_left₀ hV hVR 2
  have hsq : s^2 ≤ 4 * (s + 1)^2 * M := by
    have h₀ : s^2 ≤ (s + 1)^2 := by nlinarith only [hs]
    have h₁ : 1 ≤ 4 * M := by linarith only [mAttach_ge_two d]
    calc
      _ ≤ (s + 1)^2 := h₀
      _ ≤ 4 * (s + 1)^2 * M := by
        have h := le_mul_of_one_le_right (sq_nonneg (s + 1)) h₁
        linarith only [h]
  have h₀ := mul_le_mul_of_nonneg_right hsq (sq_nonneg R)
  have h₁ := mul_le_mul_of_nonneg_right (show 200 * (s + 1)^2 * M * R ≤ L - V by
    linarith only [hB, hVR]) (show 0 ≤ 0.02 * R by positivity)
  nlinarith only [hv, h₀, h₁]

theorem enlargement_norm_lower_of_contact {U : Set (LBall d)} {q : Vec d × ℝ}
    {C : LBall d} (hC : C ∈ contactBalls U q) :
    C.radius - (10 * Real.sqrt d) * q.2 ≤ vecEuclideanNorm (q.1 - C.center) := by
  obtain ⟨z, ⟨hzC, _⟩, hzq⟩ := hC.2
  have htri := norm_sub_triangle z q.1 C.center
  have h := norm_eq_radius_of_frontier hzC
  change vecEuclideanNorm (z - q.1) < (10 * Real.sqrt d) * q.2 at hzq
  linarith only [htri, h, hzq]

private theorem norm_lower_of_exterior {U : Set (LBall d)} {q : Vec d × ℝ}
    {C : LBall d} {w : Vec d} (hw : w ∈ eBall q.1 q.2) (hout : w ∉ ballsUnion U)
    (hsub : C.ball ⊆ ballsUnion U) :
    C.radius - q.2 ≤ vecEuclideanNorm (q.1 - C.center) := by
  have hH : C.radius ≤ vecEuclideanNorm (w - C.center) := le_of_not_gt fun h => hout (hsub h)
  have htri := norm_sub_triangle w q.1 C.center
  change vecEuclideanNorm (w - q.1) < q.2 at hw
  linarith only [hH, htri, hw]

theorem enlargement_dot_unitNormal_change {p z a v : Vec d} {R H : ℝ}
    (hR : 0 < R) (hsmall : R ≤ enlargementRadiusRatio d * H)
    (hL : H - (10 * Real.sqrt d) * R ≤ vecEuclideanNorm (p - a))
    (hz : z ∈ eBall p ((10 * Real.sqrt d) * R))
    (hv : vecEuclideanNorm v ≤ (10 * Real.sqrt d) * R) :
    vecDot v (unitNormal a p) - 0.01 * R ≤ vecDot v (unitNormal a z) := by
  let s := 10 * Real.sqrt (d : ℝ)
  let M := mAttach d
  let L := vecEuclideanNorm (p - a)
  have hs : 0 ≤ s := by positivity
  have hM : 2 ≤ M := mAttach_ge_two d
  have hMp : 0 < M := two_pos.trans_le hM
  have hB := enlargement_distance_budget hR hsmall hL
  change 200 * (s + 1)^2 * M * R + s * R ≤ L at hB
  have hpL : 0 < L := (show 0 < 200 * (s + 1)^2 * M * R + s * R by positivity).trans_le hB
  have hp : p ≠ a := fun h => (vecEuclideanNorm_pos_iff.mp hpL) (sub_eq_zero.mpr h)
  have hchange := vecEuclideanNorm_radialDir_add_sub_le hp (z - p)
  rw [show p + (z - p) = z by abel] at hchange
  change vecEuclideanNorm (unitNormal a z - unitNormal a p) ≤ _ at hchange
  have hsmall' : vecEuclideanNorm (unitNormal a z - unitNormal a p) ≤ 2 * s * R / L := by
    apply hchange.trans (div_le_div_of_nonneg_right _ hpL.le)
    change vecEuclideanNorm (z - p) < s * R at hz
    linarith only [hz]
  have hdot := (le_abs_self _).trans
    (abs_vecDot_le_vecEuclideanNorm_mul v (unitNormal a p - unitNormal a z))
  rw [vecEuclideanNorm_sub_comm, vecDot_eq_dotProduct, dotProduct_sub,
    ← vecDot_eq_dotProduct, ← vecDot_eq_dotProduct] at hdot
  have hmul := mul_le_mul hv hsmall' (vecEuclideanNorm_nonneg _) (by positivity : 0 ≤ s * R)
  have herr : s * R * (2 * s * R / L) ≤ 0.01 * R := by
    rw [← mul_div_assoc, div_le_iff₀ hpL]
    have hsq : s^2 ≤ (s + 1)^2 * M :=
      (show s^2 ≤ (s + 1)^2 by nlinarith only [hs]).trans
        (le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hM]))
    have ha := mul_le_mul_of_nonneg_right hsq (sq_nonneg R)
    have hb := mul_le_mul_of_nonneg_right hB (show 0 ≤ 0.01 * R by positivity)
    have hc : 0 ≤ s * R * R := by positivity
    nlinarith only [ha, hb, hc]
  linarith only [hdot, hmul, herr]

private theorem move_direction {U : Set (LBall d)} {q q' : Vec d × ℝ}
    (hR : 0 < q.2) (hstep : MoveStep U q q')
    (hpair : ((fun C : LBall d => unitNormal C.center q.1) '' contactBalls U q).Pairwise
      fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v) :
    ∃ v : Vec d, vecEuclideanNorm v = (mAttach d - 2) * q.2 ∧
      q'.1 = q.1 - v ∧ q'.2 = mAttach d * q.2 ∧
      ∀ C ∈ contactBalls U q, 4 * q.2 < vecDot v (unitNormal C.center q.1) := by
  obtain ⟨_, _, hne, u, hu, _, hmin, hp, hr⟩ := hstep
  have huunit : ∀ x ∈ (fun C : LBall d => unitNormal C.center q.1) '' contactBalls U q,
      vecEuclideanNorm x = 1 := by
    rintro _ ⟨C, hC, rfl⟩
    exact vecEuclideanNorm_radialDir (hne C hC)
  obtain ⟨hv, hd⟩ := inv_sqrt_lt_vecDot_normalized_least_norm huunit hpair hu hmin
  let a := Real.sqrt (2 * ((d : ℝ) + 1))
  have ha : 0 < a := by positivity
  have hfac : (mAttach d - 2) * q.2 = 4 * a * q.2 := by unfold mAttach; dsimp [a]; ring
  have hpos : 0 < (mAttach d - 2) * q.2 := by rw [hfac]; positivity
  refine ⟨_, ?_, hp, hr, fun C hC => ?_⟩
  · rw [vecEuclideanNorm_smul, hv, mul_one, abs_of_pos hpos]
  · rw [vecDot_comm, vecDot_eq_dotProduct, dotProduct_smul, smul_eq_mul,
      ← vecDot_eq_dotProduct]
    have ihn := (hd _ (mem_image_of_mem _ hC)).2
    change a⁻¹ < _ at ihn
    have hh := mul_lt_mul_of_pos_left ihn hpos
    rw [hfac]
    have he : (4 * a * q.2) * a⁻¹ = 4 * q.2 := by field_simp
    rwa [hfac, he] at hh

private theorem change_path {p w v : Vec d} {R : ℝ} (hd : 3 ≤ d)
    (hR : 0 < R) (hw : w ∈ eBall p R)
    (hv : vecEuclideanNorm v ≤ (mAttach d - 0.5) * R) :
    ∀ t ∈ Icc (0 : ℝ) 1, w + t • v ∈ eBall p ((10 * Real.sqrt d) * R) := by
  intro t ht
  change vecEuclideanNorm (w + t • v - p) < _
  have htri := vecEuclideanNorm_add_le (w - p) (t • v)
  rw [show w - p + t • v = w + t • v - p by abel, vecEuclideanNorm_smul,
    abs_of_nonneg ht.1] at htri
  have huv := mul_le_of_le_one_left (vecEuclideanNorm_nonneg v) ht.2
  have hM := mul_le_mul_of_nonneg_right (mAttach_add_one_le_contactFactor hd) hR.le
  change vecEuclideanNorm (w - p) < R at hw
  linarith only [hw, htri, hv, huv, hM, hR]

/-- The displacement of one move, the new trigger depth, and the depth gain
for every earlier trigger already contained in the current higher union. -/
theorem trigger_depths_of_move {U : Set (LBall d)} {q q' : Vec d × ℝ}
    (hd : 3 ≤ d) (hR : 0 < q.2) (hstep : MoveStep U q q')
    (hpair : ((fun C : LBall d => unitNormal C.center q.1) '' contactBalls U q).Pairwise
      fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v)
    (hscale : ∀ C ∈ contactBalls U q, q.2 ≤ enlargementRadiusRatio d * C.radius)
    (hfinite : (ballsMeeting (eBall q.1 (10 * Real.sqrt d * q.2)) U).Finite) :
    vecEuclideanNorm (q'.1 - q.1) = (mAttach d - 2) * q.2 ∧
    (∀ C ∈ nearBalls U q, 1.49 * q.2 < C.radius - vecEuclideanNorm (q'.1 - C.center)) ∧
    ∀ C : LBall d, C.ball ⊆ ballsUnion U → q.2 ≤ enlargementRadiusRatio d * C.radius →
      2 * (C.radius - vecEuclideanNorm (q.1 - C.center)) + 0.48 * q.2 ≤
        C.radius - vecEuclideanNorm (q'.1 - C.center) := by
  obtain ⟨v, hv, hp, _, hdot⟩ := move_direction hR hstep hpair
  have hs := mAttach_add_one_le_contactFactor hd
  have hsR := mul_le_mul_of_nonneg_right hs hR.le
  have hs1 : 1 ≤ 10 * Real.sqrt d := by linarith only [hs, mAttach_ge_two d]
  have hs1R := mul_le_mul_of_nonneg_right hs1 hR.le
  have hv' : vecEuclideanNorm v ≤ (10 * Real.sqrt d) * q.2 := by linarith only [hv, hsR, hR]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, sub_sub_cancel_left, vecEuclideanNorm_neg, hv]
  · intro C hC
    obtain ⟨hlt, herr⟩ := quadratic_error hR (hscale C hC.1) (enlargement_norm_lower_of_contact hC.1)
      (vecEuclideanNorm_nonneg v) hv'
    rw [hp]
    exact new_trigger_depth_after_move hC.2 (hdot C hC.1) hlt herr
  · intro C hsub hCsmall
    obtain ⟨w, hw, hwout⟩ := not_subset.mp hstep.1
    have hdist := norm_lower_of_exterior hw hwout hsub
    have hdist' : C.radius - (10 * Real.sqrt d) * q.2 ≤
        vecEuclideanNorm (q.1 - C.center) := by linarith only [hdist, hs1R]
    obtain ⟨hlt, herr⟩ := quadratic_error hR hCsmall hdist' (vecEuclideanNorm_nonneg v) hv'
    have hne : q.1 ≠ C.center := fun h =>
      (vecEuclideanNorm_pos_iff.mp ((vecEuclideanNorm_nonneg v).trans_lt hlt)) (sub_eq_zero.mpr h)
    let u := unitNormal C.center q.1
    let b := v - (1.5 * q.2) • u
    have hu : vecEuclideanNorm u = 1 := vecEuclideanNorm_radialDir hne
    have hnu : vecEuclideanNorm ((1.5 * q.2) • u) = 1.5 * q.2 := by
      rw [vecEuclideanNorm_smul, hu, mul_one, abs_of_pos (by positivity)]
    have hb : vecEuclideanNorm b ≤ (mAttach d - 0.5) * q.2 := by
      have h := vecEuclideanNorm_add_le v (-((1.5 * q.2) • u))
      rw [← sub_eq_add_neg, vecEuclideanNorm_neg, hv, hnu] at h
      exact h.trans_eq (by ring)
    have hb' : vecEuclideanNorm b ≤ (10 * Real.sqrt d) * q.2 := by
      linarith only [hb, hsR, hR]
    have hpath := change_path hd hR hw hb
    have hseg := segment_outside_ballsUnion hwout hpath hfinite
    have hend : w + b ∉ ballsUnion U := by
      have hsEnd : (1 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
      rw [← one_smul ℝ b]
      refine hseg ?_ 1 hsEnd
      intro t ht A hA _
      have he := enlargement_dot_unitNormal_change hR (hscale A hA) (enlargement_norm_lower_of_contact hA)
        (hpath t ht) hb'
      have hdu := abs_vecDot_le_vecEuclideanNorm_mul u (unitNormal A.center q.1)
      have hAu : vecEuclideanNorm (unitNormal A.center q.1) = 1 :=
        vecEuclideanNorm_radialDir (hstep.2.2.1 _ hA)
      rw [hu, hAu, one_mul] at hdu
      have hdu' := (le_abs_self _).trans hdu
      have hdu'' := mul_le_mul_of_nonneg_left hdu' (show 0 ≤ 1.5 * q.2 by positivity)
      have hdot' := hdot A hA
      have hsplit : vecDot b (unitNormal A.center q.1) =
          vecDot v (unitNormal A.center q.1) -
            (1.5 * q.2) * vecDot u (unitNormal A.center q.1) := by
        dsimp only [b]
        rw [vecDot_eq_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul,
          ← vecDot_eq_dotProduct, ← vecDot_eq_dotProduct]
      linarith only [he, hsplit, hdot', hdu'', hR]
    have hext : w + v - (1.5 * q.2) • u ∉ C.ball := by
      intro hy
      apply hend
      rw [show w + b = w + v - (1.5 * q.2) • u by dsimp only [b]; abel]
      exact hsub hy
    have he : vecEuclideanNorm ((w - q.1) + v - (1.5 * q.2) • u) ≤
        (10 * Real.sqrt d) * q.2 := by
      have h := vecEuclideanNorm_add_le (w - q.1) b
      rw [show (w - q.1) + b = (w - q.1) + v - (1.5 * q.2) • u by dsimp only [b]; abel] at h
      change vecEuclideanNorm (w - q.1) < q.2 at hw
      linarith only [h, hw, hb, hsR, hR]
    obtain ⟨helt, heerr⟩ := quadratic_error hR hCsmall hdist'
      (vecEuclideanNorm_nonneg _) he
    rw [hp]
    exact old_trigger_depth_after_move hne hw hlt herr hext helt heerr

/-- The separation parameter used for packing the normals of the triggers. -/
@[expose] noncomputable def enlargementTriggerGap (d : ℕ) : ℝ :=
  1 / (33 * ((d : ℝ) + 1) * Real.sqrt d)

private theorem radius_budget_half {R H : ℝ} (hR : 0 ≤ R)
    (hsmall : R ≤ enlargementRadiusRatio d * H) :
    2 * (10 * Real.sqrt d) * R ≤ H := by
  let s := 10 * Real.sqrt (d : ℝ)
  let M := mAttach d
  have hs : 0 ≤ s := by positivity
  have hM := mAttach_ge_two d
  have hs2 : s ≤ (s + 1)^2 := by nlinarith only [hs, sq_nonneg s]
  have hl : 2 * s ≤ 10000 * (s + 1)^2 * M := by
    have ht := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ (2 : ℝ) by norm_num)
    have hm := mul_le_mul_of_nonneg_right hM (sq_nonneg (s + 1))
    have hbig : (s + 1)^2 * M ≤ 10000 * (s + 1)^2 * M := by
      have hp : 0 ≤ (s + 1)^2 * M := mul_nonneg (sq_nonneg _) (by linarith only [hM])
      linarith only [hp]
    linarith only [ht, hm, hbig]
  have h := mul_le_mul_of_nonneg_right hl hR
  exact h.trans (radius_budget hR hsmall)

/-- The pre-move center is at distance at least half the trigger's radius
from its center. This denominator stays available when comparing normals. -/
theorem trigger_reference_distance {U : Set (LBall d)} {q : Vec d × ℝ}
    {C : LBall d} (hR : 0 ≤ q.2) (hC : C ∈ contactBalls U q)
    (hsmall : q.2 ≤ enlargementRadiusRatio d * C.radius) :
    C.radius / 2 ≤ vecEuclideanNorm (q.1 - C.center) := by
  have hlo := enlargement_norm_lower_of_contact hC
  have h := radius_budget_half hR hsmall
  linarith only [hlo, h]

private theorem gap_budget (hd : 3 ≤ d) :
    (10 * Real.sqrt d) * (enlargementTriggerGap d + 4 * enlargementRadiusRatio d) <
      varthetaD d := by
  let s := 10 * Real.sqrt (d : ℝ)
  let M := mAttach d
  let D := (d : ℝ) + 1
  have hM : 0 < M := two_pos.trans_le (mAttach_ge_two d)
  have hD : 0 < D := by positivity
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsrt : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
  have hs : 0 ≤ s := by positivity
  have he : s * enlargementTriggerGap d = 10 / (33 * D) := by
    unfold enlargementTriggerGap
    dsimp [s, D]
    field_simp
  have hl : s * (4 * enlargementRadiusRatio d) < 1 / (33 * D) := by
    change s * (4 * (1 / (100000 * (s + 1)^2 * M * D))) < _
    rw [mul_one_div, ← mul_div_assoc,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hM' : 1 ≤ M := by linarith only [mAttach_ge_two d]
    have ha : (s + 1)^2 ≤ (s + 1)^2 * M := le_mul_of_one_le_right (sq_nonneg _) hM'
    have hbase : 132 * s < 100000 * (s + 1)^2 := by
      nlinarith only [hs, sq_nonneg s]
    have hmul := mul_lt_mul_of_pos_right
      (hbase.trans_le (mul_le_mul_of_nonneg_left ha (by norm_num))) hD
    linarith only [hmul]
  change s * _ < 1 / (3 * D)
  rw [mul_add, he, show 1 / (3 * D) = 10 / (33 * D) + 1 / (33 * D) by field_simp; ring]
  exact add_lt_add_right hl _

/-- Two triggers at different moves have separated normals at their respective
pre-move centers. The earlier trigger must still be deep at the later center. -/
theorem trigger_reference_normals_separated {U : Set (LBall d)} {q : Vec d × ℝ}
    {A C : LBall d} {p₀ : Vec d} (hd : 3 ≤ d) (hR : 0 < q.2) (hA : 0 < A.radius)
    (hold : A.ball ⊆ ballsUnion U) (hsmall : q.2 ≤ enlargementRadiusRatio d * A.radius)
    (hdepth : q.2 / (3 * mAttach d) ≤ A.radius - vecEuclideanNorm (q.1 - A.center))
    (href : A.radius / 2 ≤ vecEuclideanNorm (p₀ - A.center))
    (hdrift : vecEuclideanNorm (q.1 - p₀) ≤ q.2)
    (hout : ¬ eBall q.1 q.2 ⊆ ballsUnion U)
    (hC : C ∈ nearBalls U q)
    (htrigger : C.radius - vecEuclideanNorm (q.1 - C.center) < -(varthetaD d * q.2)) :
    enlargementTriggerGap d <
      vecEuclideanNorm (unitNormal A.center p₀ - unitNormal C.center q.1) := by
  let s := 10 * Real.sqrt (d : ℝ)
  let M := mAttach d
  let L := vecEuclideanNorm (q.1 - A.center)
  have hs0 : 0 ≤ s := by positivity
  have hs : 1 ≤ s := by linarith only [mAttach_add_one_le_contactFactor hd, mAttach_ge_two d]
  have hM : 0 < M := two_pos.trans_le (mAttach_ge_two d)
  obtain ⟨w, hw, hwout⟩ := not_subset.mp hout
  have hL := norm_lower_of_exterior hw hwout hold
  have hLs : A.radius - s * q.2 ≤ L := by
    have h := mul_le_mul_of_nonneg_right hs hR.le
    linarith only [hL, h]
  have hbound := enlargement_distance_budget hR hsmall hLs
  change 200 * (s + 1)^2 * M * q.2 + s * q.2 ≤ L at hbound
  have hLp : 0 < L :=
    (show 0 < 200 * (s + 1)^2 * M * q.2 + s * q.2 by positivity).trans_le hbound
  have hne : q.1 ≠ A.center := fun h => (vecEuclideanNorm_pos_iff.mp hLp) (sub_eq_zero.mpr h)
  have hcurv : (s * q.2)^2 / (2 * L) ≤ q.2 / (3 * M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ha := mul_le_mul_of_nonneg_right (show s^2 ≤ (s + 1)^2 by nlinarith only [hs0])
      (show 0 ≤ 3 * M * q.2^2 by positivity)
    have hb := mul_le_mul_of_nonneg_right hbound (show 0 ≤ 2 * q.2 by positivity)
    have hc : 0 ≤ (s + 1)^2 * M * q.2^2 := by positivity
    have hc' : 0 ≤ s * q.2^2 := by positivity
    nlinarith only [ha, hb, hc, hc']
  have hnear := trigger_normals_separate hne hA.le hold hC htrigger (hcurv.trans hdepth)
  have hp₀ : p₀ ≠ A.center := by
    intro he
    rw [he, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at href
    linarith only [href, hA]
  have hpdist : 0 < vecEuclideanNorm (p₀ - A.center) := by linarith only [href, hA]
  have hchange := vecEuclideanNorm_radialDir_add_sub_le hp₀ (q.1 - p₀)
  rw [show p₀ + (q.1 - p₀) = q.1 by abel] at hchange
  change vecEuclideanNorm (unitNormal A.center q.1 - unitNormal A.center p₀) ≤ _ at hchange
  have hchange' : vecEuclideanNorm (unitNormal A.center q.1 - unitNormal A.center p₀) ≤
      4 * enlargementRadiusRatio d := by
    refine hchange.trans ((div_le_iff₀ hpdist).2 ?_)
    have hmul := mul_le_mul_of_nonneg_left href
      (show 0 ≤ 4 * enlargementRadiusRatio d by linarith only [enlargementRadiusRatio_pos d])
    linarith only [hmul, hsmall, hdrift]
  have htri := norm_sub_triangle (unitNormal A.center q.1) (unitNormal A.center p₀)
    (unitNormal C.center q.1)
  by_contra! hclose
  have hle := mul_le_mul_of_nonneg_left
    (show vecEuclideanNorm (unitNormal A.center q.1 - unitNormal C.center q.1) ≤
      enlargementTriggerGap d + 4 * enlargementRadiusRatio d by
      linarith only [htri, hchange', hclose]) (show 0 ≤ s * q.2 by positivity)
  have hb := mul_lt_mul_of_pos_right (gap_budget hd) hR
  change s * _ * q.2 < _ at hb
  change _ ≤ (s * q.2) * _ at hnear
  linarith only [hnear, hle, hb]

end IsotropicDrift.Construction

end
