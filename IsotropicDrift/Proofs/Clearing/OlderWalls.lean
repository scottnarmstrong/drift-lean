/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Clearing.ObservationGeometry
import IsotropicDrift.Proofs.Clearing.ClosedParents
import IsotropicDrift.Proofs.Clearing.ObservationAngles
import IsotropicDrift.Proofs.Clearing.RetainedGeometry
public import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The older balls met by the Poincaré seed -/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem sq_dimension_le_cRad (d : ℕ) : (d : ℝ) ^ 2 ≤ cRad d := by
  have hd : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast (Nat.lt_pow_self (n := d) (by decide : 1 < 2)).le
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2
  rw [← pow_mul, Nat.mul_comm d, pow_mul] at hs
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2)
    (by norm_num : (2 : ℝ) ^ 2 ≤ 12) d
  unfold cRad
  linarith only [hs.trans h, pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]

private theorem older_window_numerics (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    let M := observationCutoff d R
    let L := 8 * Real.sqrt (d : ℝ) * R
    let η := 1 / (100 * (d : ℝ))
    0 < η ∧ η ≤ 1 / 100 ∧ 4 * L ≤ η * M ∧ L < cZero d * R ∧
      10 * Real.sqrt d * R ≤ M := by
  intro M L η
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ := zero_lt_one.trans_le hd₁
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd₀
  have hs₁ : 1 ≤ Real.sqrt (d : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd₁
  have hsd : Real.sqrt (d : ℝ) ≤ d := by
    calc
      Real.sqrt (d : ℝ) ≤ Real.sqrt d * Real.sqrt d := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hs₁ hs.le
      _ = _ := Real.mul_self_sqrt hd₀.le
  have hc : (d : ℝ) * Real.sqrt d ≤ cRad d := by
    exact (mul_le_mul_of_nonneg_left hsd hd₀.le).trans (by simpa only [sq] using sq_dimension_le_cRad d)
  have hc' : Real.sqrt (d : ℝ) ≤ cRad d :=
    (le_mul_of_one_le_left hs.le hd₁).trans hc
  have hc₁ : 1 ≤ cRad d := hs₁.trans hc'
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨hη, ?_, ?_, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hd₁])
  · dsimp [η]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc
      4 * L * (100 * (d : ℝ)) = 3200 * ((d : ℝ) * Real.sqrt d) * R := by dsimp [L]; ring
      _ ≤ 3200 * cRad d * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hR.le
      _ ≤ M := by
        dsimp [M, observationCutoff]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hc₁)) hR.le
  · have hm := mul_le_mul_of_nonneg_left hc₁ (show 0 ≤ 20 * Real.sqrt d * 10 ^ 10 by positivity)
    dsimp [L]
    unfold cZero
    apply mul_lt_mul_of_pos_right _ hR
    linarith only [hm, hs]
  · dsimp [M, observationCutoff]
    apply mul_le_mul_of_nonneg_right _ hR.le
    exact (mul_le_mul_of_nonneg_left hc' (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hc₁))

private theorem norm_sub_radius_bound {x : Vec d} {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hRL : R ≤ L) {β : Label d} (hβ : 0 < β.radius)
    (hMeet : (euclideanClosedBall β.center β.radius ∩ euclideanBall x L).Nonempty)
    {w : Vec d} (hw : w ∈ euclideanBall x R) (hwβ : w ∉ euclideanClosedBall β.center β.radius) :
    |vecEuclideanNorm (x - β.center) - β.radius| ≤ L := by
  obtain ⟨y, hy, hyW⟩ := hMeet
  have hy' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hβ.le).mp hy
  have hyW' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hL).mp hyW
  have hw' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hw
  have hwβ' : β.radius < vecEuclideanNorm (w - β.center) :=
    lt_of_not_ge (fun h => hwβ ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hβ.le).mpr h))
  have h₁ := norm_sub_le_path x y β.center
  rw [vecEuclideanNorm_sub_comm x y] at h₁
  have h₂ := norm_sub_le_path w x β.center
  exact abs_le.mpr ⟨by linarith only [h₂, hw', hwβ', hRL], by linarith only [h₁, hyW', hy']⟩

private theorem abs_vecDot_le_shifted {v v' w w' : Vec d}
    (hv' : vecEuclideanNorm v' ≤ 1) (hw : vecEuclideanNorm w ≤ 1)
    {e : ℝ} (hv : vecEuclideanNorm (v - v') ≤ e) (hw' : vecEuclideanNorm (w - w') ≤ e) :
    |vecDot v w| ≤ |vecDot v' w'| + 2 * e := by
  have he : vecDot v w = vecDot v' w' + (vecDot (v - v') w + vecDot v' (w - w')) := by
    simp only [vecDot, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have ha := (abs_vecDot_le_vecEuclideanNorm_mul (v - v') w).trans
    ((mul_le_mul_of_nonneg_left hw (vecEuclideanNorm_nonneg _)).trans (by simpa only [mul_one] using hv))
  have hb := (abs_vecDot_le_vecEuclideanNorm_mul v' (w - w')).trans
    ((mul_le_mul_of_nonneg_right hv' (vecEuclideanNorm_nonneg _)).trans (by simpa only [one_mul] using hw'))
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans ?_) _)
  linarith only [ha, hb]

/-- A finite family of large retained balls covering the older obstacle in
the segment window. The radial normals at the observation center satisfy
the Gram bound for the protected seed (Section 8). -/
theorem exists_clearing_older_walls {n : ℕ} {p : ConstructionParams d} {Bs : Set (Label d)}
    (hd : 3 ≤ d) (hBs : IsFixedObstacleBalls p n Bs)
    (hsep : 100 * (cRad d * cAttach d) ≤ p.K.rSep)
    (hm : 100 ≤ p.K.tau p.α * p.S.mBase)
    (hg : 0 < gHole p.S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1)
    (hG : gHole p.S ≤ (1 / (100 * (d : ℝ))) ^ 2)
    (F : Finset (Label d)) (hF : (↑F : Set (Label d)) ⊆ Bs)
    {x : Vec d} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (hCover : ∀ γ ∈ Bs, (euclideanClosedBall γ.center γ.radius ∩ eBall x (cZero d * R)).Nonempty →
      γ ∈ F)
    (hBig : ∀ γ ∈ F, k < γ.generation → observationCutoff d R < γ.radius)
    (hUnique : ∀ γ ∈ F, ∀ γ' ∈ F, k < γ.generation → γ.generation = γ'.generation → γ = γ')
    (hB : (euclideanBall x R \ obstacleSet Bs).Nonempty) :
    let E := (obstacleSet Bs)ᶜ
    let W := euclideanBall x (8 * Real.sqrt d * R)
    let O := ⋃ γ : {γ ∈ Bs | k < γ.generation}, euclideanClosedBall γ.val.center γ.val.radius
    ∃ Q : Finset (Label d), (↑Q : Set (Label d)) ⊆ Bs ∧
      (∀ γ ∈ Q, 0 < γ.radius ∧ 10 * Real.sqrt d * R ≤ γ.radius ∧
        (3 / 4) * γ.radius ≤ vecEuclideanNorm (x - γ.center)) ∧
      (↑Q : Set (Label d)).Pairwise (fun γ γ' =>
        |vecDot (radialDir γ.center x) (radialDir γ'.center x)| ≤ 1 / (10 * (d : ℝ))) ∧
      O ∩ W ⊆ ⋃ γ : Q, euclideanClosedBall γ.val.center γ.val.radius ∧
      Disjoint E (⋃ γ : Q, euclideanClosedBall γ.val.center γ.val.radius) := by
  classical
  intro E W O
  let M := observationCutoff d R
  let L := 8 * Real.sqrt d * R
  let η := 1 / (100 * (d : ℝ))
  have hd₀ : 0 < d := by omega
  obtain ⟨hη, hη₁, hLM, hLW, hLarge⟩ := older_window_numerics hd₀ hR
  change 0 < η at hη
  change η ≤ 1 / 100 at hη₁
  change 4 * L ≤ η * M at hLM
  change L < cZero d * R at hLW
  change 10 * Real.sqrt d * R ≤ M at hLarge
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd₀
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdR
  have hL : 0 < L := by dsimp [L]; positivity
  have hRL : R ≤ L :=
    (le_mul_of_one_le_left hR.le (by linarith only [hs] : (1 : ℝ) ≤ 8 * Real.sqrt d))
  have hM : 0 < M := (by positivity : 0 < 10 * Real.sqrt d * R).trans_le hLarge
  have hGη : gHole p.S ≤ η := hG.trans (by
    change η ^ 2 ≤ η
    rw [pow_two]
    exact mul_le_of_le_one_left hη.le (hη₁.trans (by norm_num)))
  have hG1 : gHole p.S ≤ 1 := hGη.trans (hη₁.trans (by norm_num))
  have hpos := (clearing_retained_spacing hd hBs hsep hm hg hgs).1
  have hsub {β : Label d} (hβ : β ∈ Bs) : euclideanClosedBall β.center β.radius ⊆ obstacleSet Bs := by
    rw [← clearing_closure_eBall (hpos β hβ).1]
    exact closure_mono fun y hy => mem_iUnion₂.mpr ⟨β, hβ, hy⟩
  have hWF : W ⊆ eBall x (cZero d * R) := fun y hy =>
    ((mem_euclideanBall_iff_vecEuclideanNorm_lt hL).mp hy).trans hLW
  let Qold := F.filter fun γ => k < γ.generation ∧
    (euclideanClosedBall γ.center γ.radius ∩ W).Nonempty
  have toOld (γ : Label d) (hγ : γ ∈ Bs) (hg : k < γ.generation)
      (hW : (euclideanClosedBall γ.center γ.radius ∩ W).Nonempty) : γ ∈ Qold :=
    Finset.mem_filter.mpr ⟨hCover γ hγ (hW.mono (inter_subset_inter_right _ hWF)), hg, hW⟩
  have older_covers (Q : Finset (Label d)) (hQ : (↑Q : Set (Label d)) ⊆ Bs) :
      Disjoint E (⋃ γ : Q, euclideanClosedBall γ.val.center γ.val.radius) := by
    apply Set.disjoint_left.mpr
    rintro y hy hy'
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hy'
    exact hy (hsub (hQ γ.property) hγ)
  by_cases hOld : Qold.Nonempty
  · obtain ⟨β, hβ, he⟩ := Finset.exists_mem_eq_inf' hOld Label.generation
    obtain ⟨hβF, hβgen, hβMeet⟩ := Finset.mem_filter.mp hβ
    have hβB : β ∈ Bs := hF hβF
    have hb := (hpos β hβB).1
    have hBigβ : M < β.radius := hBig β hβF hβgen
    have hℓ : L ≤ β.radius / 4 := by
      have hh := mul_le_mul_of_nonneg_right (hη₁.trans (by norm_num : (1 / 100 : ℝ) ≤ 1)) hM.le
      linarith only [hLM, hh, hBigβ]
    obtain ⟨w, hw, hwK⟩ := hB
    have hDistances (γ : Label d) (hγ : γ ∈ Bs)
        (hMeet : (euclideanClosedBall γ.center γ.radius ∩ W).Nonempty) :
        |vecEuclideanNorm (x - γ.center) - γ.radius| ≤ L :=
      norm_sub_radius_bound hR hL hRL (hpos γ hγ).1 hMeet hw (fun h => hwK (hsub hγ h))
    have hβDist := hDistances β hβB hβMeet
    have h2D : W ⊆ eBall β.center (2 * β.radius) := by
      intro y hy
      have h := norm_sub_le_path y x β.center
      have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hL).mp hy
      change vecEuclideanNorm (y - β.center) < _
      linarith only [h, hy', (abs_le.mp hβDist).2, hℓ, hb]
    obtain ⟨P, _, hP, hPair, hEq⟩ := clearing_retained_closed_parents hd hBs hsep hm hg hgs hβB
    let P' := P.filter fun γ => (euclideanClosedBall γ.center γ.radius ∩ W).Nonempty
    let Q := insert β P'
    have hQ (γ : Label d) (hγ : γ ∈ Q) :
        γ ∈ Bs ∧ (euclideanClosedBall γ.center γ.radius ∩ W).Nonempty ∧ β.radius ≤ γ.radius := by
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact ⟨hβB, hβMeet, le_rfl⟩
      · obtain ⟨hγP, hγMeet⟩ := Finset.mem_filter.mp hγ
        obtain ⟨hγB, _, hγpos, hgap, _⟩ := hP γ hγP
        exact ⟨hγB, hγMeet, hgap.trans (mul_le_of_le_one_left hγpos.le hG1)⟩
    refine ⟨Q, fun γ hγ => (hQ γ hγ).1, ?_, ?_, ?_, older_covers Q (fun γ hγ => (hQ γ hγ).1)⟩
    · intro γ hγ
      obtain ⟨hγB, hγMeet, hγb⟩ := hQ γ hγ
      have hγdist := hDistances γ hγB hγMeet
      exact ⟨(hpos γ hγB).1, hLarge.trans ((le_of_lt hBigβ).trans hγb),
        by linarith only [hℓ, hγb, (abs_le.mp hγdist).1]⟩
    · have hρε : 4 * (L / β.radius) ≤ η := by
        rw [← mul_div_assoc, div_le_iff₀ hb]
        exact hLM.trans (mul_le_mul_of_nonneg_left hBigβ.le hη.le)
      have hdots (γ : Label d) (hγ : γ ∈ P') :
          |vecDot (radialDir β.center x) (radialDir γ.center x)| ≤ 1 / (10 * (d : ℝ)) := by
        obtain ⟨hγP, hγMeet⟩ := Finset.mem_filter.mp hγ
        obtain ⟨hγB, _, hγpos, hgap, hinc⟩ := hP γ hγP
        have hratio := (div_le_iff₀ hγpos).mpr hgap
        have h := abs_radialNormal_dot_le_of_incidence hb
          (hgap.trans (mul_le_of_le_one_left hγpos.le hG1)) hL.le hℓ hβDist
          (hDistances γ hγB hγMeet) hinc
        change |vecDot (radialDir β.center x) (radialDir γ.center x)| ≤ _ at h
        have hηeq : 10 * η = 1 / (10 * (d : ℝ)) := by dsimp [η]; field_simp; norm_num
        rw [← hηeq]
        linarith only [h, hratio, hGη, hρε, hη]
      have hPert (γ : Label d) (hγ : γ ∈ P) :
          vecEuclideanNorm (radialDir γ.center x - radialDir γ.center β.center) ≤ 4 * gHole p.S := by
        obtain ⟨_, _, hγr, hgRatio, hInc⟩ := hP γ hγ
        have hne : β.center ≠ γ.center := by
          intro h
          rw [h, sub_self, vecEuclideanNorm_zero_vec] at hInc
          exact hγr.ne' hInc.symm
        have hn := vecEuclideanNorm_radialDir_add_sub_le hne (x - β.center)
        rw [show β.center + (x - β.center) = x by abel, hInc] at hn
        refine hn.trans ((div_le_iff₀ hγr).mpr ?_)
        have hB := (abs_le.mp hβDist).2
        linarith only [hB, hℓ, hgRatio, hb]
      intro γ hγ γ' hγ' hne
      rcases Finset.mem_insert.mp hγ with rfl | hγp
      · rcases Finset.mem_insert.mp hγ' with rfl | hγ'p
        · exact (hne rfl).elim
        · exact hdots γ' hγ'p
      · rcases Finset.mem_insert.mp hγ' with rfl | hγ'p
        · rw [vecDot_comm]
          exact hdots γ hγp
        · have hp := (Finset.mem_filter.mp hγp).1
          have hp' := (Finset.mem_filter.mp hγ'p).1
          have h := abs_vecDot_le_shifted (vecEuclideanNorm_radialDir_le_one _ _)
            (vecEuclideanNorm_radialDir_le_one _ _) (hPert γ hp) (hPert γ' hp')
          have ha : |vecDot (radialDir γ.center β.center) (radialDir γ'.center β.center)| ≤
              Real.sqrt (gHole p.S) := by
            simpa only [radialDir, (hP γ hp).2.2.2.2, (hP γ' hp').2.2.2.2] using hPair hp hp' hne
          have hh : Real.sqrt (gHole p.S) ≤ η := by
            exact (Real.sqrt_le_sqrt hG).trans_eq (Real.sqrt_sq hη.le)
          have hηeq : 10 * η = 1 / (10 * (d : ℝ)) := by dsimp [η]; field_simp; norm_num
          rw [← hηeq]
          linarith only [h, ha, hh, hGη, hη]
    · rintro y ⟨hyO, hyW⟩
      obtain ⟨γ, hyγ⟩ := mem_iUnion.mp hyO
      have hγQ := toOld γ.val γ.property.1 γ.property.2 ⟨y, hyγ, hyW⟩
      have hγF := (Finset.mem_filter.mp hγQ).1
      have hdate := Finset.inf'_le Label.generation hγQ
      rw [he] at hdate
      rcases lt_or_eq_of_le hdate with hlt | heq
      · have hy' : y ∈ eBall β.center (2 * β.radius) ∩ ⋃ δ : {δ ∈ Bs | β.generation < δ.generation},
            euclideanClosedBall δ.val.center δ.val.radius :=
          ⟨h2D hyW, mem_iUnion.mpr ⟨⟨γ.val, γ.property.1, hlt⟩, hyγ⟩⟩
        rw [hEq] at hy'
        obtain ⟨δ, hyδ⟩ := mem_iUnion.mp hy'.2
        exact mem_iUnion.mpr ⟨⟨δ.val, Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨δ.property, y, hyδ, hyW⟩)⟩, hyδ⟩
      · have h := hUnique β hβF γ.val hγF hβgen heq
        exact mem_iUnion.mpr ⟨⟨β, Finset.mem_insert_self _ _⟩, h ▸ hyγ⟩
  · refine ⟨∅, by simp, by simp, by simp, ?_, older_covers ∅ (by simp)⟩
    rintro y ⟨hyO, hyW⟩
    obtain ⟨γ, hyγ⟩ := mem_iUnion.mp hyO
    exact (hOld ⟨γ.val, toOld γ.val γ.property.1 γ.property.2 ⟨y, hyγ, hyW⟩⟩).elim

end IsotropicDrift.Construction
