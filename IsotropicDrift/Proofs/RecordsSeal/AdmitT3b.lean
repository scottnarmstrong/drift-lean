/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Proofs.RecordsSeal.MergeData
public import IsotropicDrift.Proofs.RecordsSeal.InCore
import IsotropicDrift.Proofs.RecordsSeal.CoreLabels
import IsotropicDrift.Proofs.RecordsSeal.NoRejAbsorb
import IsotropicDrift.Proofs.RecordsSeal.CoreInvariant
import IsotropicDrift.Proofs.RecordsSeal.Geom
import IsotropicDrift.Proofs.RepairConseq.MergeAncestry
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.Merge.Isolation
import IsotropicDrift.Proofs.Repair.AbsorptionInputs
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# `p.records`, step 7: the second clause of (T3) (Section 13)

A component of `𝒦_n` meeting the annulus of a core of `γ` lies in a hole `D` with root label `β` of
generation `k`, so has diameter at most `2.02 r_D = 6.06 r̂_β`. If `k ≤ n - 4` the windows bound it by
the radius of the core; if `k ≥ n - 3` the ball of `β` was retained in round `k`, isolated from the
ball of the core after round `k`, which is therefore smaller than the core; the core has absorbed
a label `β'` of a later generation, and `6 r̂_{β'} ≤ r_core`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

open IsotropicDrift.Construction.UpdateRecords

variable {d : ℕ}

/-- A closed ball inside another has its center within the difference of the radii. -/
theorem recordsSeal_norm_le_of_closedEBall_subset {c y : Vec d} {ϱ r : ℝ} (hd : 0 < d)
    (hϱ : 0 ≤ ϱ) (h : closedEBall c ϱ ⊆ closedEBall y r) : vecEuclideanNorm (c - y) + ϱ ≤ r := by
  by_cases hcy : c = y
  · subst hcy
    have := MBall.radius_le_of_carrier_subset (A := (⟨c, ϱ, 0, (∅ : Set ℕ)⟩ : MBall d ℕ))
      (M := ⟨c, r, 0, ∅⟩) ⟨0, hd⟩ hϱ h
    simp only [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
    exact this
  · set v := vecEuclideanNorm (c - y) with hv
    have hvpos : 0 < v := (vecEuclideanNorm_nonneg _).lt_of_ne fun h0 =>
      hcy (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp h0.symm))
    let p : Vec d := c + (ϱ / v) • (c - y)
    have hp : p ∈ closedEBall c ϱ := by
      change vecEuclideanNorm (p - c) ≤ ϱ
      rw [show p - c = (ϱ / v) • (c - y) by simp [p], vecEuclideanNorm_smul, ← hv,
        abs_of_nonneg (div_nonneg hϱ hvpos.le)]
      exact le_of_eq (by field_simp)
    have hp' := h hp
    change vecEuclideanNorm (p - y) ≤ r at hp'
    have : p - y = (1 + ϱ / v) • (c - y) := by
      simp only [p]; module
    rw [this, vecEuclideanNorm_smul, ← hv, abs_of_nonneg (by positivity)] at hp'
    have e : (1 + ϱ / v) * v = v + ϱ := by field_simp
    linarith only [hp', e]

/-- **(T3), second clause** (Section 13). `M` is `min{γ_*, r_{t-9}^{-.25τ}}`. -/
theorem recordsSeal_T3_second (hd : 0 < d) (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ} {u T : ℝ}
    {N : ℕ} {γ : GroupBall d} {M : ℝ} (H : MergeData c n z u T N) (HD : HoleData c n T)
    (hM : 0 ≤ M)
    (hcompD : ∀ x ∈ oldObstacle c.p (c.st n).labels, ∃ D ∈ c.holes n,
      connectedComponentIn (oldObstacle c.p (c.st n).labels) x ⊆ D.carrier)
    (hgeo : ∀ co ∈ groupCores γ, co ∈ c.cores (c.activeAfter n) n ∧
      ∀ x ∈ closedEBall co.center (4 * co.radius), x ∈ cube (latticePoint z) (40 * T))
    (hS1 : ∀ β ∈ (c.st n).labels, β.generation + 4 ≤ n →
      6.06 * (cRad d * β.radius) ≤ M * c.bRad (n - 8))
    (hS2 : ∀ β ∈ (c.st n).labels, n < β.generation + 4 → ∀ β' ∈ (c.st n).labels,
      β.generation < β'.generation → 6.06 * (cRad d * β.radius) ≤ M * (6 * (cRad d * β'.radius))) :
    ∀ co ∈ groupCores γ, ∀ x ∈ oldObstacle c.p (c.st n).labels ∩
        (closedEBall co.center (4 * co.radius) \ eBall co.center (2 * co.radius)),
      ∀ y ∈ connectedComponentIn (oldObstacle c.p (c.st n).labels) x,
        ∀ y' ∈ connectedComponentIn (oldObstacle c.p (c.st n).labels) x,
          vecEuclideanNorm (y - y') ≤ M * co.radius := by
  intro co hco x ⟨hxK, hx4, hx2⟩ y hy y' hy'
  obtain ⟨hcore, hcube⟩ := hgeo co hco
  obtain ⟨D, hD, hcomp⟩ := hcompD x hxK
  obtain ⟨hDsub, β, hβ, hcen, hroot⟩ := HD.hroots D hD
  obtain ⟨hgen9, hgenn⟩ := HD.hgen β hβ
  have hβr : 0 < β.radius := (H.hH.1.1 β hβ).1
  have hcr : 0 ≤ cRad d * β.radius := mul_nonneg (cRad_pos d).le hβr.le
  have hxD : x ∈ D.carrier := hcomp (mem_connectedComponentIn hxK)
  -- the diameter of the hole
  have hdiam : vecEuclideanNorm (y - y') ≤ 6.06 * (cRad d * β.radius) := by
    have h1 : vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius := hDsub (hcomp hy)
    have h2 : vecEuclideanNorm (y' - D.rootCenter) < 1.01 * D.rootRadius := hDsub (hcomp hy')
    have h3 := norm_sub_triangle y D.rootCenter y'
    rw [vecEuclideanNorm_sub_comm D.rootCenter y'] at h3
    rw [hroot] at h1 h2
    linarith only [h1, h2, h3]
  -- the core carries a record of the window
  obtain ⟨⟨q, hq⟩, hall⟩ := recordsSeal_coresAfter_inv c H.hu H.hA H.hIn H.hH H.hLabel
    (n + 1 - max 9 (n - 3)) hcore
  obtain ⟨hrq, h1q, h2q, hcl⟩ := hall q hq
  have hbq := H.hb q.date
  obtain ⟨kk, hkk⟩ := IsRecord.cluster_nonempty hrq.2 hbq
  obtain ⟨yy, rr, hleast⟩ := IsRecord.exists_leastBall hrq.2 hbq
  have hbr : c.bRad q.date ≤ rr := IsRecord.bRad_le_radius hd hrq.2 hbq hleast
  have hrr : rr ≤ co.radius := hleast.2 co.center co.radius (fun w hw => hcl hw)
  have hbmono : c.bRad (n - 8) ≤ c.bRad q.date := by
    unfold RepairCtx.bRad
    exact mul_le_mul_of_nonneg_left (hierarchy_radius_mono c.p.S (by omega)) (by positivity)
  have hcorerad : c.bRad (n - 8) ≤ co.radius := hbmono.trans (hbr.trans hrr)
  have hbpos : 0 < c.bRad (n - 8) := H.hb _
  by_cases hold : β.generation + 4 ≤ n
  · calc vecEuclideanNorm (y - y') ≤ 6.06 * (cRad d * β.radius) := hdiam
      _ ≤ M * c.bRad (n - 8) := hS1 β hβ hold
      _ ≤ M * co.radius := mul_le_mul_of_nonneg_left hcorerad hM
  · set k := β.generation with hkdef
    set j := k - max 9 (n - 3) with hjdef
    have hmax : max 9 (n - 3) ≤ k := by omega
    have hkj : k = max 9 (n - 3) + j := by omega
    set m := n + 1 - max 9 (n - 3) with hmdef
    have hjm : j < m := by omega
    have hrc : 0 < co.radius := lt_of_lt_of_le hbpos hcorerad
    -- the hole lies in the ball of its root label
    have hDL : D.carrier ⊆ (RepairCtx.labelBall β).carrier := by
      intro w hw
      have := hDsub hw
      change vecEuclideanNorm (w - β.center) ≤ 6 * (cRad d * β.radius)
      have h' : vecEuclideanNorm (w - D.rootCenter) < 1.01 * D.rootRadius := this
      rw [hcen, hroot] at h'
      linarith only [h', hcr]
    have hLmeet : ((RepairCtx.labelBall β).carrier ∩ cube (latticePoint z) (40 * T)).Nonempty :=
      ⟨x, hDL hxD, hcube x hx4⟩
    have hLF : RepairCtx.labelBall β ∈ absorbInputs c (c.activeAfter n) n j :=
      Or.inr ⟨β, hβ, hkj, rfl⟩
    have hIj := (coresAfter_input_and_absorption c n H.hu H.hIn H.hH H.hLabel j).2
    have hui0 : 0 ≤ (28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * u :=
      mul_nonneg (by positivity) H.hu
    obtain ⟨M₂, hM₂, hsub₂, -⟩ := recordsSeal_absorb_retained c (T := T) (Rw := 40 * T) (N := N)
      (j := j) H.hn H.hu H.hA H.hb H.hIn H.hH H.hLabel H.hlab rfl (by linarith only [H.hT])
      (by linarith only [H.hc1 j hjm, hui0]) (H.hc2 j hjm) H.hNW H.hcap (H.hcapL j hjm) H.hcnt
      hLF hLmeet
    -- the ball of the core after round `j`
    obtain ⟨b₁, hb₁, hq₁, hsub₁⟩ := recordsSeal_core_ancestor H (q := q) m co hcore hq (j + 1)
      (by omega)
    have hb₁m : b₁ ∈ mergeOutput 6 (c.p.capW1 n) (absorbInputs c (c.activeAfter n) n j) := hb₁.1
    obtain ⟨-, hall₁⟩ := recordsSeal_coresAfter_inv c H.hu H.hA H.hIn H.hH H.hLabel (j + 1) hb₁
    obtain ⟨-, -, -, hcl₁⟩ := hall₁ q hq₁
    have hϱ0 : 0 ≤ b₁.radius := by
      have hk1 : kk ∈ b₁.carrier := hcl₁ hkk
      exact (vecEuclideanNorm_nonneg _).trans hk1
    have hxM₂ : x ∈ M₂.carrier := hsub₂ (hDL hxD)
    have hr₂0 : 0 ≤ M₂.radius := (vecEuclideanNorm_nonneg _).trans hxM₂
    have hx4' : vecEuclideanNorm (x - co.center) ≤ 4 * co.radius := hx4
    have hx2' : 2 * co.radius ≤ vecEuclideanNorm (x - co.center) := not_lt.mp hx2
    have hcoreb₁ := recordsSeal_core_growth H j hb₁ hq₁ m (by omega) co hcore hq
    by_cases hM₂b : M₂ = b₁
    · subst hM₂b
      have hxco : x ∈ co.carrier := hsub₁ hxM₂
      have : vecEuclideanNorm (x - co.center) ≤ co.radius := hxco
      linarith only [this, hx2', hrc]
    · have hiso := mergeOutput_isolated_of_pos_weight (D := 6) (W := c.p.capW1 n)
        (fun B hB => (hIj.1 B hB).2.2.1) hb₁m hM₂ (Ne.symm hM₂b)
      have hnj : ¬ vecEuclideanNorm (b₁.center - M₂.center) ≤ 6 * (b₁.radius + M₂.radius) := hiso
      push Not at hnj
      have hxM : vecEuclideanNorm (x - M₂.center) ≤ M₂.radius := hxM₂
      have t1 := norm_sub_triangle b₁.center x M₂.center
      rw [vecEuclideanNorm_sub_comm b₁.center x] at t1
      have hctr := recordsSeal_norm_le_of_closedEBall_subset hd hϱ0 hsub₁
      have t2 := norm_sub_triangle x co.center b₁.center
      rw [vecEuclideanNorm_sub_comm co.center b₁.center] at t2
      have hϱr : b₁.radius < co.radius := by
        change vecEuclideanNorm (b₁.center - co.center) + b₁.radius ≤ co.radius at hctr
        linarith only [hnj, hxM, t1, t2, hctr, hx4', hr₂0, hrc]
      -- the core has absorbed a label of a later generation
      have hlater : ∃ β', Sum.inr β' ∈ co.ancestry ∧ max 9 (n - 3) + j < β'.generation := by
        by_contra hno
        push Not at hno
        have heq := hcoreb₁.2 (fun β' hβ' => hno β' hβ')
        have hrle := MBall.radius_le_of_carrier_subset (A := co) (M := b₁) ⟨0, hd⟩ hrc.le
          (heq ▸ Subset.rfl)
        linarith only [hrle, hϱr]
      obtain ⟨β', hβ'a, hβ'g⟩ := hlater
      obtain ⟨hβ'l, -, hβ'sub⟩ := recordsSeal_coresAfter_labels H m hcore hβ'a
      have hLr : 0 ≤ (RepairCtx.labelBall β').radius := by
        change 0 ≤ 6 * (cRad d * β'.radius)
        have := (H.hH.1.1 β' hβ'l).1
        exact mul_nonneg (by norm_num) (mul_nonneg (cRad_pos d).le this.le)
      have hr6 := MBall.radius_le_of_carrier_subset (A := RepairCtx.labelBall β') (M := co)
        ⟨0, hd⟩ hLr hβ'sub
      calc vecEuclideanNorm (y - y') ≤ 6.06 * (cRad d * β.radius) := hdiam
        _ ≤ M * (6 * (cRad d * β'.radius)) := hS2 β hβ (by omega) β' hβ'l (by omega)
        _ ≤ M * co.radius := mul_le_mul_of_nonneg_left hr6 hM

end IsotropicDrift.Construction.RecordsSeal

end
