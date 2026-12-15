/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IsotropicDrift.Proofs.Clearing.CoveredFraction
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite-removal sparsity for a fixed obstacle -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The volume fraction prescribed for generation `l` in the removal
estimate at Section 8. Generations below nine contain no balls. -/
noncomputable def clearingVolumeFraction (p : ConstructionParams d) (l : ℕ) : ℝ≥0∞ :=
  if 9 ≤ l then ENNReal.ofReal (p.S.r (l - 9) ^ (-((d : ℝ) * p.K.tau p.α / 8))) else 0

theorem tsum_clearingVolumeFraction_le {κ : KitConstants d} {p : ConstructionParams d}
    (h : κ.Standing p) :
    ∑' l, clearingVolumeFraction p l ≤ ENNReal.ofReal κ.vStar := by
  let f (j : ℕ) : ℝ := p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8))
  let e : ℕ ≃ {l : ℕ // 9 ≤ l} :=
    ⟨fun j => ⟨j + 9, by omega⟩, fun l => l.val - 9,
      fun j => Nat.add_sub_cancel j 9, fun l => Subtype.ext (Nat.sub_add_cancel l.property)⟩
  have hS : Function.support (clearingVolumeFraction p) ⊆ {l : ℕ | 9 ≤ l} := by
    intro l hl
    by_contra he
    change ¬ 9 ≤ l at he
    exact hl (by rw [clearingVolumeFraction, ite_eq_right he])
  have hSum : (∑' l, clearingVolumeFraction p l) = ∑' j, ENNReal.ofReal (f j) := calc
    _ = ∑' l : {l : ℕ // 9 ≤ l}, clearingVolumeFraction p l.val :=
      (tsum_subtype_eq_of_support_subset hS).symm
    _ = ∑' j : ℕ, clearingVolumeFraction p (e j).val := (e.tsum_eq _).symm
    _ = _ := rfl
  rw [hSum, ← ENNReal.ofReal_tsum_of_nonneg (f := f)
    (fun j => Real.rpow_nonneg (stage_radius_pos p.S j).le _) h.2.2.2.2.1]
  exact ENNReal.ofReal_le_ofReal h.2.2.2.2.2.1

private theorem double_subset_nominal {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
    {A t : ℝ} {L : Set (LBall d)}
    (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy p.S n H)
    (hL : IsRescaledList H A L) (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    {B : LBall d} (hB : B ∈ obstacleBalls t L) :
    eBall B.center (2 * B.radius) ⊆ eBall B.label.center (6 * cAttach d * (cRad d * B.label.radius)) := by
  obtain ⟨_, _, hR, hshift⟩ := retained_member_bounds hd hH hL hA ht ht' hB
  have hNon : 0 ≤ (cRad d * cAttach d) * B.label.radius :=
    (retained_member_pos hd hH hL ht ht' hB).le.trans hR
  intro x hx
  have h := norm_sub_le_path x B.center B.label.center
  have hx' : PDE.vecEuclideanNorm (x - B.center) < 2 * B.radius := hx
  change PDE.vecEuclideanNorm (x - B.label.center) < _
  calc
    _ < 2 * B.radius + PDE.vecEuclideanNorm (B.center - B.label.center) :=
      h.trans_lt (add_lt_add_left hx' _)
    _ ≤ 6 * ((cRad d * cAttach d) * B.label.radius) := by linarith only [hR, hshift, hNon]
    _ = _ := by ring

/-- A retained double sees at most the prescribed fraction of any lower
generation of retained doubles (Section 8). -/
theorem exists_clearing_retained_sparsity (hd : 3 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ConstructionParams d), gHole p.S ≤ ε →
      ∀ (n : ℕ) (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
      ∀ β ∈ Bs, ∀ l < β.generation,
        volume (eBall β.center (2 * β.radius) ∩
          ⋃ γ ∈ {γ ∈ Bs | γ.generation = l}, eBall γ.center (2 * γ.radius)) ≤
        clearingVolumeFraction p l * volume (eBall β.center (2 * β.radius)) := by
  obtain ⟨ε, hε, hCov⟩ := exists_clearing_covered_fraction hd
  refine ⟨ε, hε, fun p hg n Bs hBs β hβ l hlt => ?_⟩
  obtain ⟨H, hH, A, t, L, hA, _, hL, ht, ht', rfl⟩ := hBs
  obtain ⟨B, hB, rfl⟩ := hβ
  have hBpos := retained_member_pos hd hH hL ht ht' hB
  obtain ⟨hBH, hBmin, _, _⟩ := retained_member_bounds hd hH hL hA ht ht' hB
  have hr : 0 < 2 * B.radius := mul_pos (by norm_num) hBpos
  by_cases hl : 9 ≤ l
  · rw [clearingVolumeFraction, ite_eq_left hl]
    have hτ := hierarchy_tau_pos (K := p.K) p.S.one_lt_alpha
    have hlt' : l < B.label.generation := hlt
    have hnext :
        p.S.r l ^ (2.1 * p.K.tau p.α) * p.S.r (l - 8) ≤ 10 * cRad d * (2 * B.radius) := by
      calc
        _ ≤ p.S.r (B.label.generation - 1) ^ (2.1 * p.K.tau p.α) *
            p.S.r (B.label.generation - 9) :=
          mul_le_mul (Real.rpow_le_rpow (hierarchy_radius_pos p.S _).le
            (hierarchy_radius_mono p.S (by omega)) (by positivity))
            (hierarchy_radius_mono p.S (by omega)) (hierarchy_radius_pos p.S _).le
            (Real.rpow_nonneg (hierarchy_radius_pos p.S _).le _)
        _ ≤ B.label.radius := (hH.2.2.1 _ hBH).1
        _ ≤ B.radius := (le_mul_of_one_le_left (hH.1.1 _ hBH).1.le (by norm_num)).trans hBmin
        _ ≤ 10 * cRad d * (2 * B.radius) := by
          have hrad : 1 ≤ cRad d := by
            unfold cRad
            linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
          have h := mul_le_mul_of_nonneg_right hrad (show 0 ≤ 2 * B.radius by positivity)
          linarith only [h, hBpos]
    have hCover := hCov p.K p.α p.S hg n H hH B.center (2 * B.radius) hr l hl hnext
    have hSub : (⋃ γ ∈ {γ ∈ retainedLabels t L | γ.generation = l}, eBall γ.center (2 * γ.radius)) ⊆
        ⋃ γ ∈ {γ ∈ H | γ.generation = l}, eBall γ.center (6 * cAttach d * (cRad d * γ.radius)) := by
      intro x hx
      obtain ⟨_, ⟨⟨D, hD, rfl⟩, hDgen⟩, hxD⟩ := mem_iUnion₂.mp hx
      have hDH := (retained_member_bounds hd hH hL hA ht ht' hD).1
      exact mem_iUnion₂.mpr ⟨D.label, ⟨hDH, hDgen⟩, double_subset_nominal hd hH hL hA ht ht' hD hxD⟩
    unfold coveredFraction at hCover
    refine (measure_mono (inter_subset_inter_right _ hSub)).trans ?_
    exact (ENNReal.div_le_iff_le_mul (Or.inl (volume_eBall_pos B.center hr))
      (Or.inl (volume_eBall_ne_top B.center (2 * B.radius)))).mp hCover
  · have he : {γ ∈ retainedLabels t L | γ.generation = l} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro γ hγ
      obtain ⟨⟨D, hD, rfl⟩, hDgen⟩ := hγ
      have hDH := (retained_member_bounds hd hH hL hA ht ht' hD).1
      exact hl (hDgen ▸ (hH.1.1 _ hDH).2.1)
    rw [he, clearingVolumeFraction, ite_eq_right hl]
    simp

end IsotropicDrift.Construction
