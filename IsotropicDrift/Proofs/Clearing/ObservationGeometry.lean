/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Foundations.Clearing.RemovalSupport
import IsotropicDrift.Proofs.Clearing.RadiusSum
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The observation window for the exterior Poincaré inequality -/

public section

open Set PDE
open scoped NNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.Clearing

variable {d : ℕ}

/-- The radius cutoff `10^{10} C_rad R` of Section 8. -/
@[expose] noncomputable def observationCutoff (d : ℕ) (R : ℝ) : ℝ :=
  (10 ^ (10 : ℕ) * cRad d) * R

private theorem listed_pair_radius_le {x : Vec d} {R sep : ℝ} (hR : 0 < R)
    (hsep : 40 * Real.sqrt d + 2 ≤ sep)
    {a b : Label d} (ha : 0 < a.radius) (hb : 0 < b.radius)
    (hSpace : sep * (a.radius + b.radius) ≤ vecEuclideanNorm (a.center - b.center))
    (haW : (euclideanClosedBall a.center (2 * a.radius) ∩
      euclideanClosedBall x (cZero d * R)).Nonempty)
    (hbW : (euclideanClosedBall b.center (2 * b.radius) ∩
      euclideanClosedBall x (cZero d * R)).Nonempty) (hd : 0 < d) :
    a.radius + b.radius ≤ observationCutoff d R := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h40 : 0 < 40 * Real.sqrt (d : ℝ) := by positivity
  have hW : 0 ≤ cZero d * R := by unfold cZero cRad; positivity
  obtain ⟨y, hy, hyW⟩ := haW
  obtain ⟨z, hz, hzW⟩ := hbW
  have hya := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hy
  have hzb := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hz
  have hyx := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hW).mp hyW
  have hzx := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hW).mp hzW
  have h₁ := norm_sub_le_path a.center y x
  rw [vecEuclideanNorm_sub_comm a.center y] at h₁
  have h₂ := norm_sub_le_path x z b.center
  rw [vecEuclideanNorm_sub_comm x z] at h₂
  have h₃ := norm_sub_le_path a.center x b.center
  have h₄ := (mul_le_mul_of_nonneg_right hsep (add_pos ha hb).le).trans hSpace
  have hEq : 2 * (cZero d * R) = (40 * Real.sqrt (d : ℝ)) * observationCutoff d R := by
    unfold cZero observationCutoff
    ring
  have hbound : (40 * Real.sqrt (d : ℝ)) * (a.radius + b.radius) ≤
      (40 * Real.sqrt (d : ℝ)) * observationCutoff d R := by
    rw [← hEq]
    linarith only [h₁, h₂, h₃, h₄, hya, hzb, hyx, hzx]
  exact le_of_mul_le_mul_left hbound h40

/-- Choose the last generation among the listed balls of radius at most the
observation cutoff. All earlier listed balls are small, and each later
generation is represented by at most one listed ball (Section 8). -/
theorem exists_clearing_observation_generation {x : Vec d} {R sep g : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hsep : 40 * Real.sqrt d + 2 ≤ sep)
    (hg : g ≤ 1) (F : Finset (Label d))
    (hdate : ∀ a ∈ F, 9 ≤ a.generation) (hpos : ∀ a ∈ F, 0 < a.radius)
    (hF : ∀ a ∈ F, (euclideanClosedBall a.center (2 * a.radius) ∩
      euclideanClosedBall x (cZero d * R)).Nonempty)
    (hGap : ∀ a ∈ F, ∀ b ∈ F, a.generation < b.generation → a.radius ≤ g * b.radius)
    (hSpace : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → a.generation = b.generation →
      sep * (a.radius + b.radius) ≤ vecEuclideanNorm (a.center - b.center)) :
    ∃ k : ℕ, 8 ≤ k ∧
      (∀ a ∈ F, a.generation ≤ k → a.radius ≤ observationCutoff d R) ∧
      (∀ a ∈ F, k < a.generation → observationCutoff d R < a.radius) ∧
      (∀ a ∈ F, ∀ b ∈ F, k < a.generation → a.generation = b.generation → a = b) := by
  classical
  let M := observationCutoff d R
  let L := F.filter (fun a => a.radius ≤ M)
  have hpair (a : Label d) (ha : a ∈ F) (b : Label d) (hb : b ∈ F)
      (hne : a ≠ b) (he : a.generation = b.generation) : a.radius + b.radius ≤ M :=
    listed_pair_radius_le hR hsep (hpos a ha) (hpos b hb) (hSpace a ha b hb hne he)
      (hF a ha) (hF b hb) hd
  by_cases hL : L.Nonempty
  · let k := L.sup' hL Label.generation
    obtain ⟨a, ha, hka⟩ := Finset.exists_mem_eq_sup' hL Label.generation
    have hFa : a ∈ F := (Finset.mem_filter.mp ha).1
    have hMa : a.radius ≤ M := (Finset.mem_filter.mp ha).2
    have heq : k = a.generation := hka
    have hlow (b : Label d) (hb : b ∈ F) (hbdate : b.generation ≤ k) : b.radius ≤ M := by
      rcases lt_or_eq_of_le hbdate with hlt | he
      · exact (hGap b hb a hFa (hlt.trans_eq heq)).trans
          ((mul_le_of_le_one_left (hpos a hFa).le hg).trans hMa)
      · by_cases hn : b = a
        · exact hn ▸ hMa
        · exact (le_add_of_nonneg_right (hpos a hFa).le).trans
            (hpair b hb a hFa hn (he.trans heq))
    have hhi (b : Label d) (hb : b ∈ F) (hbdate : k < b.generation) : M < b.radius := by
      apply lt_of_not_ge
      intro hMb
      exact hbdate.not_ge (Finset.le_sup' Label.generation (Finset.mem_filter.mpr ⟨hb, hMb⟩))
    refine ⟨k, heq.symm ▸ (by have := hdate a hFa; omega), hlow, hhi, ?_⟩
    intro b hb c hc hbdate he
    by_contra hne
    exact (hhi b hb hbdate).not_ge ((le_add_of_nonneg_right (hpos c hc).le).trans (hpair b hb c hc hne he))
  · have hhi (a : Label d) (ha : a ∈ F) : M < a.radius :=
      lt_of_not_ge (fun h => hL ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩⟩)
    refine ⟨8, le_rfl, ?_, fun a ha _ => hhi a ha, ?_⟩
    · intro a ha hd8
      have := hdate a ha
      omega
    · intro a ha b hb _ he
      by_contra hne
      exact (hhi a ha).not_ge ((le_add_of_nonneg_right (hpos b hb).le).trans (hpair a ha b hb hne he))

/-- Propagation from the segment window stays compactly inside `C_0 B`
when all processed radii are below the observation cutoff (Section 8). -/
theorem clearing_segment_removal_support {x : Vec d} {R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (F : Finset (Label d)) (k : ℕ) (hk : 9 ≤ k)
    (hpos : ∀ a ∈ F, 0 < a.radius)
    (hGap : ∀ a ∈ F, ∀ b ∈ F, a.generation < b.generation → a.radius ≤ (1 / 2 : ℝ) * b.radius)
    (hB : ∀ a ∈ F, a.generation < k → a.radius ≤ observationCutoff d R) :
    let c (i : F) := i.val.center
    let ρ (i : F) := i.val.radius
    let j (i : F) := i.val.generation
    let S := euclideanClosedBall x ((6 * Real.sqrt d + 1) * R)
    removalSupport c ρ j k S (k - 9) ⊆ eBall x (cZero d * R) := by
  intro c ρ j S z hz
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : 1 ≤ Real.sqrt (d : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdR
  let M := observationCutoff d R
  have hM' : 10 * R ≤ M := by
    have hrad : (1 : ℝ) ≤ cRad d := by
      unfold cRad
      linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
    have h : (10 : ℝ) ≤ 10 ^ (10 : ℕ) * cRad d := by
      exact (by norm_num : (10 : ℝ) ≤ 10 ^ (10 : ℕ) * 1).trans
        (mul_le_mul_of_nonneg_left hrad (by positivity))
    exact mul_le_mul_of_nonneg_right h hR.le
  have hM : 0 ≤ M := (mul_nonneg (by norm_num) hR.le).trans hM'
  have hgap (a b : F) (h : j a < j b) : ρ a ≤ (1 / 2 : ℝ) * ρ b :=
    hGap a.val a.property b.val b.property h
  have hsum := sum_removalMaxRadius_le c ρ j k S (k - 9) M.toNNReal (by omega)
    (fun a => hpos a.val a.property) hgap
    (fun l _ a ha => by
      rw [Real.coe_toNNReal _ hM]
      have he : a.val.generation = k - (l + 1) := ha.1
      exact hB a.val a.property (by omega))
  rw [Real.coe_toNNReal _ hM] at hsum
  obtain ⟨y, hy, hzy⟩ := exists_mem_seed_of_mem_removalSupport c ρ j k S
    (fun a => hpos a.val a.property) (k - 9) hz
  have hy' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le
    (show 0 ≤ (6 * Real.sqrt d + 1) * R by positivity)).mp hy
  have hEq : cZero d * R = (20 * Real.sqrt (d : ℝ)) * M := by unfold M cZero observationCutoff; ring
  have htri := norm_sub_le_path z y x
  have h₁ := mul_le_mul_of_nonneg_left hM' (Real.sqrt_nonneg d)
  have h₂ := mul_le_mul_of_nonneg_right hsqrt hR.le
  have h₃ := mul_le_mul_of_nonneg_right hsqrt hM
  change vecEuclideanNorm (z - x) < cZero d * R
  rw [hEq]
  have hzy' : vecEuclideanNorm (z - y) ≤ 8 * M := by linarith only [hsum, hzy]
  linarith only [h₁, h₂, h₃, hR, hy', htri, hzy']

end IsotropicDrift.Construction
