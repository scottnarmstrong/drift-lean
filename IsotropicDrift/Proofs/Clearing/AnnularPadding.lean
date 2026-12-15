/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Foundations.Clearing.RemovalSupport
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.Clearing.RadiusSum
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Annular support padding for the removal recursion -/

public section

open PDE Set
open scoped NNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.Clearing

variable {d : ℕ}

theorem isOpen_eAnnulus (x : Vec d) (a b : ℝ) : IsOpen (eAnnulus x a b) := by
  let f := fun y : Vec d => vecEuclideanNorm (y - x)
  have hc : Continuous f := continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

private theorem annulus_closure_bounds {x : Vec d} {a b : ℝ} {y : Vec d}
    (hy : y ∈ closure (eAnnulus x a b)) :
    a ≤ vecEuclideanNorm (y - x) ∧ vecEuclideanNorm (y - x) ≤ b := by
  let f := fun z : Vec d => vecEuclideanNorm (z - x)
  have hC : IsClosed {z | a ≤ f z ∧ f z ≤ b} :=
    isClosed_Icc.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
  have hsub : eAnnulus x a b ⊆ {z | a ≤ f z ∧ f z ≤ b} := by
    intro z hz
    exact ⟨hz.1.le, hz.2.le⟩
  exact closure_minimal hsub hC hy

theorem isCompact_closure_eAnnulus (x : Vec d) {a b : ℝ} (hb : 0 ≤ b) :
    IsCompact (closure (eAnnulus x a b)) :=
  (isCompact_euclideanClosedBall x hb).of_isClosed_subset isClosed_closure
    (fun _ hy => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hb).mpr (annulus_closure_bounds hy).2)

private theorem annular_lower_radius_mono {p : ConstructionParams d} :
    Monotone (fun k : ℕ => p.S.r (k - 1) ^ (2.1 * p.K.tau p.α) * p.S.r (k - 9)) := by
  have hτ := hierarchy_tau_pos (K := p.K) p.S.one_lt_alpha
  intro i j hij
  exact mul_le_mul
    (Real.rpow_le_rpow (stage_radius_pos p.S _).le
      ((stage_radius_strictMono p.S).monotone (Nat.sub_le_sub_right hij 1)) (by positivity))
    ((stage_radius_strictMono p.S).monotone (Nat.sub_le_sub_right hij 9))
    (stage_radius_pos p.S _).le (Real.rpow_nonneg (stage_radius_pos p.S _).le _)

/-- Every generation processed for the annular lift has radius much less than
the padding width of the annulus (Section 8). -/
theorem annular_retained_radius_le {p : ConstructionParams d} {n k : ℕ} {Bs : Set (Label d)}
    {x : Vec d} {R : ℝ} (hd : 3 ≤ d) (hBs : IsFixedObstacleBalls p n Bs)
    (hClear : ClearHyp p n Bs x R k)
    (hg : gHole p.S ≤ 1 / (1000 * (3 : ℝ) ^ (8 : ℝ))) :
    ∀ β ∈ Bs, β.generation < k → β.radius ≤ R / 1000 := by
  obtain ⟨H, hH, A, t, L, hA, _, hL, ht, ht', rfl⟩ := hBs
  rintro _ ⟨B, hB, rfl⟩ hGen
  obtain ⟨hBH, _, hBr, _⟩ := retained_member_bounds hd hH hL hA ht ht' hB
  let j := B.label.generation
  have hj : 9 ≤ j := (hH.1.1 _ hBH).2.1
  have hjk : j + 1 ≤ k := by exact Nat.succ_le_of_lt hGen
  have hτ := hierarchy_tau_pos (K := p.K) p.S.one_lt_alpha
  have hSto : p.S.r (j - 9) ^ (-0.35 * p.K.tau p.α) ≤ gammaStar p.S := by
    refine (Real.rpow_le_rpow_of_nonpos (stage_radius_pos p.S 0)
      ((stage_radius_strictMono p.S).monotone (Nat.zero_le _)) (by linarith only [hτ])).trans ?_
    unfold gammaStar
    exact Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le p.S 0) (by linarith only [hτ])
  have hNext := hierarchy_next_window p.S j hj
  have hWindow := (annular_lower_radius_mono (p := p) hjk).trans hClear.2.2.2.1
  dsimp only at hWindow
  rw [show j + 1 - 1 = j by omega, show j + 1 - 9 = j - 8 by omega] at hWindow
  have hγ := (gammaStar_pos p.S).le
  have hA' : 0 ≤ cAttach d := zero_le_one.trans (one_le_cAttach d)
  have hRad : 1 ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hcoef : cAttach d * gammaStar p.S ≤ gHole p.S := by
    unfold gHole
    rw [mul_assoc (2 * cRad d)]
    exact le_mul_of_one_le_left (mul_nonneg hA' hγ) (by linarith only [hRad])
  have hPower : 0 < (3 : ℝ) ^ (8 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hh : (3 : ℝ) ^ (8 : ℝ) * gHole p.S ≤ 1 / 1000 := by
    have hg₁ := (le_div_iff₀ (show 0 < (1000 : ℝ) * 3 ^ (8 : ℝ) by positivity)).mp hg
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mpr
    convert hg₁ using 1
    ring
  change B.radius ≤ R / 1000
  calc
    B.radius ≤ (cRad d * cAttach d) * B.label.radius := hBr
    _ ≤ cAttach d * (p.S.r (j - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r j) := by
      rw [mul_comm (cRad d), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hH.2.2.1 _ hBH).2 hA'
    _ ≤ cAttach d * (3 ^ (8 : ℝ) * gammaStar p.S * R) := by
      refine mul_le_mul_of_nonneg_left (hNext.trans ?_) hA'
      refine mul_le_mul (mul_le_mul_of_nonneg_left hSto hPower.le) hWindow ?_ (mul_nonneg hPower.le hγ)
      exact mul_nonneg (Real.rpow_nonneg (stage_radius_pos p.S _).le _) (stage_radius_pos p.S _).le
    _ = (3 ^ (8 : ℝ) * (cAttach d * gammaStar p.S)) * R := by ring
    _ ≤ (3 ^ (8 : ℝ) * gHole p.S) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hPower.le) hClear.1.le
    _ ≤ R / 1000 := by
      rw [div_eq_inv_mul, ← one_div]
      exact mul_le_mul_of_nonneg_right hh hClear.1.le

/-- The annular support recursion stays in `A⁺` when every processed
radius fits the bound of `annular_retained_radius_le` (Section 8). -/
theorem clearing_annular_removal_support {x : Vec d} {R : ℝ} (hR : 0 < R)
    (F : Finset (Label d)) (k : ℕ) (hk : 9 ≤ k)
    (hpos : ∀ a ∈ F, 0 < a.radius)
    (hGap : ∀ a ∈ F, ∀ b ∈ F, a.generation < b.generation → a.radius ≤ (1 / 2 : ℝ) * b.radius)
    (hB : ∀ a ∈ F, a.generation < k → a.radius ≤ R / 1000) :
    let c (i : F) := i.val.center
    let ρ (i : F) := i.val.radius
    let j (i : F) := i.val.generation
    removalSupport c ρ j k (closure (clearA x R)) (k - 9) ⊆ clearAplus x R := by
  intro c ρ j z hz
  let S := closure (clearA x R)
  have hR₀ : 0 ≤ R / 1000 := by positivity
  have hSum := sum_removalMaxRadius_le c ρ j k S (k - 9) (R / 1000).toNNReal (by omega)
    (fun a => hpos a.val a.property) (fun a b => hGap a.val a.property b.val b.property)
    (fun l _ a ha => by
      rw [Real.coe_toNNReal _ hR₀]
      have h := ha.1
      change a.val.generation = k - (l + 1) at h
      exact hB a.val a.property (by omega))
  rw [Real.coe_toNNReal _ hR₀] at hSum
  obtain ⟨y, hy, hzy⟩ := exists_mem_seed_of_mem_removalSupport c ρ j k S
    (fun a => hpos a.val a.property) (k - 9) hz
  obtain ⟨hy₁, hy₂⟩ := annulus_closure_bounds hy
  have h₁ := norm_sub_le_path z y x
  have h₂ := norm_sub_le_path y z x
  rw [vecEuclideanNorm_sub_comm y z] at h₂
  exact ⟨by linarith only [h₂, hy₁, hSum, hzy, hR],
    by linarith only [h₁, hy₂, hSum, hzy, hR]⟩

end IsotropicDrift.Construction
