/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
public import IsotropicDrift.Foundations.Extension.Density
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
import IsotropicDrift.Construction.KitNonVacuity
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.Clearing.CurrentNorm
import IsotropicDrift.Proofs.Clearing.ExteriorDirections
import IsotropicDrift.Proofs.Clearing.Localization
import IsotropicDrift.Proofs.Clearing.ObservationGeometry
import IsotropicDrift.Proofs.Clearing.ObservationSeed
import IsotropicDrift.Proofs.Clearing.OlderWalls
import IsotropicDrift.Proofs.Clearing.Partition
import IsotropicDrift.Proofs.Clearing.RetainedGeometry
import IsotropicDrift.Proofs.Clearing.Standing
import IsotropicDrift.Proofs.Clearing.WindowRemoval
import IsotropicDrift.Proofs.FixedObstacle.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The supported current for the exterior observation -/

public section

open PDE MeasureTheory Set IsotropicDrift.Foundations
open scoped ENNReal

namespace IsotropicDrift.Construction

private theorem finite_observation_list {d : ℕ} {Bs : Set (Label d)} {x : Vec d} {R : ℝ}
    (hR : 0 < R)
    (hloc : LocallyFinite (fun β : Bs => eBall β.val.center (2 * β.val.radius)))
    (hpos : ∀ β ∈ Bs, 0 < β.radius) :
    ∃ F : Finset (Label d), (↑F : Set (Label d)) ⊆ Bs ∧
      (∀ a ∈ F, (euclideanClosedBall a.center (2 * a.radius) ∩
        euclideanClosedBall x (cZero d * R)).Nonempty) ∧
      (∀ a ∈ Bs, (euclideanClosedBall a.center a.radius ∩ eBall x (cZero d * R)).Nonempty → a ∈ F) := by
  classical
  have hW : 0 ≤ cZero d * R := by unfold cZero cRad; positivity
  let L : Set Bs := {a | (euclideanClosedBall a.val.center (2 * a.val.radius) ∩
    euclideanClosedBall x (cZero d * R)).Nonempty}
  have hL : L.Finite := finite_closedDoubles_inter_compact (isCompact_euclideanClosedBall x hW) hloc hpos
  let F : Finset (Label d) := hL.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    exact i.property
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    exact hL.mem_toFinset.mp hi
  · intro a ha h
    obtain ⟨y, hy, hx⟩ := h
    have hr := hpos a ha
    refine Finset.mem_map.mpr ⟨⟨a, ha⟩, hL.mem_toFinset.mpr ?_, rfl⟩
    refine ⟨y, ?_, ?_⟩
    · exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg two_pos.le hr.le)).mpr
        (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr.le).mp hy).trans
          (by linarith only [hr]))
    · exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hW).mpr
        (show vecEuclideanNorm (y - x) < cZero d * R from hx).le

private theorem sum_current_estimate {d : ℕ} {x : Vec d} {R m : ℝ} (hd : 3 ≤ d)
    (hR : 0 < R) (hm : 0 ≤ m) {G G₀ : Vec d → Vec d} {f : Vec d → ℝ}
    {C C₀ : ℝ≥0∞}
    (hG : GradMemLpOn univ (ENNReal.ofReal (12 * (d : ℝ) / (4 * d - 3))) G)
    (hS : Function.support G ⊆ euclideanBall x (cZero d * R))
    (hSeed : eLpNorm (fun x => vecEuclideanNorm (G₀ x))
      (ENNReal.ofReal (12 * (d : ℝ) / (4 * d - 3))) volume ≤
      C₀ * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) * eLpNorm f 3 volume)
    (hDiff : eLpNorm (fun x => vecEuclideanNorm (G x - G₀ x))
      (ENNReal.ofReal (12 * (d : ℝ) / (4 * d - 3))) volume ≤
      C * (eLpNorm (fun x => vecEuclideanNorm (G₀ x))
        (ENNReal.ofReal (12 * (d : ℝ) / (4 * d - 3))) volume +
        ENNReal.ofReal (m * R) ^ (3 / 4 : ℝ) * eLpNorm f 3 volume)) :
    GradMemLpOn univ 3 G ∧
      eLpNorm (fun x => vecEuclideanNorm (G x)) 3 volume ≤
        ((volume (euclideanBall 0 (1 : ℝ) : Set (Vec d))) ^ (1 / (4 * (d : ℝ))) *
          ENNReal.ofReal (cZero d ^ (1 / 4 : ℝ)) *
          (C * (C₀ + ENNReal.ofReal (m ^ (3 / 4 : ℝ))) + C₀)) *
            ENNReal.ofReal R * eLpNorm f 3 volume := by
  let t : ℝ := 12 * (d : ℝ) / (4 * d - 3)
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 1 ≤ t := by dsimp [t]; rw [le_div_iff₀ (by linarith only [hdR])]; linarith only [hdR]
  have hA : 0 < cZero d := by unfold cZero cRad; positivity
  obtain ⟨hThree, hLower⟩ := current_norm_three_le hd hR hA hG hS
  have hPow : ENNReal.ofReal (m * R) ^ (3 / 4 : ℝ) =
      ENNReal.ofReal (m ^ (3 / 4 : ℝ)) * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hm hR.le) (by norm_num),
      Real.mul_rpow hm hR.le, ENNReal.ofReal_mul (Real.rpow_nonneg hm _)]
  rw [hPow] at hDiff
  have hT := (current_norm_le_add_norm_sub (ENNReal.one_le_ofReal.mpr ht) hG (F := G₀)).trans
    (add_le_add (hDiff.trans (mul_le_mul_right (add_le_add_left hSeed _) _)) hSeed)
  rw [mul_assoc C₀, mul_assoc (ENNReal.ofReal (m ^ (3 / 4 : ℝ))),
    ← add_mul, ← mul_assoc, ← add_mul] at hT
  refine ⟨hThree, hLower.trans ((mul_le_mul_right hT _).trans_eq ?_)⟩
  have he : ENNReal.ofReal (R ^ (1 / 4 : ℝ)) * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) = ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR,
      show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
  rw [← he]
  ac_rfl

/-- At fixed dimensional thresholds, every mean-zero source in the
observation ball has a supported current with the \(L^3\) estimate
of Section 8. -/
theorem exists_clearing_observation_current {d : ℕ} (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∃ C : ℝ≥0∞, C < ∞ ∧ 2 * C ≤ ENNReal.ofReal κ.C ∧
      ∀ p : ConstructionParams d, κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)),
        IsFixedObstacleBalls p n Bs → Extension.HasLocalInwardDirections (obstacleSet Bs)ᶜ ∧
      ∀ (x : Vec d) (R : ℝ), 0 < R →
        let B := euclideanBall x R \ obstacleSet Bs
        (B.Nonempty) →
        ∀ f : Vec d → ℝ, MemLp f 3 volume → (∫ y, f y) = 0 → Function.support f ⊆ B →
          ∃ (S : Set (Vec d)) (G : Vec d → Vec d), IsCompact S ∧ S ⊆ eBall x (cZero d * R) ∧
            B ⊆ S ∧ Function.support G ⊆ S \ obstacleSet Bs ∧ DeRham.has_divergence G (-f) ∧
            GradMemLpOn univ 3 G ∧
            eLpNorm (fun y => vecEuclideanNorm (G y)) 3 volume ≤
              C * ENNReal.ofReal R * eLpNorm f 3 volume := by
  classical
  obtain ⟨C₀, hC₀, hSeed⟩ := exists_clearing_observation_seed hd
  obtain ⟨C₁, gMax, vMax, hC₁, hgMax, hgMax', hvMax, hRemoval⟩ := exists_clearing_window_removal hd
  obtain ⟨φ, hφ⟩ := exists_mollifier d
  obtain ⟨π, hπ⟩ := exists_clearing_partition d
  let m := (10 ^ (10 : ℕ) * cRad d)
  let C := (volume (euclideanBall 0 (1 : ℝ) : Set (Vec d))) ^ (1 / (4 * (d : ℝ))) *
    ENNReal.ofReal (cZero d ^ (1 / 4 : ℝ)) *
    (C₁ * (C₀ + ENNReal.ofReal (m ^ (3 / 4 : ℝ))) + C₀)
  have hC : C < ∞ := by
    apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (volume_euclideanBall_ne_top _ (by norm_num))) ENNReal.ofReal_lt_top
    · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hC₁
        (ENNReal.add_lt_top.mpr ⟨hC₀, ENNReal.ofReal_lt_top⟩), hC₀⟩
  let v := min vMax 1
  have hv : 0 < v := lt_min hvMax zero_lt_one
  have hvtop : v ≠ ∞ := ((min_le_right vMax 1).trans_lt (by norm_num)).ne
  let g₀ := 2 * cRad d * cAttach d * (3 : ℝ) ^ (-100 : ℝ)
  let g₁ := (1000000 * ((d : ℝ) + 1))⁻¹
  let g₂ := (1 / (100 * (d : ℝ))) ^ 2
  have hg₀ : 0 < g₀ := by
    dsimp [g₀]
    exact mul_pos (mul_pos (mul_pos two_pos (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d)))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hg₁ : 0 < g₁ := by dsimp [g₁]; positivity
  have hg₂ : 0 < g₂ := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    dsimp [g₂]
    positivity
  let κ : KitConstants d :=
    ⟨φ, hφ, π, hπ, max 1 (2 * C.toReal), le_max_left _ _, 1, one_pos,
      max (10 ^ (12 : ℕ) * ((d : ℝ) + 1) ^ 4) (max 49 (40 * Real.sqrt d + 2)),
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 49) ((le_max_left _ _).trans (le_max_right _ _)),
      min gMax (min g₀ (min g₁ g₂)), lt_min hgMax (lt_min hg₀ (lt_min hg₁ hg₂)),
      v.toReal, ENNReal.toReal_pos hv.ne' hvtop, fun _ _ => 0⟩
  have hCκ : 2 * C ≤ ENNReal.ofReal κ.C := by
    rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨κ, C, hC, hCκ, ?_⟩
  intro p hStand n Bs hBs
  have hR₀ : 49 ≤ κ.RStar := (le_max_left _ _).trans (le_max_right _ _)
  have hgκ : κ.gStar ≤ g₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hgκ' : κ.gStar ≤ g₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgM : κ.gStar ≤ gMax := min_le_left _ _
  have hvκ : ENNReal.ofReal κ.vStar ≤ vMax := by
    change ENNReal.ofReal v.toReal ≤ vMax
    rw [ENNReal.ofReal_toReal hvtop]
    exact min_le_left _ _
  obtain ⟨hSep, hm, hg, hgs⟩ := fixed_geometry_bounds_of_standing hStand hR₀ hgκ hgκ'
  refine ⟨clearing_fixed_exterior_inward hd hBs hSep hm hg hgs, ?_⟩
  intro x R hR B hB f hf hf₀ hfs
  have hd₀ : 0 < d := by omega
  have hP : 0 < cZero d * R := by unfold cZero cRad; positivity
  obtain ⟨hBalls, hGap, hSpace⟩ := clearing_retained_spacing hd hBs hSep hm hg hgs
  have hgHalf := (hStand.2.2.2.1.trans hgM).trans hgMax'
  have hgOne := hgHalf.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hloc := locallyFinite_retainedLabels_dilated hd hBs hSep hm hg hgs (θ := 2) (by norm_num)
  obtain ⟨F, hF, hListed, hCover⟩ := finite_observation_list (x := x) hR hloc (fun a ha => (hBalls a ha).1)
  have hSepBig : 40 * Real.sqrt d + 2 ≤ p.K.rSep / (2 * cRad d * cAttach d) - 1 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hStand.2.2.1
  obtain ⟨k, hk, hSmall, hBig, hUnique⟩ :=
    exists_clearing_observation_generation hd₀ hR hSepBig hgOne F
      (fun a ha => (hBalls a (hF ha)).2.1) (fun a ha => (hBalls a (hF ha)).1) hListed
      (fun a ha b hb => hGap a (hF ha) b (hF hb)) (fun a ha b hb => hSpace a (hF ha) b (hF hb))
  have hgOlder : gHole p.S ≤ g₂ :=
    hStand.2.2.2.1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Q, _, hQ, hGram, hOld, hDisj⟩ :=
    exists_clearing_older_walls hd hBs hSep hm hg hgs hgOlder F hF hR k hCover hBig hUnique hB
  have hEm : MeasurableSet (obstacleSet Bs)ᶜ := isClosed_closure.isOpen_compl.measurableSet
  obtain ⟨G₀, hG₀s, hG₀Div, hG₀p, hG₀bound⟩ := hSeed (fun a : Q => a.val.center)
    (fun a : Q => a.val.radius) x R hR (fun a => (hQ a.val a.property).1)
    (fun a => (hQ a.val a.property).2.1) (fun a => (hQ a.val a.property).2.2)
    (fun a b hn => hGram a.property b.property (fun h => hn (Subtype.ext h))) _ _ hEm hOld hDisj f hf hf₀ hfs
  let S₀ := euclideanClosedBall x ((6 * Real.sqrt d + 1) * R)
  have hS₀ : IsCompact S₀ := isCompact_euclideanClosedBall _ (by positivity)
  have hB₀ : B ⊆ S₀ := (sdiff_subset : B ⊆ euclideanBall x R).trans
    ((euclideanBall_subset_euclideanClosedBall _ _).trans (fun y hy => by
      have h := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp hy
      exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
        (h.trans (by linarith only [mul_nonneg (Real.sqrt_nonneg d) hR.le]))))
  let c (a : F) := a.val.center
  let ρ (a : F) := a.val.radius
  let j (a : F) := a.val.generation
  let S := Clearing.removalSupport c ρ j (k + 1) S₀ (k + 1 - 9)
  have hS : IsCompact S := Clearing.isCompact_removalSupport c ρ j (k + 1) hS₀
    (fun a => (hBalls a.val (hF a.property)).1) _
  have hSub : S ⊆ eBall x (cZero d * R) :=
    clearing_segment_removal_support hd₀ hR F (k + 1) (by omega)
      (fun a ha => (hBalls a (hF ha)).1)
      (fun a ha b hb h => (hGap a (hF ha) b (hF hb) h).trans
        (mul_le_mul_of_nonneg_right hgHalf (hBalls b (hF hb)).1.le))
      (fun a ha h => hSmall a ha (by omega))
  have hBf : Function.support f ⊆ S₀ \ obstacleSet Bs := fun _ h => ⟨hB₀ (hfs h), (hfs h).2⟩
  have hM : 0 ≤ m := mul_nonneg (by norm_num) (cRad_pos d).le
  obtain ⟨G, hG, hGS, hDiv, hDiff⟩ := hRemoval κ p hStand hR₀ hgκ hgκ' hgM hvκ n Bs hBs
    3 (12 * d / (4 * d - 3)) (6 * d / (2 * d - 3)) (Or.inr ⟨rfl, rfl, rfl⟩)
    (k + 1) (by omega) (eBall x (cZero d * R)) S₀ hS₀ F hF hCover hSub
    (m * R) (mul_nonneg hM hR.le) (fun a ha => hSmall a.val a.property (by
      change a.val.generation < k + 1 at ha
      omega)) f G₀ (by simpa only [ENNReal.ofReal_ofNat] using hf) hG₀p hBf hG₀s hG₀Div
  have hGball := hGS.trans (sdiff_subset.trans (hSub.trans (HarnackCore.eBall_eq_euclideanBall _ hP).le))
  obtain ⟨hG₃, hNorm⟩ := sum_current_estimate hd hR hM hG hGball hG₀bound
    (by simpa only [ENNReal.ofReal_ofNat] using hDiff)
  exact ⟨S, G, hS, hSub, hB₀.trans (Clearing.removal_processed_support c ρ j (k + 1) S₀).1,
    hGS, hDiv, hG₃, hNorm⟩

end IsotropicDrift.Construction
