/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
import IsotropicDrift.Foundations.Clearing.AnnularSeed
import IsotropicDrift.Foundations.Clearing.RemovalGeometry
import IsotropicDrift.Proofs.Clearing.AnnularPadding
import IsotropicDrift.Proofs.Clearing.CurrentNorm
import IsotropicDrift.Proofs.Clearing.Localization
import IsotropicDrift.Proofs.Clearing.RetainedGeometry
import IsotropicDrift.Proofs.Clearing.Standing
import IsotropicDrift.Proofs.Clearing.WindowRemoval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The finite clearing estimate for an annular datum -/

public section

open PDE Set MeasureTheory IsotropicDrift.Foundations
open scoped ENNReal

namespace IsotropicDrift.Construction

private theorem finite_annular_list {d : ℕ} {Bs : Set (Label d)} {x : Vec d} {R : ℝ}
    (hR : 0 < R)
    (hloc : LocallyFinite (fun β : Bs => eBall β.val.center (2 * β.val.radius)))
    (hpos : ∀ β ∈ Bs, 0 < β.radius) :
    ∃ F : Finset (Label d), (↑F : Set (Label d)) ⊆ Bs ∧
      (∀ a ∈ Bs, (euclideanClosedBall a.center a.radius ∩ clearAplus x R).Nonempty → a ∈ F) := by
  classical
  let L : Set Bs := {a | (euclideanClosedBall a.val.center (2 * a.val.radius) ∩
    closure (clearAplus x R)).Nonempty}
  have hC : IsCompact (closure (clearAplus x R)) := isCompact_closure_eAnnulus x (by positivity)
  have hL : L.Finite := finite_closedDoubles_inter_compact hC hloc hpos
  let F : Finset (Label d) := hL.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨F, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    exact i.property
  · intro a ha h
    obtain ⟨y, hy, hx⟩ := h
    have hr := hpos a ha
    refine Finset.mem_map.mpr ⟨⟨a, ha⟩, hL.mem_toFinset.mpr ?_, rfl⟩
    refine ⟨y, ?_, subset_closure hx⟩
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg two_pos.le hr.le)).mpr
      (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr.le).mp hy).trans (by linarith only [hr]))

/-- The supported divergence current and ordinary norm bound of Section 8
for a single annular datum. This estimate uses the specified annulus and
the finite removal recursion inside its padding. -/
theorem exists_clearing_annular_current {d : ℕ} (hd : 3 ≤ d) :
    ∃ (C : ℝ≥0∞) (gMax : ℝ) (vMax : ℝ≥0∞),
      C < ∞ ∧ 0 < gMax ∧ 0 < vMax ∧
      ∀ (κ : KitConstants d) (p : ConstructionParams d), κ.Standing p →
        49 ≤ κ.RStar →
        κ.gStar ≤ 2 * cRad d * cAttach d * (3 : ℝ) ^ (-100 : ℝ) →
        κ.gStar ≤ (1000000 * ((d : ℝ) + 1))⁻¹ →
        κ.gStar ≤ gMax → ENNReal.ofReal κ.vStar ≤ vMax →
      ∀ (n : ℕ) (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
      ∀ (x : Vec d) (R : ℝ) (k : ℕ), ClearHyp p n Bs x R k →
      ∀ g, ClearDomain (obstacleSet Bs) x R g →
        let f := (clearA x R \ obstacleSet Bs).indicator g
        ∃ (S : Set (Vec d)) (G : Vec d → Vec d), IsCompact S ∧ S ⊆ clearAplus x R ∧
          closure (clearA x R) ⊆ S ∧ Function.support G ⊆ S \ obstacleSet Bs ∧
          DeRham.has_divergence G (-f) ∧ GradMemLpOn univ (4 * d : ℕ) G ∧
          eLpNorm (fun y => vecEuclideanNorm (G y)) (4 * d : ℕ) volume ≤
            C * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) * eLpNorm f (2 * d : ℕ) volume := by
  classical
  obtain ⟨C₀, hC₀, hSeed⟩ := Clearing.exists_clearing_annular_seed hd (Q := (1.60 / 1.10 : ℝ)) (by norm_num)
  obtain ⟨C₁, gR, vR, hC₁, hgR, hgR', hvR, hRem⟩ := exists_clearing_window_removal hd
  let gA := 1 / (1000 * (3 : ℝ) ^ (8 : ℝ))
  have hgA : 0 < gA := by
    dsimp [gA]
    positivity
  let C₂ := C₀ * ENNReal.ofReal ((1.10 : ℝ) ^ (3 / 4 : ℝ))
  have hC₂ : C₂ < ∞ := ENNReal.mul_lt_top hC₀ ENNReal.ofReal_lt_top
  refine ⟨C₁ * (C₂ + 1) + C₂, min gR gA, vR,
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hC₁ (ENNReal.add_lt_top.mpr ⟨hC₂, by norm_num⟩), hC₂⟩,
    lt_min hgR hgA, hvR, ?_⟩
  intro κ p hStand hRStar hg₁ hg₂ hgMax hvMax n Bs hBs x R k hClear g hDomain f
  have hR := hClear.1
  obtain ⟨hSep, hm, hg, hgs⟩ := fixed_geometry_bounds_of_standing hStand hRStar hg₁ hg₂
  obtain ⟨hBalls, hGap, _⟩ := clearing_retained_spacing hd hBs hSep hm hg hgs
  have hSmall := annular_retained_radius_le hd hBs hClear
    (hStand.2.2.2.1.trans (hgMax.trans (min_le_right _ _)))
  have hgRκ := hgMax.trans (min_le_left _ _)
  have hgHalf := (hStand.2.2.2.1.trans hgRκ).trans hgR'
  have hloc := locallyFinite_retainedLabels_dilated hd hBs hSep hm hg hgs (θ := 2) (by norm_num)
  obtain ⟨F, hF, hCover⟩ := finite_annular_list (x := x) hR hloc (fun a ha => (hBalls a ha).1)
  let A := clearA x R
  let Ap := clearAplus x R
  let K := obstacleSet Bs
  let S₀ := closure A
  have hS₀ : IsCompact S₀ := isCompact_closure_eAnnulus x (by positivity)
  let c (a : F) := a.val.center
  let ρ (a : F) := a.val.radius
  let j (a : F) := a.val.generation
  let S := Clearing.removalSupport c ρ j k S₀ (k - 9)
  have hS : IsCompact S := Clearing.isCompact_removalSupport c ρ j k hS₀
    (fun a => (hBalls a.val (hF a.property)).1) _
  have hSub : S ⊆ Ap :=
    clearing_annular_removal_support hR F k hClear.2.1
      (fun a ha => (hBalls a (hF ha)).1)
      (fun a ha b hb h => (hGap a (hF ha) b (hF hb) h).trans
        (mul_le_mul_of_nonneg_right hgHalf (hBalls b (hF hb)).1.le))
      (fun a ha h => hSmall a (hF ha) h)
  have hS₀' := (Clearing.removal_processed_support c ρ j k S₀).1
  have hAm : MeasurableSet A := (isOpen_eAnnulus _ _ _).measurableSet
  have hf : MemLp f (2 * d : ℕ) volume :=
    (memLp_indicator_iff_restrict (hAm.diff isClosed_closure.measurableSet)).mpr hDomain.1
  have hf₀ : ∫ y, f y = 0 := (integral_indicator (hAm.diff isClosed_closure.measurableSet)).trans hDomain.2
  have hfs : Function.support f ⊆ A \ K := support_indicator_subset
  have hAeq : Neumann.roundAnnulus x ((1.10 * R) * 1) ((1.10 * R) * (1.60 / 1.10)) = A := by
    rw [mul_one, show (1.10 * R) * (1.60 / 1.10) = 1.60 * R by ring]
    rfl
  have hs : ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast, Nat.cast_mul]
    norm_num
  have ht : ENNReal.ofReal (4 * (d : ℝ)) = ((4 * d : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast, Nat.cast_mul]
    norm_num
  have hfix : A.indicator f = f := indicator_eq_self.mpr (hfs.trans sdiff_subset)
  have hMean : MeanZeroOn A f := by
    rw [MeanZeroOn, ← integral_indicator hAm, hfix]
    exact hf₀
  have hFLp : MemLpOn A (ENNReal.ofReal (2 * (d : ℝ))) f := hs.symm ▸ hf.restrict A
  have h := hSeed x (show 0 < 1.10 * R by positivity) f
  rw [hAeq] at h
  obtain ⟨u, _, _, hGs, hDiv₀, hG₀p, hSeedBound⟩ := h hFLp hMean
  let G₀ := A.indicator u.grad
  have hSeedDiv : DeRham.has_divergence G₀ (-f) := hfix ▸ hDiv₀
  let O := ⋃ a : {a ∈ Bs | k ≤ a.generation}, euclideanClosedBall a.val.center a.val.radius
  have hG₀s : Function.support G₀ ⊆ S₀ \ O := by
    intro y hy
    refine ⟨subset_closure (hGs hy), ?_⟩
    intro hyO
    obtain ⟨a, ha⟩ := mem_iUnion.mp hyO
    have hp := (hBalls a.val a.property.1).1
    rw [← clearing_closure_eBall hp] at ha
    have hp' := hClear.2.2.2.2 a.val a.property.1 a.property.2
    exact (Set.eq_empty_iff_forall_notMem.mp hp' y) ⟨ha, hSub (hS₀' (subset_closure (hGs hy)))⟩
  have hfs' : Function.support f ⊆ S₀ \ K := fun y hy => ⟨subset_closure (hfs hy).1, (hfs hy).2⟩
  obtain ⟨G, hG, hGS, hDiv, hDiff⟩ := hRem κ p hStand hRStar hg₁ hg₂ hgRκ hvMax n Bs hBs
    (2 * d) (4 * d) (8 * d) (Or.inl ⟨rfl, rfl, rfl⟩)
    k hClear.2.1 Ap S₀ hS₀ F hF hCover hSub R hR.le
    (fun a ha => (hSmall a.val (hF a.property) ha).trans (by linarith only [hR]))
    f G₀ (hs.symm ▸ hf) hG₀p hfs' hG₀s hSeedDiv
  have hPow₀ : ENNReal.ofReal ((1.10 * R) ^ (3 / 4 : ℝ)) =
      ENNReal.ofReal ((1.10 : ℝ) ^ (3 / 4 : ℝ)) * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hR.le, ENNReal.ofReal_mul (by positivity)]
  have he : ENNReal.ofReal R ^ (3 / 4 : ℝ) = ENNReal.ofReal (R ^ (3 / 4 : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg hR.le (by norm_num)
  rw [he, hs, ht] at hDiff
  rw [hfix, hPow₀, ← mul_assoc, hs, ht] at hSeedBound
  have hExp : (1 : ℝ≥0∞) ≤ (4 * d : ℕ) := by
    exact_mod_cast (show 1 ≤ 4 * d by omega)
  have hh := (current_norm_le_add_norm_sub hExp (ht ▸ hG) (F := G₀)).trans
    (add_le_add (hDiff.trans (mul_le_mul_right (add_le_add_left hSeedBound _) _)) hSeedBound)
  refine ⟨S, G, hS, hSub, hS₀', hGS, hDiv, ht ▸ hG, hh.trans_eq ?_⟩
  dsimp only [C₂]
  ring

end IsotropicDrift.Construction
