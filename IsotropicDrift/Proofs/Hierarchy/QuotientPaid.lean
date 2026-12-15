/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
import IsotropicDrift.Proofs.Hierarchy.QuotientSmallScales
import IsotropicDrift.Proofs.Hierarchy.QuotientLargeScales
import IsotropicDrift.Proofs.Hierarchy.Separation
import IsotropicDrift.Proofs.Hierarchy.RadiusSum
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paid length in a rescaled hierarchy

Charge small generations to scale cubes and large generations to the
separation between consecutive visits.
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem sum_chords_split {ι : Type*} (gen : ι → ℕ) {F : ι → LBall d}
    (cs : List (FreeChord F)) (r : ℕ → ℝ) (D : ℝ) :
    (cs.map FreeChord.length).sum =
      ((cs.filter fun c => decide (r (gen c.label) ≤ D)).map FreeChord.length).sum +
      ((cs.filter fun c => decide (D < r (gen c.label))).map FreeChord.length).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    by_cases h : r (gen c.label) ≤ D
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq.mpr h,
        decide_eq_false_iff_not.mpr (not_lt_of_ge h), ite_true, Bool.false_eq_true, ite_false]
      linarith only [ih]
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_false_iff_not.mpr h,
        decide_eq_true_eq.mpr (lt_of_not_ge h), ite_true, Bool.false_eq_true, ite_false]
      linarith only [ih]

private theorem sum_small_chords_le {ι : Type*} {F : ι → LBall d}
    (gen : ι → ℕ) (x y : Vec d) (cs : List (FreeChord F))
    (hnd : (cs.map FreeChord.label).Nodup) (n : ℕ) (hgen : ∀ i, 9 ≤ gen i ∧ gen i ≤ n)
    (r : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hbudget : ∑ k ∈ Finset.Icc 9 n, w k ≤ 1 / 1000)
    (hestimate : ∀ k, 9 ≤ k →
      ((cs.filter fun c => gen c.label == k).map FreeChord.length).sum ≤
        w k * (r k + chordRouteLength x y cs)) :
    ((cs.filter fun c => decide (r (gen c.label) ≤ D)).map FreeChord.length).sum ≤
      (1 / 1000) * (D + chordRouteLength x y cs) := by
  classical
  let U := cs.toFinset.filter fun c => r (gen c.label) ≤ D
  let J := (Finset.Icc 9 n).filter fun k => r k ≤ D
  let T := chordRouteLength x y cs
  have hT : 0 ≤ T := (vecEuclideanNorm_nonneg _).trans (norm_sub_le_chordRouteLength x y cs)
  have hnd' := List.Nodup.of_map _ hnd
  have hU : ∑ c ∈ U, c.length =
      ((cs.filter fun c => decide (r (gen c.label) ≤ D)).map FreeChord.length).sum := by
    have he : U = (cs.filter fun c => decide (r (gen c.label) ≤ D)).toFinset := by
      ext c
      simp [U]
    rw [he, List.sum_toFinset _ (hnd'.filter _)]
  have hmaps (c : FreeChord F) (hc : c ∈ U) : gen c.label ∈ J :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hgen c.label), (Finset.mem_filter.mp hc).2⟩
  have hterm (k : ℕ) (hk : k ∈ J) :
      ∑ c ∈ U.filter (fun c => gen c.label = k), c.length ≤ w k * (D + T) := by
    have hk' := (Finset.mem_filter.mp hk).2
    have hk₉ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hf : U.filter (fun c => gen c.label = k) =
        (cs.filter fun c => gen c.label == k).toFinset := by
      ext c
      simp only [U, Finset.mem_filter, List.mem_toFinset, List.mem_filter, beq_iff_eq]
      exact ⟨fun ⟨⟨hm, _⟩, hg⟩ => ⟨hm, hg⟩, fun ⟨hm, hg⟩ => ⟨⟨hm, hg.symm ▸ hk'⟩, hg⟩⟩
    rw [hf, List.sum_toFinset _ (hnd'.filter _)]
    exact (hestimate k hk₉).trans (mul_le_mul_of_nonneg_left (add_le_add hk' le_rfl) (hw k))
  rw [← hU, ← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ k ∈ J, w k * (D + T) := Finset.sum_le_sum hterm
    _ = (∑ k ∈ J, w k) * (D + T) := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / 1000) * (D + T) := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg hD hT)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun k _ _ => hw k)).trans hbudget

private theorem scale_factor_le_one (S : ScaleParameters K α) (i : ℕ) {C : ℝ}
    (hC : C ≤ S.r i ^ K.tau α) :
    C * S.r i ^ (-(2.25 * K.tau α)) ≤ 1 := by
  have hτ : 0 < K.tau α := hierarchy_tau_pos S.one_lt_alpha
  calc
    _ ≤ S.r i ^ K.tau α * S.r i ^ (-(2.25 * K.tau α)) :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (hierarchy_radius_pos S _).le _)
    _ ≤ _ := by
      rw [← Real.rpow_add (hierarchy_radius_pos S _), ← Real.rpow_zero (S.r i)]
      exact Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S _) (by linarith only [hτ])

private theorem small_scale_budget (S : ScaleParameters K α) (n : ℕ) {C : ℝ}
    (hsc : ∀ i, C ≤ S.r i ^ K.tau α)
    (hgeo : (∑' i, ENNReal.ofReal
      (Scales.radius (K.tau α) S.mBase i ^ (-(K.tau α / 16)))) ≤ ENNReal.ofReal (1 / 10 ^ 3)) :
    ∑ k ∈ Finset.Icc 9 n, C * S.r (k - 1) ^ (-(2 * K.tau α)) ≤ 1 / 1000 := by
  have hτ : 0 < K.tau α := hierarchy_tau_pos S.one_lt_alpha
  let B := Finset.Icc 9 n
  let f (k : ℕ) := k - 1 + 2
  let a (j : ℕ) := ENNReal.ofReal
    (Scales.radius (K.tau α) S.mBase j ^ (-(K.tau α / 16)))
  have hf : Set.InjOn f ↑B := by
    intro i hi j hj he
    have hii := (Finset.mem_Icc.mp hi).1
    have hjj := (Finset.mem_Icc.mp hj).1
    dsimp [f] at he
    omega
  have hterm (k : ℕ) : C * S.r (k - 1) ^ (-(2 * K.tau α)) ≤
      S.r (k - 1) ^ (-(K.tau α / 16)) := by
    refine (mul_le_mul_of_nonneg_right (hsc (k - 1))
      (Real.rpow_nonneg (hierarchy_radius_pos S _).le _)).trans ?_
    rw [← Real.rpow_add (hierarchy_radius_pos S _)]
    exact Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S _) (by linarith only [hτ])
  have hs (k : ℕ) : 0 ≤ S.r (k - 1) ^ (-(K.tau α / 16)) :=
    Real.rpow_nonneg (hierarchy_radius_pos S _).le _
  refine (Finset.sum_le_sum (fun k _ => hterm k)).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 1000)).1
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hs k)]
  have heq (k : ℕ) : ENNReal.ofReal (S.r (k - 1) ^ (-(K.tau α / 16))) = a (f k) := by
    simp only [a, f, Scales.radius, ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
  simp only [heq]
  change ∑ k ∈ B, a (f k) ≤ _
  rw [← Finset.sum_image hf]
  exact (ENNReal.sum_le_tsum (B.image f)).trans (by norm_num [a] at hgeo ⊢; exact hgeo)

private theorem real_radius_cap (L : Set (LBall d)) (W : Set (Vec d))
    (htop : meetingRadius (ballsOfList L) W ≠ ∞) (c : LBall d) (hc : c ∈ L)
    (hW : (closedEBall c.center c.radius ∩ W).Nonempty) :
    c.radius ≤ (meetingRadius (ballsOfList L) W).toReal := by
  have hm : ENNReal.ofReal c.radius ≤ meetingRadius (ballsOfList L) W :=
    le_iSup_of_le (c.center, c.radius) (le_iSup_of_le ⟨c, hc, rfl⟩ (le_iSup_of_le hW le_rfl))
  rw [← ENNReal.ofReal_toReal htop] at hm
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hm

/-- A uniform base threshold for the two paid-length estimates. -/
theorem quotient_paid_threshold (hd : 3 ≤ d) (hα : 1 < α)
    (hSep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cRad d * cAttach d → ∀ L : Set (LBall d), IsRescaledList H A L →
      ∀ (W : Set (PDE.Vec d)) (x y : PDE.Vec d) (P : List (PDE.Vec d)),
      IsPolygonPath x y P → (∀ a ∈ P, a ∈ W) →
      (10 * meetingRadius (ballsOfList L) W ≤ ENNReal.ofReal (PDE.vecEuclideanNorm (x - y)) →
        0.76 * PDE.vecEuclideanNorm (x - y) ≤ paidLength (ballsOfList L) P) ∧
      (1000 * meetingRadius (ballsOfList L) W ≤ ENNReal.ofReal (PDE.vecEuclideanNorm (x - y)) →
        0.99 * PDE.vecEuclideanNorm (x - y) ≤ paidLength (ballsOfList L) P) := by
  have hτ : 0 < K.tau α := hierarchy_tau_pos hα
  have hRad : 0 < cRad d := by unfold cRad; positivity
  have hAttach : 0 < cAttach d := hRad.trans
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2)
  have hK : 2 * cRad d * cAttach d ≤ K.rSep := (le_add_of_nonneg_left (by positivity)).trans hSep
  obtain ⟨Nsep, hNsep⟩ := hierarchy_separation_threshold hd hK (α := α)
  obtain ⟨Nsum, hNsum⟩ := hierarchy_radius_sum_threshold ((by positivity : 0 ≤
    2 * cRad d * cAttach d).trans hK) hα
  obtain ⟨Ngap, hNgap⟩ := hierarchy_scale_threshold (K := K) hα
    (2 * cRad d * cAttach d * 16000) (by positivity) (K.tau α / 4) (by positivity)
  let C := max (4 * cAttach d) ((5 : ℝ) ^ d * (2 * cAttach d))
  have hC : 0 < C := (show 0 < 4 * cAttach d by positivity).trans_le (le_max_left _ _)
  obtain ⟨Nsc, hNsc⟩ := hierarchy_scale_threshold (K := K) hα C hC (K.tau α) hτ
  obtain ⟨Ngeo, hNgeo⟩ := hierarchy_geometric_threshold (K := K) hα (K.tau α / 16) (by positivity)
  refine ⟨max (max Nsep Nsum) (max Ngap (max Nsc Ngeo)), ?_⟩
  intro S hS n H hH A hA hAmax L hL W x y P hP hW
  have hss := (le_max_left (max Nsep Nsum) (max Ngap (max Nsc Ngeo))).trans hS
  have hgs := (le_max_right (max Nsep Nsum) (max Ngap (max Nsc Ngeo))).trans hS
  have hSepS := (le_max_left Nsep Nsum).trans hss
  have hSumS := (le_max_right Nsep Nsum).trans hss
  have hGapS := (le_max_left Ngap (max Nsc Ngeo)).trans hgs
  have hscgeo := (le_max_right Ngap (max Nsc Ngeo)).trans hgs
  have hScS := (le_max_left Nsc Ngeo).trans hscgeo
  have hGeoS := (le_max_right Nsc Ngeo).trans hscgeo
  have ⟨hgap, hsep⟩ := hNsep S hSepS n H hH A hA hAmax L hL
  let D := vecEuclideanNorm (x - y)
  let B := meetingRadius (ballsOfList L) W
  let b := B.toReal
  have hD : 0 ≤ D := vecEuclideanNorm_nonneg _
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  let I := {c : LBall d // c ∈ L ∧ (closedEBall c.center c.radius ∩ W).Nonempty}
  let F : I → LBall d := Subtype.val
  let gen (i : I) := (F i).label.generation
  let g := gHole S
  let sigma := K.rSep / A - 1
  have hg : 0 ≤ g := by
    dsimp [g, gHole, gammaStar]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (hierarchy_radius_pos S _).le _)
  have hgsmall : g ≤ 1 / 16000 := by
    have h := hNgap S hGapS 0
    dsimp [g, gHole, gammaStar]
    rw [show -(K.tau α) / 4 = -(K.tau α / 4) by ring,
      Real.rpow_neg (hierarchy_radius_pos S _).le, ← div_eq_mul_inv]
    have hrp := Real.rpow_pos_of_pos (hierarchy_radius_pos S 0) (K.tau α / 4)
    apply (div_le_iff₀ hrp).2
    linarith only [h]
  have hsigma : 90001 ≤ sigma := by
    have hA' : 0 < A := zero_lt_one.trans_le hA
    have hmul := mul_le_mul_of_nonneg_left hAmax (show (0 : ℝ) ≤ 90002 by norm_num)
    have hdiv : 90002 ≤ K.rSep / A := (le_div_iff₀ hA').2 (by linarith only [hmul, hSep])
    dsimp [sigma]
    linarith only [hdiv]
  have hmem (i : I) : (F i).label ∈ H := (hL.2 i.val i.property.1).1
  have hrad (i : I) : (F i).radius ≤ (2 * cAttach d) * (cRad d * (F i).label.radius) := calc
    _ ≤ A * (F i).label.radius := (hL.2 i.val i.property.1).2.2.1
    _ ≤ (2 * cRad d * cAttach d) * (F i).label.radius :=
      mul_le_mul_of_nonneg_right hAmax (hH.1.1 _ (hmem i)).1.le
    _ = _ := by ring
  have hcenter (i : I) :
      vecEuclideanNorm ((F i).label.center - (F i).center) + (F i).radius ≤ S.r (gen i) := by
    have hshift := (hL.2 i.val i.property.1).2.2.2
    rw [vecEuclideanNorm_sub_comm] at hshift
    have hr := (hL.2 i.val i.property.1).2.2.1
    have hle : 2 * A * (F i).label.radius ≤
        (4 * cAttach d) * (cRad d * (F i).label.radius) := by
      have h := mul_le_mul_of_nonneg_right hAmax (hH.1.1 _ (hmem i)).1.le
      linarith only [h]
    have hupper := (hH.2.2.1 _ (hmem i)).2
    have hfactor := scale_factor_le_one S (gen i - 1)
      ((le_max_left _ _).trans (hNsc S hScS (gen i - 1)))
    calc
      _ ≤ 2 * A * (F i).label.radius := by linarith only [hshift, hr]
      _ ≤ _ := hle
      _ ≤ (4 * cAttach d) * (S.r (gen i - 1) ^ (-(2.25 * K.tau α)) * S.r (gen i)) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (hierarchy_radius_pos S _).le hfactor
  have hlower (i : I) : S.r (gen i - 9) ≤ (F i).radius := by
    have h := Real.one_le_rpow (hierarchy_radius_one_le S (gen i - 1))
      (show 0 ≤ 2.1 * K.tau α by positivity)
    exact (le_mul_of_one_le_left (hierarchy_radius_pos S _).le h).trans
      ((hH.2.2.1 _ (hmem i)).1.trans (hL.2 i.val i.property.1).2.1)
  have hinj : Function.Injective (fun i : I => (F i).label) := fun i j h =>
    Subtype.ext (hL.1 i.property.1 j.property.1 h)
  have hindex (B' : Vec d × ℝ) (hB' : B' ∈ ballsOfList L)
      (hmeet : (closedEBall B'.1 B'.2 ∩ W).Nonempty) :
      ∃ i : I, (F i).center = B'.1 ∧ (F i).radius = B'.2 := by
    obtain ⟨i, hi, rfl⟩ := hB'
    exact ⟨⟨i, hi, hmeet⟩, rfl, rfl⟩
  obtain ⟨cs, hnd, hcs⟩ := exists_nodup_chordRoute (F := F) hindex hP hW
  have hroute (htop : B ≠ ∞) (hbD : b ≤ D) :
      (997 / 1000) * D - (2001 / 1000) * b ≤ paidLength (ballsOfList L) P := by
    let w (k : ℕ) := (5 : ℝ) ^ d * (2 * cAttach d) * S.r (k - 1) ^ (-(2 * K.tau α))
    have hw (k : ℕ) : 0 ≤ w k := by
      dsimp [w]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (hierarchy_radius_pos S _).le _)
    have hbudget : ∑ k ∈ Finset.Icc 9 n, w k ≤ 1 / 1000 :=
      small_scale_budget S n (fun i => (le_max_right _ _).trans (hNsc S hScS i)) (hNgeo S hGeoS)
    have hsmall := sum_small_chords_le gen x y cs hnd n
      (fun i => (hH.1.1 _ (hmem i)).2) S.r D hD w hw hbudget (by
        intro k hk
        exact sum_smallScale_chord_length_le S F x y cs hnd hmem hinj
          (fun β hβ => (hH.1.1 β hβ).1) k (by positivity) hrad
          (fun i hi => hi ▸ hcenter i) (fun q => by
            have h := hNsum S hSumS n H hH k q
            simpa only [ScaleParameters.r, ScaleParameters.m,
              show k - 1 + 2 = k + 1 by omega] using h))
    have hlarge := sum_largeScale_chord_length_le F gen S.r (hierarchy_radius_mono S)
      x y cs hnd hb hg hgsmall hbD hsigma
      (fun i => real_radius_cap L W htop i.val i.property.1 i.property.2) hlower
      (fun {i j} h => hgap i.val i.property.1 j.val j.property.1 h)
      (fun {i j} h he => hsep i.val i.property.1 j.val j.property.1 (hinj.ne h) he)
    have hsplit := sum_chords_split gen cs S.r D
    have hT := norm_sub_le_chordRouteLength x y cs
    change D ≤ _ at hT
    have ht₀ : 0 ≤ chordRouteLength x y cs := hD.trans hT
    unfold chordRouteLength at hsmall hlarge hT ht₀
    linarith only [hsmall, hlarge, hsplit, hcs, hT, ht₀]
  have real_threshold (m : ℝ) (hm : 1 ≤ m)
      (h : ENNReal.ofReal m * B ≤ ENNReal.ofReal D) : B ≠ ∞ ∧ m * b ≤ D := by
    have hm' : 1 ≤ ENNReal.ofReal m := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hm
    have htop : B ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((le_mul_of_one_le_left (show 0 ≤ B from zero_le) hm').trans h)
    refine ⟨htop, (ENNReal.ofReal_le_ofReal_iff hD).1 ?_⟩
    rwa [ENNReal.ofReal_mul (zero_le_one.trans hm), ENNReal.ofReal_toReal htop]
  constructor
  · intro h
    obtain ⟨htop, hbD⟩ := real_threshold 10 (by norm_num) (by simpa only [ENNReal.ofReal_ofNat] using h)
    linarith only [hroute htop (by linarith only [hbD, hb]), hbD, hD]
  · intro h
    obtain ⟨htop, hbD⟩ := real_threshold 1000 (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using h)
    linarith only [hroute htop (by linarith only [hbD, hb]), hbD, hD]

/-- **`l.quotient`(b)** (Section 7 of an earlier version). -/
theorem quotientDist_paid_lower_bound (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cRad d * cAttach d → ∀ L : Set (LBall d), IsRescaledList H A L →
      ∀ W : Set (PDE.Vec d), IsClosed W → ∀ (x y : PDE.Vec d) (P : List (PDE.Vec d)),
      IsPolygonPath x y P → IsPathIn W P →
      (10 * meetingRadius (ballsOfList L) W ≤ ENNReal.ofReal (PDE.vecEuclideanNorm (x - y)) →
        0.76 * PDE.vecEuclideanNorm (x - y) ≤ paidLength (ballsOfList L) P) ∧
      (1000 * meetingRadius (ballsOfList L) W ≤ ENNReal.ofReal (PDE.vecEuclideanNorm (x - y)) →
        0.99 * PDE.vecEuclideanNorm (x - y) ≤ paidLength (ballsOfList L) P) := by
  apply forHierarchyScales_of_threshold (90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d))
  intro K hsep α hα _
  obtain ⟨N, hN⟩ := quotient_paid_threshold hd hα hsep
  exact ⟨N, fun S hS n H hH A ha hA L hL W _ x y P hP hW =>
    hN S hS n H hH A ha hA L hL W x y P hP hW.1⟩

end IsotropicDrift.Construction

end
