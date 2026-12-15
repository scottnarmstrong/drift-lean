/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Proofs.Clearing.CanonicalRemoval
public import IsotropicDrift.Foundations.Clearing.RemovalSupport
public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
import IsotropicDrift.Proofs.Clearing.ClosedParents
import IsotropicDrift.Proofs.Clearing.RetainedGeometry
import IsotropicDrift.Proofs.Clearing.Sparsity
import IsotropicDrift.Proofs.Clearing.Standing
import IsotropicDrift.Foundations.HarnackCore.BallTools
import Mathlib.Tactic.Linarith

/-! # Applying fixed-cutoff current removal in a retained-ball window -/

public section

open PDE Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations IsotropicDrift.Foundations.Clearing

variable {d : ℕ}

private theorem disjoint_doubles_of_sep {a b : Label d}
    (ha : 0 < a.radius) (hb : 0 < b.radius)
    (h : 2 * (a.radius + b.radius) ≤ vecEuclideanNorm (a.center - b.center)) :
    Disjoint (euclideanBall a.center (2 * a.radius)) (euclideanBall b.center (2 * b.radius)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hxa := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos two_pos ha)).mp hx
  have hxb := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos two_pos hb)).mp hy
  have htri := vecEuclideanNorm_add_le (a.center - x) (x - b.center)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm a.center x] at htri
  linarith only [htri, h, hxa, hxb]

/-- Clear the supported current inside a window covered by a finite list of
retained balls. The size and support conditions apply to the geometry of
the removal recursion before the current data are supplied. -/
theorem exists_clearing_canonical_window_removal (hd : 3 ≤ d) :
    ∃ (C : ℝ≥0∞) (gMax : ℝ) (vMax : ℝ≥0∞),
      C < ∞ ∧ 0 < gMax ∧ gMax ≤ 1 / 2 ∧ 0 < vMax ∧
      ∀ (κ : KitConstants d) (p : ConstructionParams d), κ.Standing p →
        49 ≤ κ.RStar →
        κ.gStar ≤ 2 * cRad d * cAttach d * (3 : ℝ) ^ (-100 : ℝ) →
        κ.gStar ≤ (1000000 * ((d : ℝ) + 1))⁻¹ →
        κ.gStar ≤ gMax → ENNReal.ofReal κ.vStar ≤ vMax →
      ∀ (n : ℕ) (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
      ∀ (s t q : ℝ), ((s = 2 * d ∧ t = 4 * d ∧ q = 8 * d) ∨
        (s = 3 ∧ t = 12 * d / (4 * d - 3) ∧ q = 6 * d / (2 * d - 3))) →
      ∀ (k : ℕ), 9 ≤ k → ∀ (W S₀ : Set (Vec d)), IsCompact S₀ →
      ∀ (F : Finset (Label d)), (↑F : Set (Label d)) ⊆ Bs →
        (∀ γ ∈ Bs, (euclideanClosedBall γ.center γ.radius ∩ W).Nonempty → γ ∈ F) →
        let c (i : F) := i.val.center
        let ρ (i : F) := i.val.radius
        let j (i : F) := i.val.generation
        let S₉ := removalSupport c ρ j k S₀ (k - 9)
        let O := ⋃ γ : {γ ∈ Bs | k ≤ γ.generation}, euclideanClosedBall γ.val.center γ.val.radius
        S₉ ⊆ W →
      ∀ b : ℝ, 0 ≤ b → (∀ i : F, j i < k → ρ i ≤ b) →
      ∀ f G₀, MemLp f (ENNReal.ofReal s) volume → GradMemLpOn univ (ENNReal.ofReal t) G₀ →
        Function.support f ⊆ S₀ \ obstacleSet Bs →
        Function.support G₀ ⊆ S₀ \ O → DeRham.has_divergence G₀ (-f) →
        let P := removalProcessed c ρ j k S₀
        letI : Fintype P := Fintype.ofFinite P
        let date (i : P) : Fin k := ⟨j i.val, i.property.2.1⟩
        let ζ (i : P) := canonicalBallCutoff (c i.val) (9 * ρ i.val / 8) (3 * ρ i.val / 2)
        let D (i : F) := euclideanClosedBall (c i) (ρ i)
        let B (i : F) := euclideanBall (c i) (2 * ρ i)
        let O' := ⋃ i : {i : F // i ∉ P}, D i.val
        let W' (i : P) := B i.val \ (D i.val ∪
          olderObstacle (fun l : P => (date l).val) (fun l => D l.val) O' (date i))
        ∃ h : P → Vec d → Vec d, IsRemovalTuple date W' ζ f G₀ h ∧
          let G := incomingCurrent (fun i : P => (date i).val) ζ G₀ h 8 k
          GradMemLpOn univ (ENNReal.ofReal t) G ∧
          Function.support G ⊆ S₉ \ obstacleSet Bs ∧ DeRham.has_divergence G (-f) ∧
          eLpNorm (fun x => vecEuclideanNorm (G x - G₀ x)) (ENNReal.ofReal t) volume ≤
            C * (eLpNorm (fun x => vecEuclideanNorm (G₀ x)) (ENNReal.ofReal t) volume +
              ENNReal.ofReal b ^ (3 / 4 : ℝ) * eLpNorm f (ENNReal.ofReal s) volume) := by
  classical
  obtain ⟨C, gR, vR, hC, hgR, hvR, _, hR⟩ := exists_canonical_removal_current hd
  obtain ⟨gV, hgV, hV⟩ := exists_clearing_retained_sparsity hd
  let gMax := min (1 / 2) (min gR gV)
  refine ⟨C, gMax, vR, hC, lt_min (by norm_num) (lt_min hgR hgV), min_le_left _ _, hvR, ?_⟩
  intro κ p hStand hRStar hGBase hGSmall hGMax hVMax n Bs hBs s t q hex
    k hk W S₀ hS₀ F hF hCover c ρ j S₉ O hSW b hb hbnd f G₀ hf hG₀ hfs hGs hDiv
    P date ζ D B O' W'
  let : Fintype P := Fintype.ofFinite P
  obtain ⟨hSep, hm, hg, hgs⟩ := fixed_geometry_bounds_of_standing hStand hRStar hGBase hGSmall
  obtain ⟨hballs, hGap, hSpace⟩ := clearing_retained_spacing hd hBs hSep hm hg hgs
  have hpos (i : F) : 0 < ρ i := (hballs i.val (hF i.property)).1
  have hgen (i : F) : 9 ≤ j i := (hballs i.val (hF i.property)).2.1
  have hgMax := hStand.2.2.2.1.trans hGMax
  have hSmallV := (tsum_clearingVolumeFraction_le hStand).trans hVMax
  let U (l : ℕ) := ⋃ i : {i : P // j i.val = l}, B i.val.val
  have hOpen (i : F) : B i = eBall (c i) (2 * ρ i) :=
    (HarnackCore.eBall_eq_euclideanBall _ (mul_pos two_pos (hpos i))).symm
  have hD (i i' : F) (hne : i ≠ i') (he : j i = j i') : Disjoint (B i) (B i') := by
    have hh := hSpace i.val (hF i.property) i'.val (hF i'.property)
      (fun h => hne (Subtype.ext h)) he
    have hlo := (show (2 : ℝ) ≤ κ.RStar by linarith only [hRStar]).trans hStand.2.2.1
    exact disjoint_doubles_of_sep (hpos i) (hpos i')
      ((mul_le_mul_of_nonneg_right hlo (add_pos (hpos i) (hpos i')).le).trans hh)
  have hV' (i : P) (l : ℕ) (hl : l < j i.val) :
      volume (B i.val ∩ U l) ≤ clearingVolumeFraction p l * volume (B i.val) := by
    have hsub : U l ⊆ ⋃ γ ∈ {γ ∈ Bs | γ.generation = l}, eBall γ.center (2 * γ.radius) := by
      intro x hx
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨a.val.val.val, ⟨hF a.val.val.property, a.property⟩, hOpen _ ▸ ha⟩
    rw [hOpen]
    exact (measure_mono (inter_subset_inter_right _ hsub)).trans
      (hV p (hgMax.trans ((min_le_right _ _).trans (min_le_right _ _))) n Bs hBs i.val.val
        (hF i.val.property) l hl)
  have hParents (i : P) := clearing_closed_parents_in_finite_family hd hBs hSep hm hg hgs hF
    hCover i.val.property (((euclideanBall_subset_euclideanClosedBall _ _).trans
      ((removal_processed_support c ρ j k S₀).2 i.val i.property)).trans hSW)
  obtain ⟨hS₉, _, hT⟩ := hR s t q hex k hk S₀ hS₀ c ρ j (gHole p.S)
    (clearingVolumeFraction p) hpos hgen hg.le (hgMax.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hSmallV hD (fun i i' => hGap i.val (hF i.property) i'.val (hF i'.property)) hV' hParents
  have hKsub : (⋃ i : F, D i) ⊆ obstacleSet Bs := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply closure_mono (show eBall i.val.center i.val.radius ⊆ ballsSet Bs from
      fun y hy => mem_iUnion₂.mpr ⟨i.val, hF i.property, hy⟩)
    rw [clearing_closure_eBall (show 0 < i.val.radius from hpos i)]
    exact hi
  have hOldSub : (⋃ i : {i : F // k ≤ j i}, D i.val) ⊆ O := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i.val.val, hF i.val.property, i.property⟩, hi⟩
  have hLoc := locallyFinite_retainedLabels_dilated hd hBs hSep hm hg hgs (θ := 1) zero_le_one
  have hK := obstacleSet_eq_iUnion_closedBall (by simpa only [one_mul] using hLoc)
    (fun i hi => (hballs i hi).1)
  have hKlocal : S₉ ∩ obstacleSet Bs ⊆ ⋃ i : F, D i := by
    rintro x ⟨hxS, hxK⟩
    rw [hK] at hxK
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxK
    exact mem_iUnion.mpr ⟨⟨i.val, hCover i.val i.property ⟨x, hi, hSW hxS⟩⟩, hi⟩
  have hData := hT ⟨(f, G₀), hf, hG₀,
    fun _ hx => ⟨(hfs hx).1, fun hz => (hfs hx).2 (hKsub hz)⟩,
    fun _ hx => ⟨(hGs hx).1, fun hz => (hGs hx).2 (hOldSub hz)⟩, hDiv⟩
  obtain ⟨h, hTuple, hGL, hGS, hGD, hEst⟩ := hData
  refine ⟨h, hTuple, hGL, ?_, hGD, hEst.trans ?_⟩
  · exact fun _ hx => ⟨(hGS hx).1, fun hKx => (hGS hx).2 (hKlocal ⟨(hGS hx).1, hKx⟩)⟩
  · apply mul_le_mul_right
    have hM : (Finset.univ.sup fun i : P => ENNReal.ofReal (ρ i.val)) ≤ ENNReal.ofReal b :=
      Finset.sup_le fun i _ => ENNReal.ofReal_le_ofReal (hbnd i.val i.property.2.1)
    have hUm : MeasurableSet (⋃ l, U l) :=
      MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun i => (isOpen_euclideanBall _ _).measurableSet
    exact add_le_add (eLpNorm_indicator_le _ hUm)
      (mul_le_mul_left (ENNReal.rpow_le_rpow hM (show (0 : ℝ) ≤ 3 / 4 by norm_num)) _)

end IsotropicDrift.Construction
