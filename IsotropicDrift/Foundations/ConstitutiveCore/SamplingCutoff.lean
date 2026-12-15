/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import PDEFoundation.Sobolev.Ch4.LipschitzProduct

/-!
# The sampling cutoffs of the constitutive comparison

The ramp for `sampLabel β` has plateau radius `r̂_β/4`, gradient bound
`3/s_β`, and support compactly inside its sampling ball
(Section 11 and Section 8).
-/

public section

open Filter MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}

private def lowerSamples (H : Set (Label d)) (s : Label d) : Set (Vec d × ℝ) :=
  {q | ∃ s' ∈ sampLabel '' H, s'.generation < s.generation ∧ q = (s'.center, s'.radius)}

private theorem eucLip_quotientDist (F : Set (Vec d × ℝ)) (z : Vec d) :
    EucLip 1 (fun x => quotientDistBalls F x z) := by
  classical
  intro x y
  rw [one_mul, abs_le]
  have hx := quotientDistBalls_le_prefix F x y z
  have hy := quotientDistBalls_le_prefix F y x z
  have hstep (a b : Vec d) :
      (if ∃ B ∈ F, a ∈ closedEBall B.1 B.2 ∧ b ∈ closedEBall B.1 B.2 then 0
        else vecEuclideanNorm (b - a)) ≤ vecEuclideanNorm (b - a) := by
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · exact le_rfl
  have hx' := hx.trans (add_le_add_left (hstep x y) _)
  have hy' := hy.trans (add_le_add_left (hstep y x) _)
  rw [vecEuclideanNorm_sub_comm y x] at hx'
  exact ⟨by linarith only [hy'], by linarith only [hx']⟩

private theorem quotientDist_le_norm (F : Set (Vec d × ℝ)) (x y : Vec d) :
    quotientDistBalls F x y ≤ vecEuclideanNorm (x - y) := by
  classical
  have h := quotientDistBalls_le_paidLength F
    (show IsPolygonPath x y [x, y] from ⟨rfl, rfl⟩)
  refine h.trans ?_
  simp only [paidLength, pathSteps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, vecEuclideanNorm_sub_comm y x]
  split_ifs
  · exact vecEuclideanNorm_nonneg _
  · exact le_rfl

private theorem sampCutoff_eucLip (H : Set (Label d)) {s : Label d} (hs : 0 < s.radius) :
    EucLip (3 / s.radius) (sampCutoff H s) := by
  let q := fun x => quotientDistBalls (lowerSamples H s) x s.center
  have hq : EucLip 1 q := eucLip_quotientDist _ _
  have hexp : sampCutoff H s = fun x => max 0 (min 1 (2 - (3 / s.radius) * q x)) := by
    funext x
    unfold sampCutoff ramp
    change max 0 (min 1 ((1 / 2 - q x / (4 / 3 * s.radius)) / (1 / 2 - 1 / 4))) = _
    congr 2
    field_simp
    ring
  rw [hexp]
  have hm := ((EucLip.const (d := d) 2).sub (hq.smul (3 / s.radius)))
  rw [abs_of_nonneg (div_nonneg (by norm_num) hs.le), mul_one, zero_add] at hm
  have hnonneg : 0 ≤ (3 : ℝ) / s.radius := by positivity
  simpa only [max_eq_right hnonneg] using
    (EucLip.const (d := d) 0).max ((EucLip.const (d := d) 1).min hm)

private theorem sampCutoff_const_lower (H : Set (Label d)) {s s' : Label d}
    (hs' : s' ∈ sampLabel '' H) (hlt : s'.generation < s.generation) :
    ∃ c : ℝ, ∀ x ∈ eBall s'.center s'.radius, sampCutoff H s x = c := by
  refine ⟨sampCutoff H s s'.center, ?_⟩
  intro x hx
  have h₁ := quotientDistBalls_le_prefix (lowerSamples H s) x s'.center s.center
  have h₂ := quotientDistBalls_le_prefix (lowerSamples H s) s'.center x s.center
  have hb : vecEuclideanNorm (x - s'.center) < s'.radius := hx
  have hx' : x ∈ closedEBall s'.center s'.radius := hb.le
  have hy : s'.center ∈ closedEBall s'.center s'.radius := by
    change vecEuclideanNorm (s'.center - s'.center) ≤ _
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact (vecEuclideanNorm_nonneg _).trans hb.le
  have hmem : (s'.center, s'.radius) ∈ lowerSamples H s := ⟨s', hs', hlt, rfl⟩
  rw [ite_eq_left ⟨_, hmem, hx', hy⟩, zero_add] at h₁
  rw [ite_eq_left ⟨_, hmem, hy, hx'⟩, zero_add] at h₂
  change ramp (1 / 4) (1 / 2) (quotientDistBalls (lowerSamples H s) x s.center / (4 / 3 * s.radius)) =
    ramp (1 / 4) (1 / 2) (quotientDistBalls (lowerSamples H s) s'.center s.center / (4 / 3 * s.radius))
  rw [le_antisymm h₁ h₂]

/-- The prescribed sampling cutoff is one on the quarter-radius plateau
(Section 11). -/
theorem sampCutoff_eq_one (hH : IsAdmissibleHierarchy p.S N H) {β : Label d} (hβ : β ∈ H)
    {x : Vec d} (hx : x ∈ eBall β.center ((1 / 4) * (cRad d * β.radius))) :
    sampCutoff H (sampLabel β) x = 1 := by
  have hR := expanded_radius_pos hH hβ
  let q := quotientDistBalls (lowerSamples H (sampLabel β)) x β.center
  have hx' : vecEuclideanNorm (x - β.center) < 1 / 4 * (cRad d * β.radius) := hx
  have hq : q ≤ 1 / 4 * (cRad d * β.radius) := (quotientDist_le_norm _ _ _).trans hx'.le
  unfold sampCutoff ramp
  change max 0 (min 1 ((1 / 2 - q / (4 / 3 * (3 / 4 * (cRad d * β.radius)))) /
    (1 / 2 - 1 / 4))) = _
  rw [show (4 / 3 : ℝ) * (3 / 4 * (cRad d * β.radius)) = cRad d * β.radius by ring]
  rw [min_eq_left, max_eq_right zero_le_one]
  apply (le_div_iff₀ (by norm_num)).mpr
  have hq' : q / (cRad d * β.radius) ≤ 1 / 4 := (div_le_iff₀ hR).mpr hq
  linarith only [hq']

private theorem sampCutoff_eq_zero_of_quotient (H : Set (Label d)) {β : Label d}
    (hR : 0 < cRad d * β.radius) {x : Vec d}
    (hx : (1 / 2) * (cRad d * β.radius) ≤
      quotientDistBalls (lowerSamples H (sampLabel β)) x β.center) :
    sampCutoff H (sampLabel β) x = 0 := by
  unfold sampCutoff ramp
  change max 0 (min 1 ((1 / 2 - quotientDistBalls (lowerSamples H (sampLabel β)) x β.center /
    (4 / 3 * (3 / 4 * (cRad d * β.radius)))) / (1 / 2 - 1 / 4))) = _
  rw [show (4 / 3 : ℝ) * (3 / 4 * (cRad d * β.radius)) = cRad d * β.radius by ring, max_eq_left]
  refine (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (by norm_num))
  exact (le_div_iff₀ hR).mpr hx

private theorem lowerSamples_eq_ballsOfList (H : Set (Label d)) (β : Label d) :
    lowerSamples H (sampLabel β) = ballsOfList
      ((fun γ : Label d => (⟨γ, γ.center, 3 / 4 * (cRad d * γ.radius)⟩ : LBall d)) ''
        {γ ∈ H | γ.generation < β.generation}) := by
  ext q
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, hlt, rfl⟩
    exact ⟨_, ⟨γ, ⟨hγ, hlt⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨γ, ⟨hγ, hlt⟩, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ hγ, hlt, rfl⟩

/-- The cutoff support is in the closed `0.51 r̂` ball, as in Section 11.
The separation and base thresholds are those in `l.quotient(b)` (Section 7).
The lower sampling balls here have radii at most `r̂/4000`. -/
theorem sampCutoff_support_threshold (hd : 3 ≤ d)
    {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α)
    (hsep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ M : ℕ, ∀ (S : ScaleParameters K α), M ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ β ∈ H,
        (∀ γ ∈ H, γ.generation < β.generation →
          3 / 4 * (cRad d * γ.radius) ≤ (cRad d * β.radius) / 4000) →
        tsupport (sampCutoff H (sampLabel β)) ⊆ closedEBall β.center (0.51 * (cRad d * β.radius)) := by
  obtain ⟨M, hM⟩ := quotient_paid_threshold hd hα hsep
  refine ⟨M, ?_⟩
  intro S hS n H hH β hβ hgap
  let A := (3 / 4 : ℝ) * cRad d
  let L := (fun γ : Label d => (⟨γ, γ.center, 3 / 4 * (cRad d * γ.radius)⟩ : LBall d)) ''
    {γ ∈ H | γ.generation < β.generation}
  have hc : 2 ≤ cRad d := by
    unfold cRad
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [hp]
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hc]
  have hAttach : 2 ≤ cAttach d := hc.trans
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hAle : A ≤ 2 * cRad d * cAttach d := by
    dsimp only [A]
    have ht := mul_le_mul_of_nonneg_left hAttach (show 0 ≤ 2 * cRad d by positivity)
    linarith only [ht, hc]
  have hL : IsRescaledList H A L := by
    constructor
    · rintro _ ⟨γ, _, rfl⟩ _ ⟨γ', _, rfl⟩ h
      change γ = γ' at h
      rw [h]
    · rintro _ ⟨γ, hγ, rfl⟩
      have hr := (hH.1.1 γ hγ.1).1.le
      change γ ∈ H ∧ γ.radius ≤ 3 / 4 * (cRad d * γ.radius) ∧
        3 / 4 * (cRad d * γ.radius) ≤ A * γ.radius ∧
        vecEuclideanNorm (γ.center - γ.center) ≤ A * γ.radius
      rw [← mul_assoc, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact ⟨hγ.1, le_mul_of_one_le_left hr hA, le_rfl,
        mul_nonneg (zero_le_one.trans hA) hr⟩
  let R := cRad d * β.radius
  have hR : 0 < R := by unfold R cRad; have := (hH.1.1 β hβ).1; positivity
  have hFm : lowerSamples H (sampLabel β) = ballsOfList L := lowerSamples_eq_ballsOfList H β
  have hmeet : meetingRadius (ballsOfList L) (univ : Set (Vec d)) ≤ ENNReal.ofReal (R / 4000) := by
    rw [← hFm]
    apply iSup_le
    intro q
    exact iSup_le fun ⟨_, ⟨γ, hγ, rfl⟩, hlt, hq⟩ => iSup_le fun _ => by
      rw [hq]
      exact ENNReal.ofReal_le_ofReal (hgap γ hγ hlt)
  have hclosed : IsClosed (closedEBall β.center (0.51 * R)) :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  apply closure_minimal _ hclosed
  intro x hx
  by_contra hnx
  have hdist : 0.51 * R < vecEuclideanNorm (x - β.center) := lt_of_not_ge hnx
  have hsmall : 1000 * meetingRadius (ballsOfList L) (univ : Set (Vec d)) ≤
      ENNReal.ofReal (vecEuclideanNorm (x - β.center)) := by
    refine (mul_le_mul_of_nonneg_left hmeet (show (0 : ℝ≥0∞) ≤ 1000 from bot_le)).trans ?_
    rw [show (1000 : ℝ≥0∞) = ENNReal.ofReal 1000 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1000)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hR, hdist])
  have hq : (1 / 2) * R ≤ quotientDistBalls (lowerSamples H (sampLabel β)) x β.center := by
    rw [hFm]
    apply le_quotientDistBalls
    intro P hP
    exact (show 1 / 2 * R ≤ 0.99 * vecEuclideanNorm (x - β.center) by
      linarith only [hdist, hR]).trans
      ((hM S hS n H hH A hA hAle L hL univ x β.center P hP
        (fun _ _ => mem_univ _)).2 hsmall)
  exact hx (sampCutoff_eq_zero_of_quotient H hR hq)

private theorem sampLabel_closed_le_ten (hH : IsAdmissibleHierarchy p.S N H)
    {β : Label d} (hβ : β ∈ H) :
    closure (eBall (sampLabel β).center (sampLabel β).radius) ⊆
      eBall β.center (10 * (cRad d * β.radius)) := by
  have hB : IsClosed (closedEBall (sampLabel β).center (sampLabel β).radius) :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  refine (closure_minimal (fun x hx => ?_) hB).trans ?_
  · exact (show vecEuclideanNorm (x - (sampLabel β).center) < (sampLabel β).radius from hx).le
  · intro x hx
    exact (show vecEuclideanNorm (x - β.center) ≤ 3 / 4 * (cRad d * β.radius) from hx).trans_lt
      (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))

private theorem sampling_disjoint (hH : IsAdmissibleHierarchy p.S N H)
    {β γ : Label d} (hβ : β ∈ H) (hγ : γ ∈ H) (hne : β ≠ γ)
    (hgen : β.generation = γ.generation) :
    Disjoint (eBall (sampLabel β).center (sampLabel β).radius)
      (eBall (sampLabel γ).center (sampLabel γ).radius) := by
  refine disjoint_left.mpr fun x hxβ hxγ => ?_
  have hxβ' : vecEuclideanNorm (x - β.center) < 3 / 4 * (cRad d * β.radius) := hxβ
  have hxγ' : vecEuclideanNorm (x - γ.center) < 3 / 4 * (cRad d * γ.radius) := hxγ
  have ht := vecEuclideanNorm_add_le (β.center - x) (x - γ.center)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm β.center x] at ht
  have hs := (mul_le_mul_of_nonneg_right p.K.rSep_ge
    (add_nonneg (hH.1.1 β hβ).1.le (hH.1.1 γ hγ).1.le)).trans (hH.2.1 β hβ γ hγ hne hgen)
  have hr := add_pos (expanded_radius_pos hH hβ) (expanded_radius_pos hH hγ)
  rw [show 24 * cRad d * (β.radius + γ.radius) =
    24 * (cRad d * β.radius + cRad d * γ.radius) by ring] at hs
  linarith only [ht, hs, hxβ', hxγ', hr]

private theorem sampling_gradient (ζ : Vec d → ℝ) {L : ℝ}
    (hζ : EucLip L ζ) (hL : 0 ≤ L) :
    ∃ Dζ : Vec d → Vec d, VecMemLp ⊤ univ Dζ ∧ HasWeakGradientOn univ ζ Dζ ∧
      ∀ᵐ x ∂volume, vecEuclideanNorm (Dζ x) ≤ L := by
  refine ⟨classicalGradient ζ, ?_, fun i => hζ.hasWeakPartialDerivOn_univ hL i, ?_⟩
  · intro i
    rw [Measure.restrict_univ]
    exact memLp_top_of_bound (EucLip.aestronglyMeasurable_partialDeriv i) L (by
      filter_upwards [hζ.ae_abs_partialDeriv_le hL i] with x hx
      exact hx)
  · filter_upwards [hζ.ae_differentiableAt hL] with x hx
    exact hζ.vecEuclideanNorm_classicalGradient_le hL hx

/-- The entire sampling configuration of a whole `H(10)` component
satisfies the hypotheses of the flattening lemma (Section 11). -/
theorem sampCutoff_flatHyp (hH : IsAdmissibleHierarchy p.S N H) {C : Set (Vec d)}
    (ho : IsOpen C) (hCb : Bornology.IsBounded C)
    (hsupp : ∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
      closedEBall β.center (0.51 * (cRad d * β.radius))) :
    FlatHyp C (sampLabel '' labelsInside H 10 C) (sampCutoff H) := by
  have hfinite : (labelsInside H 10 C).Finite := by
    apply (finite_labels_meeting_ten hH hCb).subset
    intro β hβ
    have hm : β.center ∈ eBall β.center (10 * (cRad d * β.radius)) := by
      change vecEuclideanNorm (β.center - β.center) < _
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_pos (by norm_num) (expanded_radius_pos hH hβ.1)
    exact ⟨hβ.1, β.center, hm, hβ.2 hm⟩
  refine ⟨ho, hfinite.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact ⟨mul_pos (by norm_num) (expanded_radius_pos hH hβ.1),
      (sampLabel_closed_le_ten hH hβ.1).trans hβ.2⟩
  · rintro _ ⟨β, hβ, rfl⟩ _ ⟨γ, hγ, rfl⟩ hne hg
    exact sampling_disjoint hH hβ.1 hγ.1 (fun h => hne (congrArg sampLabel h)) hg
  · rintro _ ⟨β, hβ, rfl⟩
    let s := sampLabel β
    have hR := expanded_radius_pos hH hβ.1
    have hs : 0 < s.radius := mul_pos (by norm_num) hR
    have hL : 0 ≤ (3 : ℝ) / s.radius := by positivity
    have hLip := sampCutoff_eucLip H hs
    refine ⟨?_, ⟨_, hLip.lipschitzWith hL⟩, ?_, ?_, sampling_gradient _ hLip hL, ?_⟩
    · intro x
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · have hrad : 0 ≤ 0.51 * (cRad d * β.radius) := mul_nonneg (by norm_num) hR.le
      have he : closedEBall β.center (0.51 * (cRad d * β.radius)) =
          euclideanClosedBall β.center (0.51 * (cRad d * β.radius)) :=
        Set.ext fun _ => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hrad).symm
      have hc := he ▸ isCompact_euclideanClosedBall β.center hrad
      exact hc.of_isClosed_subset (isClosed_tsupport _) (hsupp β hβ.1)
    · exact (hsupp β hβ.1).trans fun x hx =>
        (show vecEuclideanNorm (x - β.center) ≤ 0.51 * (cRad d * β.radius) from hx).trans_lt
          (mul_lt_mul_of_pos_right (by norm_num : (0.51 : ℝ) < 3 / 4) hR)
    · intro s' hs' hlt
      exact sampCutoff_const_lower H ((image_mono (fun _ h => h.1 :
        labelsInside H 10 C ⊆ H)) hs') hlt

end IsotropicDrift.Foundations.ConstitutiveCore
