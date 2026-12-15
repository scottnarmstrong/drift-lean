/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Excess.ScaleGeometry
import IsotropicDrift.Foundations.Params.Exponents
import PDEFoundation.Sobolev.Ch4.LipschitzWeak

/-!
# The ramps `ζ_{y,ε}` of the update

`ζ_{y,ε}` is the ramp on `[ε/4, ε/2]` of the quotient distance to `y` collapsing the balls
`B̄_{4 r̂_β}(x_β)`.  For `ε ≥ h = r_{n-2}` it equals `1` on `B_{ε/4}(y)`, is supported in
`B_ε(y)`, has slope at most `4/ε` and has zero gradient on `H(4)`
(Section 11).
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open scoped ENNReal Topology
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCells

variable {d : ℕ}

/-- The ramp `ζ_{y,ε}` of the labels `H` (Section 11). -/
@[expose] noncomputable def cellRamp (H : Set (Label d)) (y : Vec d) (ε : ℝ) (x : Vec d) : ℝ :=
  ramp (ε / 4) (ε / 2)
    (quotientDistBalls ((fun β : Label d => (β.center, 4 * cRad d * β.radius)) '' H) x y)

/-- The quotient distance of `ζ_{y,ε}` is the stage distance `dist_n` of the construction. -/
theorem cellRamp_eq_distN (p : ConstructionParams d) (H : Set (Label d)) (y : Vec d) (ε : ℝ)
    (x : Vec d) : cellRamp H y ε x = ramp (ε / 4) (ε / 2) (distN p H x y) := rfl

/-- For a large base exponent, every expanded radius of an admissible hierarchy at stage `n`
is at most `h / 100`, `h = r_{n-2} = 3 ^ mShifted n`. -/
private theorem exists_small_radius_threshold {K : DimensionalConstants d} {α : ℝ}
    (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
        ∀ β ∈ H, cRad d * β.radius ≤ (3 : ℝ) ^ S.mShifted n / 100 := by
  have hτ := Construction.hierarchy_tau_pos (K := K) hα
  have hτmax : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  have hlim : Tendsto (fun m : ℕ => (3 : ℝ) ^ ((m : ℝ) * (1.25 * K.tau α))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (by norm_num) hτ))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop 900)
  refine ⟨max M 40, fun S hS n H hH β hβ => ?_⟩
  have h40 : 40 ≤ S.mBase := (le_max_right _ _).trans hS
  have hgen := (hH.1.1 β hβ).2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hrad := Construction.label_expanded_radius_le S h40 hH hβ
  set m := S.mShifted (k + 1) with hm
  have hmb : S.mBase ≤ m := by
    rw [hm, Construction.mShifted_eq_exponent]
    exact (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent hτ S.one_le_mBase _)
  have hstep : (S.mShifted (k + 2) : ℝ) ≤ (1 + K.tau α / 2) * m + 1 := by
    have h := (Scales.exponent_step_bounds (m₀ := S.mBase) hτ.le (k + 1)).2
    rw [← Construction.mShifted_eq_exponent, ← Construction.mShifted_eq_exponent] at h
    exact h.le
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hr : S.r k = (3 : ℝ) ^ ((S.mShifted (k + 2) : ℝ)) := (Real.rpow_natCast 3 _).symm
  have hh : (3 : ℝ) ^ m = (3 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 3 _).symm
  rw [hr, ← Real.rpow_mul h3.le] at hrad
  have hexp : (S.mShifted (k + 2) : ℝ) * (1 - 1.75 * K.tau α) ≤
      (m : ℝ) + -((m : ℝ) * (1.25 * K.tau α)) + 1 := by
    have h0 : 0 ≤ 1 - 1.75 * K.tau α := by linarith only [hτmax]
    have h1 := mul_le_mul_of_nonneg_right hstep h0
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h2 : 0 ≤ (m : ℝ) * K.tau α ^ 2 := mul_nonneg hm0 (sq_nonneg _)
    nlinarith only [h1, h2, hτ]
  have hbig := hM m ((le_max_left _ _).trans (hS.trans hmb))
  have hsmall : (3 : ℝ) ^ (-((m : ℝ) * (1.25 * K.tau α))) ≤ 1 / 900 := by
    rw [Real.rpow_neg h3.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hbig
  have hpow := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mpr hexp
  rw [Real.rpow_add h3, Real.rpow_add h3, Real.rpow_one, ← hh] at hpow
  have hmpos : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
  have hchain := hpow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsmall hmpos) h3.le)
  linarith only [hrad, hchain]

/-- **The ramps of the update** (Section 11): for `ε ≥ h = r_{n-2}`,
`ζ_{y,ε}` has values in `[0,1]`, is `4/ε`-Lipschitz, equals `1` on `B_{ε/4}(y)`, is supported
in `B_ε(y)`, satisfies `|∇ζ_{y,ε}| ≤ 4/ε`, and `∇ζ_{y,ε} = 0` on `H(4)`. -/
theorem cellRamp_spec (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ (y : Vec d) (ε : ℝ), (3 : ℝ) ^ S.mShifted n ≤ ε →
        EucLip (4 / ε) (cellRamp H y ε) ∧
        (∀ x, 0 ≤ cellRamp H y ε x ∧ cellRamp H y ε x ≤ 1) ∧
        (∀ x ∈ eBall y (ε / 4), cellRamp H y ε x = 1) ∧
        tsupport (cellRamp H y ε) ⊆ eBall y ε ∧
        (∀ x, vecEuclideanNorm (classicalGradient (cellRamp H y ε) x) ≤ 4 / ε) ∧
        ∀ β ∈ H, ∀ x ∈ eBall β.center (4 * (cRad d * β.radius)),
          classicalGradient (cellRamp H y ε) x = 0 := by
  apply forHierarchyScales_of_threshold
    (90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d))
  intro K hSep α hα _
  obtain ⟨N, hN⟩ := quotient_paid_threshold hd hα hSep
  obtain ⟨M, hM⟩ := exists_small_radius_threshold (K := K) hα
  refine ⟨max N M, fun S hS n H hH y ε hε => ?_⟩
  have hNS : N ≤ S.mBase := (le_max_left _ _).trans hS
  have hMS : M ≤ S.mBase := (le_max_right _ _).trans hS
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hrad (β : Label d) (hβ : β ∈ H) : cRad d * β.radius ≤ ε / 100 :=
    (hM S hMS n H hH β hβ).trans (div_le_div_of_nonneg_right hε (by norm_num))
  set F : Set (Vec d × ℝ) :=
    (fun β : Label d => (β.center, 4 * cRad d * β.radius)) '' H with hF
  set A : ℝ := 4 * cRad d with hAdef
  set L : Set (LBall d) :=
    (fun β : Label d => (⟨β, β.center, 4 * cRad d * β.radius⟩ : LBall d)) '' H with hLdef
  have hcr : 1 ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hL : IsRescaledList H A L := by
    constructor
    · rintro _ ⟨β, _, rfl⟩ _ ⟨β', _, rfl⟩ he
      change β = β' at he
      rw [he]
    · rintro _ ⟨β, hβ, rfl⟩
      have hpos := (hH.1.1 β hβ).1.le
      refine ⟨hβ, ?_, le_rfl, ?_⟩
      · change β.radius ≤ 4 * cRad d * β.radius
        exact le_mul_of_one_le_left hpos (by linarith only [hcr])
      · change vecEuclideanNorm (β.center - β.center) ≤ A * β.radius
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact mul_nonneg (by linarith only [hcr]) hpos
  have hFL : ballsOfList L = F := by
    rw [hF, hLdef, ballsOfList, image_image]
  have hA1 : 1 ≤ A := by linarith only [hcr]
  have hAmax : A ≤ 2 * cRad d * cAttach d := by
    have h2 : 2 ≤ cRad d := by
      unfold cRad
      linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
    have hAtt : 2 ≤ cAttach d := h2.trans ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
      (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
    have h := mul_le_mul_of_nonneg_left hAtt (show 0 ≤ 2 * cRad d by linarith only [hcr])
    linarith only [h, hAdef]
  have hmeet : meetingRadius F univ ≤ ENNReal.ofReal (ε / 25) := by
    unfold meetingRadius
    refine iSup₂_le fun b hb => iSup_le fun _ => ?_
    obtain ⟨β, hβ, rfl⟩ := hb
    refine ENNReal.ofReal_le_ofReal ?_
    change 4 * cRad d * β.radius ≤ ε / 25
    linarith only [hrad β hβ]
  have hnear (x : Vec d) : quotientDistBalls F x y ≤ vecEuclideanNorm (x - y) := by
    apply (quotientDistBalls_le_paidLength F (P := [x, y]) ⟨rfl, rfl⟩).trans
    simp only [paidLength, pathSteps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [vecEuclideanNorm_sub_comm y x]
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · exact le_rfl
  have hfar (x : Vec d) (hx : 7 / 10 * ε ≤ vecEuclideanNorm (x - y)) :
      ε / 2 ≤ quotientDistBalls F x y := by
    apply le_quotientDistBalls F
    intro P hP
    have hm : (10 : ℝ≥0∞) * meetingRadius (ballsOfList L) univ ≤
        ENNReal.ofReal (vecEuclideanNorm (x - y)) := by
      rw [hFL]
      refine (mul_le_mul' le_rfl hmeet).trans ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hx, hε0])
    have h := (hN S hNS n H hH A hA1 hAmax L hL univ x y P hP
      (fun _ _ => mem_univ _)).1 hm
    rw [hFL] at h
    linarith only [h, hx, hε0]
  have hab : ε / 4 < ε / 2 := by linarith only [hε0]
  have hlip : EucLip (4 / ε) (cellRamp H y ε) := by
    have h := ramp_quotientDist_eucLip F y hab
    have e : (ε / 2 - ε / 4)⁻¹ = 4 / ε := by
      rw [show ε / 2 - ε / 4 = ε / 4 by ring, inv_div]
    rw [e] at h
    exact h
  have hrange (x : Vec d) : 0 ≤ cellRamp H y ε x ∧ cellRamp H y ε x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hone (x : Vec d) (hx : x ∈ eBall y (ε / 4)) : cellRamp H y ε x = 1 := by
    change vecEuclideanNorm (x - y) < ε / 4 at hx
    have hq : quotientDistBalls F x y ≤ ε / 4 := (hnear x).trans hx.le
    have h1 : 1 ≤ (ε / 2 - quotientDistBalls F x y) / (ε / 2 - ε / 4) := by
      rw [le_div_iff₀ (sub_pos.mpr hab)]
      linarith only [hq]
    change max 0 (min 1 ((ε / 2 - quotientDistBalls F x y) / (ε / 2 - ε / 4))) = 1
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hsupp : tsupport (cellRamp H y ε) ⊆ eBall y ε := by
    have hclosed : IsClosed (closedEBall y (7 / 10 * ε)) :=
      isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const
    refine (closure_minimal ?_ hclosed).trans ?_
    · intro x hx
      change vecEuclideanNorm (x - y) ≤ 7 / 10 * ε
      by_contra hc
      refine hx ?_
      have hq := hfar x (le_of_lt (lt_of_not_ge hc))
      have h0 : (ε / 2 - quotientDistBalls F x y) / (ε / 2 - ε / 4) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (sub_pos.mpr hab).le
      change max 0 (min 1 ((ε / 2 - quotientDistBalls F x y) / (ε / 2 - ε / 4))) = 0
      exact max_eq_left ((min_le_right _ _).trans h0)
    · intro x hx
      change vecEuclideanNorm (x - y) ≤ 7 / 10 * ε at hx
      change vecEuclideanNorm (x - y) < ε
      linarith only [hx, hε0]
  have hgrad (x : Vec d) :
      vecEuclideanNorm (classicalGradient (cellRamp H y ε) x) ≤ 4 / ε := by
    have h4 : 0 ≤ 4 / ε := div_nonneg (by norm_num) hε0.le
    by_cases hdif : DifferentiableAt ℝ (cellRamp H y ε) x
    · exact hlip.vecEuclideanNorm_classicalGradient_le h4 hdif
    · have hg : classicalGradient (cellRamp H y ε) x = 0 := by
        funext i
        rw [classicalGradient_apply, fderiv_zero_of_not_differentiableAt hdif]
        rfl
      rw [hg, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact h4
  refine ⟨hlip, hrange, hone, hsupp, hgrad, fun β hβ x hx => ?_⟩
  have hB : (β.center, 4 * cRad d * β.radius) ∈ F := ⟨β, hβ, rfl⟩
  have hopen : IsOpen (eBall β.center (4 * (cRad d * β.radius))) :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hin (z : Vec d) (hz : z ∈ eBall β.center (4 * (cRad d * β.radius))) :
      z ∈ closedEBall β.center (4 * cRad d * β.radius) := by
    change vecEuclideanNorm (z - β.center) ≤ 4 * cRad d * β.radius
    rw [mul_assoc]
    exact le_of_lt hz
  have hconst : cellRamp H y ε =ᶠ[𝓝 x] fun _ => cellRamp H y ε x := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    have h₁ := quotientDistBalls_le_prefix F z x y
    have h₂ := quotientDistBalls_le_prefix F x z y
    rw [ite_eq_left ⟨_, hB, hin z hz, hin x hx⟩, zero_add] at h₁
    rw [ite_eq_left ⟨_, hB, hin x hx, hin z hz⟩, zero_add] at h₂
    change ramp _ _ (quotientDistBalls F z y) = ramp _ _ (quotientDistBalls F x y)
    rw [le_antisymm h₁ h₂]
  funext i
  rw [classicalGradient_apply, hconst.fderiv_eq, fderiv_const_apply]
  rfl

end IsotropicDrift.UpdateCells

end
