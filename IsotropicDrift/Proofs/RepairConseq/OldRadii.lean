/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents

/-! # Old label radii and the candidate cutoffs -/

public section

open PDE Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem old_radius_le_scaled_floor {K : DimensionalConstants d} {a : ℝ}
    (S : ScaleParameters K a) (hm : 40 ≤ S.mBase) {n : ℕ} (hn : 8 ≤ n)
    (hC : ∀ j, (3 : ℝ) ^ (10 : ℝ) ≤ S.r j ^ (0.05 * K.tau a)) :
    S.r (n - 1) ^ (-(2.25 * K.tau a)) * S.r n ≤
      S.r n ^ (-(0.25 * K.tau a)) * (S.r n ^ (2.1 * K.tau a) * S.r (n + 1 - 9)) := by
  let τ := K.tau a
  let r := S.r n
  let R := S.r (n - 1)
  have ht := K.tau_pos S.one_lt_alpha
  have ht' := K.tau_bounds (α := a) |>.1
  have hr := hierarchy_radius_pos S n
  have hR := hierarchy_radius_pos S (n - 1)
  have hR₁ := hierarchy_radius_one_le S (n - 1)
  have hn' : n - 1 + 1 = n := by omega
  have h3 : (3 : ℝ) ≤ R ^ (0.05 * τ) := (by norm_num : (3 : ℝ) ≤ 3 ^ (10 : ℝ)).trans (hC _)
  have hback : r ≤ R ^ (1.02 : ℝ) := by
    change S.r n ≤ _
    rw [← hn', repair_radius_next]
    calc
      _ ≤ (3 * R ^ (τ / 2)) * R :=
        mul_le_mul_of_nonneg_right (repair_entrance_ratio S hm (n - 1)).2 hR.le
      _ ≤ (R ^ (0.05 * τ) * R ^ (τ / 2)) * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hR.le _)) hR.le
      _ ≤ _ := by
        rw [← Real.rpow_add hR, ← Real.rpow_add_one hR.ne']
        exact Real.rpow_le_rpow_of_exponent_le hR₁ (by dsimp only [τ]; linarith only [ht'])
  have hprev : R ^ (-(2.25 * τ)) ≤ r ^ (-(2.20 * τ)) := by
    calc
      _ ≤ R ^ ((1.02 : ℝ) * -(2.20 * τ)) :=
        Real.rpow_le_rpow_of_exponent_le hR₁ (by dsimp only [τ]; linarith only [ht])
      _ ≤ _ := by
        rw [Real.rpow_mul hR.le]
        exact Real.rpow_le_rpow_of_nonpos hr hback (by dsimp only [τ]; linarith only [ht])
  have hfloor : r ^ (1 - 1.95 * τ) ≤ r ^ (2.1 * τ) * S.r (n + 1 - 9) := by
    have hc : 1 ≤ (3 : ℝ) ^ (-10 : ℝ) * r ^ (0.05 * τ) := by
      calc
        1 = (3 : ℝ) ^ (-10 : ℝ) * 3 ^ (10 : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (hC n) (by positivity)
    calc
      _ ≤ ((3 : ℝ) ^ (-10 : ℝ) * r ^ (0.05 * τ)) * r ^ (1 - 1.95 * τ) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hr.le _) hc
      _ = r ^ (2.1 * τ) * ((3 : ℝ) ^ (-10 : ℝ) * r ^ (1 - 4 * τ)) := by
        have he : r ^ (0.05 * τ) * r ^ (1 - 1.95 * τ) =
            r ^ (2.1 * τ) * r ^ (1 - 4 * τ) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
        calc
          _ = 3 ^ (-10 : ℝ) * (r ^ (0.05 * τ) * r ^ (1 - 1.95 * τ)) := mul_assoc _ _ _
          _ = _ := by rw [he]; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (repair_entrance_eight S hm n hn).1 (Real.rpow_nonneg hr.le _)
  change R ^ (-(2.25 * τ)) * r ≤ r ^ (-(0.25 * τ)) * _
  calc
    _ ≤ r ^ (-(2.20 * τ)) * r := mul_le_mul_of_nonneg_right hprev hr.le
    _ = r ^ (-(0.25 * τ)) * r ^ (1 - 1.95 * τ) := by
      rw [← Real.rpow_add_one hr.ne', ← Real.rpow_add hr]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (Real.rpow_nonneg hr.le _)

private theorem quotient_le_euclidean (F : Set (Vec d × ℝ)) (x y : Vec d) :
    quotientDistBalls F x y ≤ vecEuclideanNorm (x - y) := by
  classical
  apply (quotientDistBalls_le_paidLength F (P := [x, y]) ⟨rfl, rfl⟩).trans
  rw [paidLength_cons_cons, vecEuclideanNorm_sub_comm y x]
  change (if ∃ B ∈ F, x ∈ closedEBall B.1 B.2 ∧ y ∈ closedEBall B.1 B.2
    then 0 else vecEuclideanNorm (x - y)) + 0 ≤ _
  rw [add_zero]
  split_ifs
  · exact vecEuclideanNorm_nonneg _
  · exact le_rfl

private theorem phi_geometry (c : RepairCtx d) (n : ℕ) (b : CandBall d) (hb : 0 < b.radius)
    (hfar : ∀ x, 3.96 * (cRad d * b.radius) ≤ vecEuclideanNorm (x - b.center) →
      0.99 * vecEuclideanNorm (x - b.center) ≤ distN c.p (c.st n).labels x b.center) :
    (∀ x ∈ eBall b.center (3.5 * (cRad d * b.radius)), c.phi n b x = 1) ∧
      tsupport (c.phi n b) ⊆ closedEBall b.center (3.96 * (cRad d * b.radius)) := by
  let R := cRad d * b.radius
  have hR : 0 < R := mul_pos (by unfold cRad; positivity) hb
  constructor
  · intro x hx
    have hq : distN c.p (c.st n).labels x b.center ≤ vecEuclideanNorm (x - b.center) :=
      quotient_le_euclidean _ _ _
    change vecEuclideanNorm (x - b.center) < 3.5 * R at hx
    rw [RepairCtx.phi, min_eq_left]
    apply (le_div_iff₀ (show 0 < 0.42 * R by positivity)).mpr
    rw [one_mul]
    exact (show 0.42 * R ≤ 3.92 * R - distN c.p (c.st n).labels x b.center by
      linarith only [hx, hq]).trans (le_max_left _ _)
  · apply closure_minimal _ (isClosed_le
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const)
    intro x hx
    change vecEuclideanNorm (x - b.center) ≤ 3.96 * R
    by_contra! h
    have hq := hfar x h.le
    have hz : 3.92 * R - distN c.p (c.st n).labels x b.center ≤ 0 := by
      linarith only [h, hq, hR]
    exact hx (by rw [RepairCtx.phi, max_eq_right hz, zero_div, min_eq_right (by norm_num)])

/-- **(d), old radii and cutoffs** (Section 13): every `β ∈ ℋ_n` has
`r̂_β ≤ r_{n-1}^{-2.25τ} r ≤ r^{-.25τ} r̃_α` for every candidate `α`.
The candidate cutoff equals one on `B_{3.5 r̂_α}` and has support in `B̄_{3.96 r̂_α}`. -/
theorem old_radii :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      (∀ β ∈ (c.st n).labels, ∀ α ∈ c.candidates (c.activeAfter n) n,
        cRad d * β.radius ≤ p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n ∧
        p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n ≤
          p.S.r n ^ (-(0.25 * p.K.tau p.α)) * α.radius) ∧
      (∀ α ∈ c.candidates (c.activeAfter n) n,
        (∀ x ∈ eBall α.center (3.5 * (cRad d * α.radius)), c.phi n α x = 1) ∧
        tsupport (c.phi n α) ⊆ closedEBall α.center (3.96 * (cRad d * α.radius))) := by
  have hsep {K : DimensionalConstants d} {a : ℝ} (ha : 1 < a) (had : a ≤ d / 2)
      (hSep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
      ∃ M : ℕ, ∀ S : ScaleParameters K a, M ≤ S.mBase → ∀ (E : ExtraConstants d) (η Lam : ℝ),
      let p : ConstructionParams d := ⟨K, E, a, S, η, Lam⟩
      ∀ (c : RepairCtx d), c.p = p → ∀ n : ℕ, 8 ≤ n →
      IsAdmissibleHierarchy S n (c.st n).labels →
      ∀ b : CandBall d, S.r n ^ (2.1 * K.tau a) * S.r (n + 1 - 9) ≤ b.radius →
      (∀ β ∈ (c.st n).labels, cRad d * β.radius ≤ S.r (n - 1) ^ (-(2.25 * K.tau a)) * S.r n ∧
        S.r (n - 1) ^ (-(2.25 * K.tau a)) * S.r n ≤ S.r n ^ (-(0.25 * K.tau a)) * b.radius) ∧
      (∀ x ∈ eBall b.center (3.5 * (cRad d * b.radius)), c.phi n b x = 1) ∧
        tsupport (c.phi n b) ⊆ closedEBall b.center (3.96 * (cRad d * b.radius)) := by
    have hd := repair_dim_ge_three ha had
    have ht := K.tau_pos ha
    obtain ⟨A, hA⟩ := quotient_paid_threshold hd ha hSep
    obtain ⟨B, hB⟩ := ScaleParameters.eventually_const_le_r_rpow K ha (3 ^ (10 : ℝ))
      (show 0 < 0.05 * K.tau a by positivity)
    obtain ⟨C, hC⟩ := ScaleParameters.eventually_const_le_r_rpow K ha 4000
      (show 0 < 0.25 * K.tau a by positivity)
    refine ⟨max 40 (max A (max B C)), ?_⟩
    intro S hS E η Lam p c hc n hn hH b hlo
    obtain ⟨hm, hA', hB', hC'⟩ := by simpa only [max_le_iff] using hS
    let r := S.r n
    let τ := K.tau a
    have hr := hierarchy_radius_pos S n
    have hb : 0 < b.radius := (mul_pos (Real.rpow_pos_of_pos hr _)
      (hierarchy_radius_pos S _)).trans_le hlo
    have hrad (β : Label d) (hβ : β ∈ (c.st n).labels) :
        cRad d * β.radius ≤ S.r (n - 1) ^ (-(2.25 * τ)) * r ∧
        S.r (n - 1) ^ (-(2.25 * τ)) * r ≤ r ^ (-(0.25 * τ)) * b.radius := by
      obtain ⟨_, h9, hgen⟩ := hH.1.1 β hβ
      exact ⟨(hH.2.2.1 β hβ).2.trans (oldRadius_mono S (by omega) hgen),
        (old_radius_le_scaled_floor S hm hn (hB S hB')).trans
          (mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hr.le _))⟩
    refine ⟨hrad, phi_geometry c n b hb (fun x hx => ?_)⟩
    let H := (c.st n).labels
    let D := 4 * cRad d
    let L := (fun β : Label d => (⟨β, β.center, D * β.radius⟩ : LBall d)) '' H
    have hRad : (2 : ℝ) ≤ cRad d := by
      unfold cRad
      have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
      linarith only [hp]
    have hD : 1 ≤ D := by dsimp only [D]; linarith only [hRad]
    have hAtt : (2 : ℝ) ≤ cAttach d := hRad.trans
      ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
    have hDA : D ≤ 2 * cRad d * cAttach d := by
      calc
        _ = (2 * cRad d) * 2 := by dsimp only [D]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hAtt (by positivity)
    have hL : IsRescaledList H D L := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨β, _, rfl⟩ _ ⟨β', _, rfl⟩ he
        change β = β' at he
        rw [he]
      · rintro _ ⟨β, hβ, rfl⟩
        refine ⟨hβ, le_mul_of_one_le_left (hH.1.1 β hβ).1.le hD, le_rfl, ?_⟩
        change vecEuclideanNorm (β.center - β.center) ≤ D * β.radius
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact mul_nonneg (zero_le_one.trans hD) (hH.1.1 β hβ).1.le
    have he : ballsOfList L = ((fun β : Label d => (β.center, D * β.radius)) '' H) := by
      rw [ballsOfList, Set.image_image]
    have hmR : meetingRadius (ballsOfList L) univ ≤ ENNReal.ofReal (4 * (r ^ (-(0.25 * τ)) * b.radius)) := by
      unfold meetingRadius
      refine iSup_le fun z => iSup_le fun hz => iSup_le fun _ => ?_
      rw [he] at hz
      obtain ⟨β, hβ, rfl⟩ := hz
      apply ENNReal.ofReal_le_ofReal
      change (4 * cRad d) * β.radius ≤ _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hrad β hβ).1.trans (hrad β hβ).2) (by norm_num)
    have hsmall : 4000 * r ^ (-(0.25 * τ)) ≤ 1 := by
      calc
        _ ≤ r ^ (0.25 * τ) * r ^ (-(0.25 * τ)) :=
          mul_le_mul_of_nonneg_right (hC S hC' n) (Real.rpow_nonneg hr.le _)
        _ = _ := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
    have hbudget : 1000 * meetingRadius (ballsOfList L) univ ≤
        ENNReal.ofReal (vecEuclideanNorm (x - b.center)) := by
      have hm : (1000 : ℝ≥0∞) * meetingRadius (ballsOfList L) univ ≤
        1000 * ENNReal.ofReal (4 * (r ^ (-(0.25 * τ)) * b.radius)) := by gcongr
      refine hm.trans ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (4000 * r ^ (-(0.25 * τ))) * b.radius := by ring
        _ ≤ 1 * b.radius := mul_le_mul_of_nonneg_right hsmall hb.le
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right hRad hb.le
          linarith only [h, hx, hb]
    have hEq : distN c.p H x b.center = quotientDistBalls (ballsOfList L) x b.center := by
      rw [distN, quotientDist, he]
    rw [hEq]
    apply le_quotientDistBalls _
    intro P hP
    exact (hA S hA' n H hH D hD hDA L hL univ x b.center P hP
      (fun _ _ => mem_univ _)).2 hbudget
  have hlocal : ForParameters fun (p : ConstructionParams d) =>
      ∀ (c : RepairCtx d), c.p = p → ∀ n : ℕ, 8 ≤ n →
      IsAdmissibleHierarchy p.S n (c.st n).labels →
      ∀ b : CandBall d, p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9) ≤ b.radius →
      (∀ β ∈ (c.st n).labels, cRad d * β.radius ≤ p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n ∧
        p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n ≤
          p.S.r n ^ (-(0.25 * p.K.tau p.α)) * b.radius) ∧
      (∀ x ∈ eBall b.center (3.5 * (cRad d * b.radius)), c.phi n b x = 1) ∧
        tsupport (c.phi n b) ⊆ closedEBall b.center (3.96 * (cRad d * b.radius)) := by
    unfold ForParameters EventuallyDim EventuallyScales
    refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
    filter_upwards [eventually_ge_atTop (90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d))]
      with rSep hrSep
    iterate 5
      apply Eventually.of_forall
      intro
    intro K _ _ hK _ _ E _ _ _ a ha had
    obtain ⟨M, hM⟩ := hsep ha had (hK ▸ hrSep)
    filter_upwards [eventually_ge_atTop M] with m hm
    exact Eventually.of_forall fun η S hS Lam _ _ => hM S (hS ▸ hm) E η Lam
  refine forParameters_imp₂ repair_sizes hlocal ?_
  intro p hsize hlocal c hc n hn hH hcount
  have h := (hsize c hc n hn hH hcount).2.1
  exact ⟨fun β hβ b hb => (hlocal c hc n hn hH b (h b hb).1).1 β hβ,
    fun b hb => (hlocal c hc n hn hH b (h b hb).1).2⟩


end IsotropicDrift.Construction
