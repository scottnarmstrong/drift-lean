/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.RunObligations.InstallNeighborhood
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# The installation cutoffs vanish near the boundary of the repair balls (Section 13)

An admitted group has repair radius at least `r_n`, while the old balls collapsed by `dist_n`
have radii at most `r_n / 4000`. So `dist_n(x, x_γ) ≥ .99 |x - x_γ|` far from the center, and
`ζ_γ(x) = 0` for `|x - x_γ| > 1.49 R_rep`. This is the support clause of consequence (f), the part
needed for the continuity of `g_all`.
-/

public section

open PDE Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem stage_exponent_le_succ {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (n : ℕ) : S.m n ≤ S.m (n + 1) := by
  have ht := K.tau_pos S.one_lt_alpha
  show S.mShifted (n + 2) ≤ ⌈(1 + K.tau α / 2) * (S.mShifted (n + 2) : ℝ)⌉₊
  have h : (S.mShifted (n + 2) : ℝ) ≤ (1 + K.tau α / 2) * (S.mShifted (n + 2) : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) (S.mShifted (n + 2))
    nlinarith only [ht, this]
  exact_mod_cast h.trans (Nat.le_ceil _)

private theorem stage_radius_le_install_radius (c : RepairCtx d) (n : ℕ) (hd : 0 < d)
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) : c.p.S.r n ≤ γ.radius := by
  have h := c.install_radius_lower n hd hγ
  have hr := hierarchy_radius_pos c.p.S n
  have hmono : c.p.S.r n ≤ c.p.S.r (n + 1) :=
    pow_le_pow_right₀ (by norm_num) (stage_exponent_le_succ c.p.S n)
  have hL1 : 1 ≤ c.p.S.bigL n := by
    rw [ScaleParameters.bigL, le_div_iff₀ hr, one_mul]
    exact hmono
  have hL : 0 < c.p.S.bigL n := zero_lt_one.trans_le hL1
  have heq : c.p.S.r (n + 1) = c.p.S.bigL n * c.p.S.r n := by
    rw [ScaleParameters.bigL, div_mul_cancel₀ _ hr.ne']
  have hpow : 1 ≤ c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.bigL n := by
    rw [← Real.rpow_add_one hL.ne']
    exact Real.one_le_rpow hL1 (by norm_num)
  have h1 : c.p.S.r n ≤ c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) := by
    rw [heq, ← mul_assoc]
    exact le_mul_of_one_le_left hr.le hpow
  linarith only [h, h1, hr]

private theorem zeta_eq_zero_of_far {K : DimensionalConstants d} {a : ℝ} (ha : 1 < a)
    (had : a ≤ d / 2)
    (hSep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ M : ℕ, ∀ S : ScaleParameters K a, M ≤ S.mBase → ∀ (E : ExtraConstants d) (η Lam : ℝ),
      ∀ (c : RepairCtx d), c.p = ⟨K, E, a, S, η, Lam⟩ → ∀ n : ℕ, 8 ≤ n →
      IsAdmissibleHierarchy S n (c.st n).labels →
      ∀ γ ∈ c.admitted n, ∀ x, 1.49 * γ.radius < vecEuclideanNorm (x - γ.center) →
        c.zeta n γ x = 0 := by
  have hd := repair_dim_ge_three ha had
  have ht := K.tau_pos ha
  obtain ⟨A, hA⟩ := quotient_paid_threshold hd ha hSep
  obtain ⟨B, hB⟩ := ScaleParameters.eventually_const_le_r_rpow K ha 4000
    (show 0 < 2.25 * K.tau a by positivity)
  refine ⟨max A B, ?_⟩
  intro S hS E η Lam c hc n hn hH γ hγ x hx
  obtain ⟨hA', hB'⟩ := max_le_iff.mp hS
  have hrn := hierarchy_radius_pos S n
  have hrp := hierarchy_radius_pos S (n - 1)
  have hR : S.r n ≤ γ.radius := by
    have h := stage_radius_le_install_radius c n (by omega) hγ
    rw [hc] at h
    exact h
  have hRpos : 0 < γ.radius := hrn.trans_le hR
  have hsmall : 4000 * (S.r (n - 1) ^ (-(2.25 * K.tau a)) * S.r n) ≤ S.r n := by
    have h := mul_le_mul_of_nonneg_right (hB S hB' (n - 1))
      (Real.rpow_nonneg hrp.le (-(2.25 * K.tau a)))
    rw [← Real.rpow_add hrp, add_neg_cancel, Real.rpow_zero] at h
    have h' := mul_le_mul_of_nonneg_right h hrn.le
    rwa [one_mul, mul_assoc] at h'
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
  have hmR : meetingRadius (ballsOfList L) univ ≤ ENNReal.ofReal (γ.radius / 1000) := by
    unfold meetingRadius
    refine iSup_le fun z => iSup_le fun hz => iSup_le fun _ => ?_
    rw [he] at hz
    obtain ⟨β, hβ, rfl⟩ := hz
    apply ENNReal.ofReal_le_ofReal
    change (4 * cRad d) * β.radius ≤ _
    obtain ⟨_, _, hgen⟩ := hH.1.1 β hβ
    have hrad : cRad d * β.radius ≤ S.r (n - 1) ^ (-(2.25 * K.tau a)) * S.r n :=
      (hH.2.2.1 β hβ).2.trans (oldRadius_mono S (by omega) hgen)
    rw [mul_assoc]
    linarith only [hrad, hsmall, hR]
  have hbudget : 1000 * meetingRadius (ballsOfList L) univ ≤
      ENNReal.ofReal (vecEuclideanNorm (x - γ.center)) := by
    have hm : (1000 : ℝ≥0∞) * meetingRadius (ballsOfList L) univ ≤
        1000 * ENNReal.ofReal (γ.radius / 1000) := by gcongr
    refine hm.trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hx, hRpos]
  have hfar : 0.99 * vecEuclideanNorm (x - γ.center) ≤ distN c.p H x γ.center := by
    have hEq : distN c.p H x γ.center = quotientDistBalls (ballsOfList L) x γ.center := by
      rw [distN, quotientDist, he]
    rw [hEq]
    apply le_quotientDistBalls _
    intro P hP
    exact (hA S hA' n H hH D hD hDA L hL univ x γ.center P hP
      (fun _ _ => mem_univ _)).2 hbudget
  have hz : 1.47 * γ.radius - distN c.p H x γ.center ≤ 0 := by
    linarith only [hfar, hx, hRpos]
  rw [RepairCtx.zeta, max_eq_right hz, zero_div, min_eq_right zero_le_one]

/-- **Consequence (f), support** (Section 13): the cutoff `ζ_γ` of every admitted group
vanishes outside the ball of radius `1.49 R_rep` about its center. -/
theorem forParameters_zeta_eq_zero_of_far :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
      ∀ γ ∈ c.admitted n, ∀ x, 1.49 * γ.radius < vecEuclideanNorm (x - γ.center) →
        c.zeta n γ x = 0 := by
  unfold ForParameters EventuallyDim EventuallyScales
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop (90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d))]
    with rSep hrSep
  iterate 5
    apply Eventually.of_forall
    intro
  intro K _ _ hK _ _ E _ _ _ a ha had
  obtain ⟨M, hM⟩ := zeta_eq_zero_of_far ha had (hK ▸ hrSep)
  filter_upwards [eventually_ge_atTop M] with m hm
  exact Eventually.of_forall fun η S hS Lam _ _ => hM S (hS ▸ hm) E η Lam

end IsotropicDrift.Construction

end
