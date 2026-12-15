/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.RepairConseq.Isolation
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Geometry and scales of a group for the profile of the primitive

The candidates of an admitted group lie in its repair ball and are isolated
(Section 13), and the number of dyadic shells and candidates is `O(log r)`.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem installProfile_radius_of_incl (hd : 0 < d) {y z : Vec d} {a R : ℝ}
    (h : eBall y a ⊆ closedEBall z R) {t : ℝ} (ht : 0 ≤ t) (hta : t < a) :
    t ≤ R := by
  let i : Fin d := ⟨0, hd⟩
  have he : vecEuclideanNorm (basisVec i) = 1 := by
    have hsq : vecEuclideanNorm (basisVec i) ^ 2 = 1 := by
      rw [vecEuclideanNorm_sq]
      simp [vecNormSq, vecDot, basisVec_apply]
    exact (pow_eq_one_iff_of_nonneg (vecEuclideanNorm_nonneg _) two_ne_zero).mp hsq
  have hn (s : ℝ) : vecEuclideanNorm (s • basisVec i) = |s| := by
    rw [vecEuclideanNorm_smul, he, mul_one]
  have hmem (s : ℝ) (hs : |s| = t) : vecEuclideanNorm (y + s • basisVec i - z) ≤ R := by
    refine h (show vecEuclideanNorm (y + s • basisVec i - y) < a from ?_)
    rw [add_sub_cancel_left, hn, hs]
    exact hta
  have h1 := hmem t (abs_of_nonneg ht)
  have h2 := hmem (-t) (by rw [abs_neg, abs_of_nonneg ht])
  have h3 := vecEuclideanNorm_add_le (y + t • basisVec i - z)
    (z - (y + (-t) • basisVec i))
  rw [sub_add_sub_cancel] at h3
  have e : y + t • basisVec i - (y + (-t) • basisVec i) = (2 * t) • basisVec i := by
    rw [neg_smul, two_mul, add_smul]
    abel
  rw [e, hn, abs_of_nonneg (by linarith only [ht]),
    vecEuclideanNorm_sub_comm z] at h3
  linarith only [h1, h2, h3]

/-- The geometry of an admitted group inside its repair ball (Section 13). -/
theorem installProfile_group_inclusions :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      ∀ γ ∈ c.admitted n, γ.ancestry.Nonempty ∧
        (∀ α ∈ γ.ancestry, 20 * α.radius ≤ γ.radius ∧
          vecEuclideanNorm (α.center - γ.center) ≤ γ.radius) ∧
        ∀ α ∈ γ.ancestry, ∀ β ∈ γ.ancestry, α ≠ β →
          6 * (α.radius + β.radius) ≤ vecEuclideanNorm (α.center - β.center) := by
  have hdim : ForParameters fun p : ConstructionParams d => 3 ≤ d := by
    apply forParameters_of_baseThreshold
    intro K E α hα hαd
    exact ⟨0, fun _ _ _ _ _ _ => repair_dim_ge_three hα hαd⟩
  refine forParameters_imp₂ (forParameters_imp₂ admission_mergeInputs repair_sizes
      (fun p h₁ h₂ => show _ from And.intro h₁ h₂))
    (forParameters_imp₂ repair_isolation hdim
      (fun p h₁ h₂ => show _ from And.intro h₁ h₂)) ?_
  intro p ⟨hinputs, hsizes⟩ ⟨hiso, hd⟩ c hc n hn hH h5 γ hγ
  obtain ⟨_, _, _, hin⟩ := hinputs c hc n hn hH h5
  obtain ⟨_, hsizeCand, _⟩ := hsizes c hc n hn hH h5
  obtain ⟨_, hcsep, _, _, hincl, _⟩ := hiso c hc n hn hH h5
  subst hc
  have hγg : γ ∈ c.groups (c.activeAfter n) n := hγ.2.1
  have hr (m : ℕ) : 0 < c.p.S.r m := hierarchy_radius_pos c.p.S m
  have hcand (α : CandBall d) (hα : α ∈ γ.ancestry) :
      α ∈ c.candidates (c.activeAfter n) n := (c.group_ancestor hin hγg hα).1
  have hαpos (α : CandBall d) (hα : α ∈ γ.ancestry) : 0 < α.radius :=
    (mul_pos (Real.rpow_pos_of_pos (hr n) _) (hr _)).trans_le
      (hsizeCand α (hcand α hα)).1
  have hne : γ.ancestry.Nonempty := by
    have h : IsMergeInput _ (c.groups (c.activeAfter n) n) :=
      (mergeRoundsFn_input (W := c.p.capW0 n) (show (1 : ℝ) ≤ 4 by norm_num) hin _).1
    exact (h.1 γ hγg).2.2.2
  refine ⟨hne, fun α hα => ?_, fun α hα β hβ hne' => ?_⟩
  · have h := hincl γ hγg α hα
    have hC : (100 : ℝ) ≤ cRad d := by
      unfold cRad
      have h12 : (12 : ℝ) ^ 3 ≤ 12 ^ d := pow_le_pow_right₀ (by norm_num) hd
      linarith only [h12]
    have hρ := hαpos α hα
    have hCρ : 100 * α.radius ≤ cRad d * α.radius := mul_le_mul_of_nonneg_right hC hρ.le
    have hsub : eBall α.center (4 * (cRad d * α.radius)) ⊆
        closedEBall γ.center γ.radius := h.1.trans h.2.1
    refine ⟨installProfile_radius_of_incl (by omega) hsub (by linarith only [hρ])
      (by linarith only [hCρ, hρ]), ?_⟩
    refine h.2.1 (show vecEuclideanNorm (α.center - α.center) ≤ _ from ?_)
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    have hL : 0 ≤ c.p.S.bigL n := by
      unfold ScaleParameters.bigL
      exact div_nonneg (hr _).le (hr _).le
    exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hL _)) (hr _).le
  · have h := hcsep α (hcand α hα) β (hcand β hβ) hne'
    refine le_trans (mul_le_mul_of_nonneg_right (repair_sep_ge_six c.p.K) ?_) h.le
    exact add_nonneg (hαpos α hα).le (hαpos β hβ).le

/-- The scale comparisons of the profile (Section 13): `r` is large,
`r^{-.2τ}` is small, and the number of dyadic shells between `ℓ₀ = 1000 r^{-.2τ} r̃_α` and
`8R`, plus the number of candidates, is at most `C log r`. -/
theorem installProfile_shell_count :
    ForParametersC fun C (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      ∀ γ ∈ c.admitted n, 1 ≤ Real.log (p.S.r n) ∧
        1000000 * p.S.r n ^ (-(0.2 * p.K.tau p.α)) ≤ 1 ∧
        ∀ α ∈ γ.ancestry,
          Real.log (8 * γ.radius /
              (1000 * (p.S.r n ^ (-(0.2 * p.K.tau p.α)) * α.radius))) + 1 +
            γ.ancestry.ncard ≤ C * Real.log (p.S.r n) := by
  obtain ⟨CW, hcaps⟩ := merge_caps (d := d)
  refine ⟨3 + CW, ?_⟩
  have hscales : ForParameters fun (p : ConstructionParams d) => 40 ≤ p.S.mBase ∧
      ∀ n : ℕ, (2000 : ℝ) ≤ p.S.r n ∧
        (1000000 : ℝ) ≤ p.S.r n ^ (0.2 * p.K.tau p.α) := by
    apply forParameters_of_baseThreshold
    intro K E α hα hαd
    have ht := K.tau_pos hα
    obtain ⟨A, hA⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 2000
      (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨B, hB⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 1000000
      (show 0 < 0.2 * K.tau α by positivity)
    refine ⟨max 40 (max A B), fun S hS _ _ _ _ => ?_⟩
    obtain ⟨h40, hA', hB'⟩ := by simpa only [max_le_iff] using hS
    refine ⟨h40, fun n => ⟨?_, hB S hB' n⟩⟩
    have h := hA S hA' n
    rwa [Real.rpow_one] at h
  refine forParameters_imp₂ (forParameters_imp₂ admission_mergeInputs repair_sizes
      (fun p h₁ h₂ => show _ from And.intro h₁ h₂))
    (forParameters_imp₂ (forParameters_imp₂ repair_isolation hcaps
        (fun p h₁ h₂ => show _ from And.intro h₁ h₂)) hscales
      (fun p h₁ h₂ => show _ from And.intro h₁ h₂)) ?_
  intro p ⟨hinputs, hsizes⟩ ⟨⟨hiso, hcap⟩, hm, hs⟩ c hc n hn hH h5 γ hγ
  obtain ⟨_, _, _, hin⟩ := hinputs c hc n hn hH h5
  obtain ⟨_, hsizeCand, hsizeGroup⟩ := hsizes c hc n hn hH h5
  obtain ⟨_, _, _, _, _, hcount⟩ := hiso c hc n hn hH h5
  subst hc
  have hγg : γ ∈ c.groups (c.activeAfter n) n := hγ.2.1
  have hrp (m : ℕ) : 0 < c.p.S.r m := hierarchy_radius_pos c.p.S m
  let r := c.p.S.r n
  let τ := c.p.K.tau c.p.α
  have hr : 0 < r := hrp n
  have hr1 : 1 ≤ r := hierarchy_radius_one_le c.p.S n
  have hτ : 0 < τ := c.p.K.tau_pos c.p.S.one_lt_alpha
  have hτ' : τ ≤ 1 / 128 := c.p.K.tau_bounds (α := c.p.α) |>.1
  have h2000 : 2000 ≤ r := (hs n).1
  have hlog : 1 ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le hr]
    have h := Real.exp_one_lt_three
    linarith only [h, h2000]
  refine ⟨hlog, ?_, fun α hα => ?_⟩
  · have h : (1000000 : ℝ) ≤ r ^ (0.2 * τ) := (hs n).2
    have h' := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le (-(0.2 * τ)))
    rwa [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero] at h'
  have hcand : α ∈ c.candidates (c.activeAfter n) n := (c.group_ancestor hin hγg hα).1
  have hαlo := (hsizeCand α hcand).1
  have hαpos : 0 < α.radius :=
    (mul_pos (Real.rpow_pos_of_pos hr _) (hrp _)).trans_le hαlo
  have hR : 0 < γ.radius :=
    (Real.rpow_pos_of_pos hr _).trans_le
      ((hsizeGroup γ hγg).1.trans (hsizeGroup γ hγg).2.1)
  -- the ratio `8 R / ℓ₀`
  have hT : c.p.S.r (n + 1) ≤ 3 * r ^ (τ / 2) * r := by
    rw [repair_radius_next]
    exact mul_le_mul_of_nonneg_right (repair_entrance_ratio c.p.S hm n).2 hr.le
  have hRup : γ.radius ≤ 3 * r ^ (1 + 0.38 * τ) := by
    refine (hsizeGroup γ hγg).2.2.trans ?_
    refine (mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg hr.le _)).trans (le_of_eq ?_)
    have e : r ^ (1 + 0.38 * τ) = r ^ (-(0.12 * τ)) * r ^ (τ / 2) * r := by
      rw [← Real.rpow_add hr, ← Real.rpow_add_one hr.ne']
      congr 1
      ring
    change r ^ (-(0.12 * τ)) * (3 * r ^ (τ / 2) * r) = _
    rw [e]
    ring
  have hlow : (3 : ℝ) ^ (-10 : ℝ) * r ^ (1 - 2.1 * τ) ≤
      r ^ (-(0.2 * τ)) * α.radius := by
    have h1 := (repair_entrance_eight c.p.S hm n hn).1
    have h2 : r ^ (-(0.2 * τ)) * (r ^ (2.1 * τ) * ((3 : ℝ) ^ (-10 : ℝ) * r ^ (1 - 4 * τ))) ≤
        r ^ (-(0.2 * τ)) * α.radius := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
      exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr.le _)).trans hαlo
    refine le_trans (le_of_eq ?_) h2
    have e : r ^ (1 - 2.1 * τ) =
        r ^ (-(0.2 * τ)) * (r ^ (2.1 * τ) * r ^ (1 - 4 * τ)) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring
    rw [e]
    ring
  have hℓpos : 0 < r ^ (-(0.2 * τ)) * α.radius :=
    mul_pos (Real.rpow_pos_of_pos hr _) hαpos
  have hratio : 8 * γ.radius / (1000 * (r ^ (-(0.2 * τ)) * α.radius)) ≤ r ^ 2 := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hℓpos)]
    have h3 : (3 : ℝ) ^ (-10 : ℝ) = 1 / 59049 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hpow : r ^ (1 + 0.38 * τ) ≤ r ^ (1 - 2.1 * τ) * r := by
      rw [← Real.rpow_add_one hr.ne']
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ, hτ'])
    have hX : 0 ≤ r ^ (1 - 2.1 * τ) := Real.rpow_nonneg hr.le _
    rw [h3] at hlow
    have h4 : 24 * (r ^ (1 - 2.1 * τ) * r) ≤
        r ^ 2 * (1000 * (1 / 59049 * r ^ (1 - 2.1 * τ))) := by
      have h5 : 24 ≤ r * (1000 / 59049) := by linarith only [h2000]
      have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hX hr.le)
      refine h6.trans (le_of_eq ?_)
      ring
    calc
      8 * γ.radius ≤ 24 * r ^ (1 + 0.38 * τ) := by linarith only [hRup]
      _ ≤ 24 * (r ^ (1 - 2.1 * τ) * r) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ _ := h4
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow (by norm_num))
        (sq_nonneg r)
  have hlogratio : Real.log (8 * γ.radius /
      (1000 * (r ^ (-(0.2 * τ)) * α.radius))) ≤ 2 * Real.log r := by
    have h := Real.log_le_log (div_pos (mul_pos (by norm_num) hR)
      (mul_pos (by norm_num) hℓpos)) hratio
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  -- the number of candidates
  have hncard : (γ.ancestry.ncard : ℝ) ≤ CW * Real.log r := by
    have hfin : γ.ancestry.Finite := finite_of_encard_le_coe (hcount γ hγg).2
    have h1 : γ.ancestry.ncard ≤ c.p.capW0 n := by
      have h := (hcount γ hγg).2
      rw [← hfin.cast_ncard_eq] at h
      exact_mod_cast h
    have h2 : c.p.capW0 n ≤ c.p.capW1 n := by
      unfold ConstructionParams.capW0 ConstructionParams.capW1
      apply Nat.mul_le_mul_right
      have hp : 0 < (3 : ℕ) ^ d := by positivity
      omega
    exact (show (γ.ancestry.ncard : ℝ) ≤ c.p.capW1 n by exact_mod_cast h1.trans h2).trans
      (hcap n hn).2.2
  change Real.log (8 * γ.radius / (1000 * (r ^ (-(0.2 * τ)) * α.radius))) + 1 +
    (γ.ancestry.ncard : ℝ) ≤ (3 + CW) * Real.log r
  linarith only [hlogratio, hncard, hlog]

end IsotropicDrift.Construction

end
