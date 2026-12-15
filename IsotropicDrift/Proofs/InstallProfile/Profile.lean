/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.InstallProfile.Norms

/-!
# The profile `𝒫_γ` and the force term

Elementary bounds for the profile of Section 13: positivity, comparison of
its values at nearby points, and the bound of the force term `ℓ ‖u θ_γ e'_t‖` of
Section 13.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem installProfile_min_nonneg {α : CandBall d} (hα : 0 ≤ α.radius)
    (x : Vec d) :
    0 ≤ min 1 (4 * (cRad d * α.radius) / vecEuclideanNorm (x - α.center)) := by
  have hC : 0 ≤ cRad d := by
    unfold cRad
    positivity
  exact le_min zero_le_one (div_nonneg
    (mul_nonneg (by norm_num) (mul_nonneg hC hα)) (vecEuclideanNorm_nonneg _))

/-- The profile written with finite sums. -/
theorem installProfile_profile_eq (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hco : (groupCores γ).Finite) (hα : γ.ancestry.Finite) (x : Vec d) :
    c.profile n γ x =
      (2 * c.p.K.cShell) ^ (groupCores γ).ncard *
          ∑ co ∈ hco.toFinset, (co.radius / vecEuclideanNorm (x - co.center)) ^ (d - 2) +
        c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α)) *
          ∑ α ∈ hα.toFinset,
            (min 1 (4 * (cRad d * α.radius) / vecEuclideanNorm (x - α.center))) ^ (d - 2) := by
  unfold RepairCtx.profile
  rw [finsum_mem_eq_finite_toFinset_sum _ hco, finsum_mem_eq_finite_toFinset_sum _ hα]

/-- The profile is nonnegative. -/
theorem installProfile_profile_nonneg (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hco : (groupCores γ).Finite) (hα : γ.ancestry.Finite) (hH : 0 ≤ c.p.K.cShell)
    (hcor : ∀ co ∈ groupCores γ, 0 ≤ co.radius) (hαr : ∀ α ∈ γ.ancestry, 0 ≤ α.radius)
    (x : Vec d) : 0 ≤ c.profile n γ x := by
  rw [installProfile_profile_eq c n hco hα]
  refine add_nonneg (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two hH) _) ?_)
    (mul_nonneg (Real.rpow_nonneg (hierarchy_radius_pos c.p.S n).le _) ?_)
  · exact Finset.sum_nonneg fun co h => pow_nonneg
      (div_nonneg (hcor co (hco.mem_toFinset.mp h)) (vecEuclideanNorm_nonneg _)) _
  · exact Finset.sum_nonneg fun α h => pow_nonneg
      (installProfile_min_nonneg (hαr α (hα.mem_toFinset.mp h)) x) _

/-- A single candidate term bounds the profile from below. -/
theorem installProfile_term_le_profile (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hco : (groupCores γ).Finite) (hα : γ.ancestry.Finite) (hH : 0 ≤ c.p.K.cShell)
    (hcor : ∀ co ∈ groupCores γ, 0 ≤ co.radius) (hαr : ∀ α ∈ γ.ancestry, 0 ≤ α.radius)
    {α : CandBall d} (hmem : α ∈ γ.ancestry) (x : Vec d) :
    c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α)) *
        (min 1 (4 * (cRad d * α.radius) / vecEuclideanNorm (x - α.center))) ^ (d - 2) ≤
      c.profile n γ x := by
  rw [installProfile_profile_eq c n hco hα]
  have h₁ : 0 ≤ (2 * c.p.K.cShell) ^ (groupCores γ).ncard *
      ∑ co ∈ hco.toFinset, (co.radius / vecEuclideanNorm (x - co.center)) ^ (d - 2) :=
    mul_nonneg (pow_nonneg (mul_nonneg zero_le_two hH) _)
      (Finset.sum_nonneg fun co h => pow_nonneg
        (div_nonneg (hcor co (hco.mem_toFinset.mp h)) (vecEuclideanNorm_nonneg _)) _)
  refine le_trans ?_ (le_add_of_nonneg_left h₁)
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hierarchy_radius_pos c.p.S n).le _)
  exact Finset.single_le_sum (f := fun β : CandBall d =>
      (min 1 (4 * (cRad d * β.radius) / vecEuclideanNorm (x - β.center))) ^ (d - 2))
    (fun β h => pow_nonneg (installProfile_min_nonneg (hαr β (hα.mem_toFinset.mp h)) x) _)
    (hα.mem_toFinset.mpr hmem)

/-- If every center of the profile satisfies `|y - c| ≤ K |x - c|` then
`𝒫_γ(x) ≤ K^{d-2} 𝒫_γ(y)`. -/
theorem installProfile_profile_compare (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hco : (groupCores γ).Finite) (hα : γ.ancestry.Finite) (hH : 0 ≤ c.p.K.cShell)
    (hcor : ∀ co ∈ groupCores γ, 0 ≤ co.radius) (hαr : ∀ α ∈ γ.ancestry, 0 ≤ α.radius)
    {x y : Vec d} {k : ℝ} (hk : 1 ≤ k)
    (hc : ∀ co ∈ groupCores γ, 0 < vecEuclideanNorm (y - co.center) ∧
      vecEuclideanNorm (y - co.center) ≤ k * vecEuclideanNorm (x - co.center))
    (ha : ∀ α ∈ γ.ancestry, 0 < vecEuclideanNorm (y - α.center) ∧
      vecEuclideanNorm (y - α.center) ≤ k * vecEuclideanNorm (x - α.center)) :
    c.profile n γ x ≤ k ^ (d - 2) * c.profile n γ y := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hinv {a b : ℝ} (hb : 0 < b) (hab : b ≤ k * a) : 0 < a ∧ a⁻¹ ≤ k * b⁻¹ := by
    have ha : 0 < a := pos_of_mul_pos_right (hb.trans_le hab) hk0.le
    refine ⟨ha, ?_⟩
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ ha hb, one_mul]
    exact hab
  rw [installProfile_profile_eq c n hco hα, installProfile_profile_eq c n hco hα, mul_add,
    mul_left_comm, mul_left_comm (k ^ (d - 2))]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (mul_nonneg zero_le_two hH) _))
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hierarchy_radius_pos c.p.S n).le _))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun co h => ?_
    have hm := hco.mem_toFinset.mp h
    obtain ⟨hy, hxy⟩ := hc co hm
    obtain ⟨_, hi⟩ := hinv hy hxy
    rw [← mul_pow]
    refine pow_le_pow_left₀ (div_nonneg (hcor co hm) (vecEuclideanNorm_nonneg _)) ?_ _
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hi (hcor co hm)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α h => ?_
    have hm := hα.mem_toFinset.mp h
    obtain ⟨hy, hxy⟩ := ha α hm
    obtain ⟨_, hi⟩ := hinv hy hxy
    rw [← mul_pow]
    refine pow_le_pow_left₀ (installProfile_min_nonneg (hαr α hm) x) ?_ _
    have hC : 0 ≤ cRad d := by
      unfold cRad
      positivity
    have hN : 0 ≤ 4 * (cRad d * α.radius) :=
      mul_nonneg (by norm_num) (mul_nonneg hC (hαr α hm))
    have h2 : 4 * (cRad d * α.radius) / vecEuclideanNorm (x - α.center) ≤
        k * (4 * (cRad d * α.radius) / vecEuclideanNorm (y - α.center)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hi hN).trans_eq (by ring)
    rw [mul_min_of_nonneg _ _ hk0.le, mul_one]
    exact le_min ((min_le_left _ _).trans hk) ((min_le_right _ _).trans h2)

/-- **The force term** of Section 13: `ℓ ‖u θ_γ e'_t‖_{L̲^{2d}(B_{4ℓ}(z))}`
is bounded by a dimensional multiple of the profile at `z`. -/
theorem installProfile_force_bound (c : RepairCtx d) (hd : 3 ≤ d) (n : ℕ) {γ : GroupBall d}
    (hco : (groupCores γ).Finite) (hα : γ.ancestry.Finite) (hH : 1 ≤ 2 * c.p.K.cShell)
    (hcor : ∀ co ∈ groupCores γ, 0 ≤ co.radius)
    (hN : (groupCores γ).ncard ≤ c.p.capW0 n)
    (hcap : (2 * c.p.K.cShell) ^ c.p.capW0 n ≤ c.p.S.r n ^ (0.0005 * c.p.K.tau c.p.α))
    (hαr : ∀ α ∈ γ.ancestry, 0 < α.radius ∧ cRad d * α.radius ≤
      c.p.S.r n ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r (n + 1) / 400)
    {z : Vec d} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hdist : ∀ α ∈ γ.ancestry,
      16 * ℓ ≤ vecEuclideanNorm (z - α.center) - 1.05 * α.radius)
    (hφ : ∀ α ∈ γ.ancestry, tsupport (c.phi n α) ⊆
      closedEBall α.center (3.96 * (cRad d * α.radius)))
    (hT2 : c.T2 n γ) (hext : eBall z (4 * ℓ) ⊆ coreExterior γ)
    {u : Vec d → ℝ}
    (hu : ∀ x ∈ eBall z (4 * ℓ), |u x| ≤ (2 * c.p.K.cShell) ^ (groupCores γ).ncard)
    (hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (u x • (c.theta n γ x • c.eNew n x)))
      (volume.restrict (eBall z (4 * ℓ)))) :
    ENNReal.ofReal ℓ * avgLpNorm (2 * d : ℕ) (eBall z (4 * ℓ))
        (fun x => vecEuclideanNorm (u x • (c.theta n γ x • c.eNew n x))) ≤
      ENNReal.ofReal (2 * d * (3 / 2) ^ (d - 2) * c.profile n γ z) := by
  by_cases h0 : ∀ x ∈ eBall z (4 * ℓ), c.theta n γ x = 0
  · have hz : avgLpNorm (2 * d : ℕ) (eBall z (4 * ℓ))
        (fun x => vecEuclideanNorm (u x • (c.theta n γ x • c.eNew n x))) = 0 := by
      have e : (fun x => vecEuclideanNorm (u x • (c.theta n γ x • c.eNew n x)))
          =ᵐ[(volume (eBall z (4 * ℓ)))⁻¹ • volume.restrict (eBall z (4 * ℓ))] 0 := by
        refine Measure.ae_smul_measure ?_ _
        refine (ae_restrict_iff' ?_).mpr (Filter.Eventually.of_forall fun x hx => ?_)
        · exact (isOpen_lt (continuous_vecEuclideanNorm.comp
            (continuous_id.sub continuous_const)) continuous_const).measurableSet
        · change vecEuclideanNorm (u x • (c.theta n γ x • c.eNew n x)) = 0
          rw [h0 x hx, zero_smul, smul_zero]
          exact vecEuclideanNorm_eq_zero_iff.mpr rfl
      unfold avgLpNorm
      rw [eLpNorm_congr_ae e, eLpNorm_zero]
    rw [hz, mul_zero]
    exact zero_le
  obtain ⟨x, hx, hθx⟩ : ∃ x ∈ eBall z (4 * ℓ), c.theta n γ x ≠ 0 := by
    by_contra! h
    exact h0 h
  -- a candidate whose cutoff does not vanish at `x`
  obtain ⟨α, hmem, hφx⟩ : ∃ α ∈ γ.ancestry, c.phi n α x ≠ 0 := by
    by_contra! h
    apply hθx
    have hone : Set.EqOn (fun α => 1 - c.phi n α x) 1 γ.ancestry := fun α hα => by
      simp only [h α hα, sub_zero, Pi.one_apply]
    rw [RepairCtx.theta, finprod_mem_of_eqOn_one hone, sub_self]
  let r := c.p.S.r n
  let T := c.p.S.r (n + 1)
  let τ := c.p.K.tau c.p.α
  let ρ := cRad d * α.radius
  have hr : 0 < r := hierarchy_radius_pos c.p.S n
  have hr1 : 1 ≤ r := hierarchy_radius_one_le c.p.S n
  have hT : 0 < T := hierarchy_radius_pos c.p.S (n + 1)
  have hτ : 0 < τ := c.p.K.tau_pos c.p.S.one_lt_alpha
  obtain ⟨hapos, haT⟩ := hαr α hmem
  have hC1 : 1 ≤ cRad d := by
    unfold cRad
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [hp]
  have hρa : α.radius ≤ ρ := le_mul_of_one_le_left hapos.le hC1
  have hρ : 0 < ρ := hapos.trans_le hρa
  have hxα : vecEuclideanNorm (x - α.center) ≤ 3.96 * ρ :=
    hφ α hmem (subset_tsupport _ hφx)
  have hzα : vecEuclideanNorm (z - α.center) ≤ 4 * ℓ + 3.96 * ρ := by
    have h := vecEuclideanNorm_add_le (z - x) (x - α.center)
    rw [sub_add_sub_cancel] at h
    have hx' : vecEuclideanNorm (x - z) < 4 * ℓ := hx
    rw [vecEuclideanNorm_sub_comm] at hx'
    linarith only [h, hx', hxα]
  have hd16 := hdist α hmem
  have hℓρ : ℓ ≤ ρ / 3 := by linarith only [hd16, hzα, hapos, hρ]
  have h6 : vecEuclideanNorm (z - α.center) ≤ 6 * ρ := by linarith only [hzα, hℓρ, hρ]
  have hzpos : 0 < vecEuclideanNorm (z - α.center) := by
    linarith only [hd16, hapos, hℓ]
  have hmin : (2 / 3 : ℝ) ≤ min 1 (4 * ρ / vecEuclideanNorm (z - α.center)) := by
    refine le_min (by norm_num) ?_
    rw [le_div_iff₀ hzpos]
    linarith only [h6]
  have hprof : r ^ (-(2.05 * τ)) * (2 / 3 : ℝ) ^ (d - 2) ≤ c.profile n γ z := by
    refine le_trans ?_ (installProfile_term_le_profile c n hco hα (by linarith only [hH]) hcor
      (fun β hβ => (hαr β hβ).1.le) hmem z)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hmin _)
      (Real.rpow_nonneg hr.le _)
  have hprof' : r ^ (-(2.05 * τ)) ≤ (3 / 2 : ℝ) ^ (d - 2) * c.profile n γ z := by
    have h := mul_le_mul_of_nonneg_left hprof
      (pow_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) (d - 2))
    refine le_trans (le_of_eq ?_) h
    rw [mul_left_comm, ← mul_pow]
    norm_num
  -- the force norm from (T2)
  let H := (2 * c.p.K.cShell) ^ (groupCores γ).ncard
  have hH0 : 0 ≤ H := pow_nonneg (zero_le_one.trans hH) _
  have hHr : H ≤ r ^ (0.0005 * τ) := (pow_le_pow_right₀ hH hN).trans hcap
  let E : ℝ := 2 * c.p.S.eps (n + 1) * c.p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hbigL : 1 ≤ c.p.S.bigL (n + 1) := by
    unfold ScaleParameters.bigL
    rw [one_le_div (hierarchy_radius_pos c.p.S (n + 1))]
    exact hierarchy_radius_mono c.p.S (Nat.le_succ (n + 1))
  have hL1 : c.p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbigL (by norm_num)
  have hL0 : 0 ≤ c.p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) :=
    Real.rpow_nonneg (zero_le_one.trans hbigL) _
  have heps0 : 0 ≤ c.p.S.eps (n + 1) := by
    unfold ScaleParameters.eps
    exact div_nonneg (Real.rpow_nonneg (hierarchy_radius_pos c.p.S _).le _) (by norm_num)
  have heps : c.p.S.eps (n + 1) ≤ r ^ (-τ) := by
    unfold ScaleParameters.eps
    have h1 : T ^ (-τ) ≤ r ^ (-τ) :=
      Real.rpow_le_rpow_of_nonpos hr (hierarchy_radius_mono c.p.S (Nat.le_succ n))
        (neg_nonpos.mpr hτ.le)
    exact (div_le_self (Real.rpow_nonneg hT.le _) (by norm_num)).trans h1
  have hE0 : 0 ≤ E := mul_nonneg (mul_nonneg zero_le_two heps0) hL0
  have hE : E ≤ 2 * r ^ (-τ) := by
    refine (mul_le_of_le_one_right (mul_nonneg zero_le_two heps0) hL1).trans ?_
    exact mul_le_mul_of_nonneg_left heps zero_le_two
  have hFB : eLpNorm (fun x => vecEuclideanNorm (c.theta n γ x • c.eNew n x)) (2 * d : ℕ)
      (volume.restrict (coreExterior γ)) ≤ ENNReal.ofReal (E / Real.sqrt T) := by
    have h := hT2
    unfold RepairCtx.T2 at h
    rw [← Real.sqrt_eq_rpow] at h
    have hs0 : ENNReal.ofReal (Real.sqrt T) ≠ 0 := (ENNReal.ofReal_pos.mpr hsT).ne'
    rw [ENNReal.ofReal_div_of_pos hsT, ENNReal.le_div_iff_mul_le (Or.inl hs0)
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  have hGB : eLpNorm (fun x => vecEuclideanNorm (u x • (c.theta n γ x • c.eNew n x)))
      (2 * d : ℕ) (volume.restrict (eBall z (4 * ℓ))) ≤
      ENNReal.ofReal (H * (E / Real.sqrt T)) := by
    have hmeas : AEStronglyMeasurable
        (fun x => vecEuclideanNorm (c.theta n γ x • c.eNew n x))
        (volume.restrict (coreExterior γ)) := by
      by_contra hne
      rw [eLpNorm_of_not_aestronglyMeasurable hne] at hFB
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hFB)
    have hmeas' := hmeas.mono_measure (Measure.restrict_mono_set volume hext)
    have h1 : eLpNorm (fun x => vecEuclideanNorm (u x • (c.theta n γ x • c.eNew n x)))
        (2 * d : ℕ) (volume.restrict (eBall z (4 * ℓ))) ≤
        eLpNorm (H • fun x => vecEuclideanNorm (c.theta n γ x • c.eNew n x)) (2 * d : ℕ)
          (volume.restrict (eBall z (4 * ℓ))) := by
      refine eLpNorm_mono_ae_real hm ?_
      refine (ae_restrict_iff' ?_).mpr (Filter.Eventually.of_forall fun y hy => ?_)
      · exact (isOpen_lt (continuous_vecEuclideanNorm.comp
          (continuous_id.sub continuous_const)) continuous_const).measurableSet
      · rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), vecEuclideanNorm_smul]
        exact mul_le_mul_of_nonneg_right (hu y hy) (vecEuclideanNorm_nonneg _)
    refine h1.trans ?_
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hH0, ENNReal.ofReal_mul hH0]
    exact mul_le_mul_right ((eLpNorm_mono_measure _
      (Measure.restrict_mono_set volume hext)).trans hFB) _
  -- normalization
  have hd0 : 0 < d := by omega
  have h4ℓ : 0 < 4 * ℓ := by positivity
  have havg : avgLpNorm (2 * d : ℕ) (eBall z (4 * ℓ))
      (fun x => vecEuclideanNorm (u x • (c.theta n γ x • c.eNew n x))) ≤
      ENNReal.ofReal (Real.sqrt (Real.sqrt d / (2 * (4 * ℓ))) * (H * (E / Real.sqrt T))) := by
    unfold avgLpNorm
    rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr
      (installProfile_volume_eBall_ne_top z h4ℓ)), smul_eq_mul,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul' (installProfile_inv_volume_rpow_le hd0 z h4ℓ) hGB
  refine (mul_le_mul_right havg _).trans ?_
  rw [← ENNReal.ofReal_mul hℓ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the real inequality
  have hsqrtℓ : ℓ * Real.sqrt (Real.sqrt d / (2 * (4 * ℓ))) =
      Real.sqrt (Real.sqrt d / 8) * Real.sqrt ℓ := by
    have h1 : Real.sqrt d / (2 * (4 * ℓ)) = (Real.sqrt d / 8) / ℓ := by
      rw [div_div]
      ring_nf
    rw [h1, Real.sqrt_div (by positivity)]
    have hs : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr hℓ).ne'
    field_simp
    rw [Real.sq_sqrt hℓ.le]
  have hsd : Real.sqrt (Real.sqrt d / 8) ≤ d := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have hsd1 : Real.sqrt d ≤ d := (Real.sqrt_le_left (by positivity)).mpr
      (le_self_pow₀ hd1 two_ne_zero)
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    have h2 : (d : ℝ) ≤ d ^ 2 := le_self_pow₀ hd1 two_ne_zero
    linarith only [hsd1, h2, Real.sqrt_nonneg d]
  have hℓT : Real.sqrt ℓ / Real.sqrt T ≤ r ^ (-(1.125 * τ)) := by
    rw [← Real.sqrt_div hℓ.le]
    refine (Real.sqrt_le_left (Real.rpow_nonneg hr.le _)).mpr ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      show -(1.125 * τ) * ((2 : ℕ) : ℝ) = -(2.25 * τ) by push_cast; ring, div_le_iff₀ hT]
    have h0 : 0 ≤ r ^ (-(2.25 * τ)) * T := mul_nonneg (Real.rpow_nonneg hr.le _) hT.le
    change ρ ≤ r ^ (-(2.25 * τ)) * T / 400 at haT
    linarith only [hℓρ, haT, h0]
  have hpow : r ^ (0.0005 * τ) * r ^ (-τ) * r ^ (-(1.125 * τ)) ≤ r ^ (-(2.05 * τ)) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
  have hmain : ℓ * (Real.sqrt (Real.sqrt d / (2 * (4 * ℓ))) * (H * (E / Real.sqrt T))) ≤
      2 * d * r ^ (-(2.05 * τ)) := by
    calc
      _ = (ℓ * Real.sqrt (Real.sqrt d / (2 * (4 * ℓ)))) * (H * (E / Real.sqrt T)) := by ring
      _ = Real.sqrt (Real.sqrt d / 8) * (H * E * (Real.sqrt ℓ / Real.sqrt T)) := by
        rw [hsqrtℓ]
        ring
      _ ≤ d * (r ^ (0.0005 * τ) * (2 * r ^ (-τ)) * r ^ (-(1.125 * τ))) := by
        refine mul_le_mul hsd ?_ ?_ (Nat.cast_nonneg d)
        · exact mul_le_mul (mul_le_mul hHr hE hE0 (Real.rpow_nonneg hr.le _)) hℓT
            (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (mul_nonneg (Real.rpow_nonneg hr.le _)
              (mul_nonneg zero_le_two (Real.rpow_nonneg hr.le _)))
        · exact mul_nonneg (mul_nonneg hH0 hE0)
            (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = 2 * d * (r ^ (0.0005 * τ) * r ^ (-τ) * r ^ (-(1.125 * τ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  refine hmain.trans ?_
  rw [mul_assoc (2 * (d : ℝ))]
  exact mul_le_mul_of_nonneg_left hprof' (by positivity)

end IsotropicDrift.Construction

end
