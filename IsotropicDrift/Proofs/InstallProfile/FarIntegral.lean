/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import PDEFoundation.Measure.BallVolume
import IsotropicDrift.Proofs.InstallProfile.Integrals
import IsotropicDrift.Proofs.InstallProfile.Norms
import IsotropicDrift.Proofs.InstallProfile.Profile

/-!
# The far-field integral of the profile

The two integral bounds of Section 13: dyadic shells about `x` where the
distance to the candidates is comparable to `|x - y|`, and shells about each candidate on the
rest.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem installProfile_sum_half (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h := sum_geometric_two_le (N + 1)
  exact h

private theorem installProfile_sum_pow (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ k ≤ 2 * 2 ^ N := by
  have h : ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ k = 2 ^ (N + 1) - 1 := by
    rw [geom_sum_eq (by norm_num)]
    norm_num
  rw [h, pow_succ]
  linarith only

/-- The volume of a Euclidean annulus of width `s`. -/
private theorem installProfile_volume_annulus (c : Vec d) {b s : ℝ} (hb : 0 < b)
    (hs : 0 ≤ s) :
    volume {y : Vec d | b ≤ vecEuclideanNorm (y - c) ∧ vecEuclideanNorm (y - c) < b + s} ≤
      ENNReal.ofReal (d * (b + s) ^ (d - 1) * s) * volume (euclideanBall (0 : Vec d) 1) := by
  have hbs : 0 < b + s := by linarith only [hb, hs]
  have e : {y : Vec d | b ≤ vecEuclideanNorm (y - c) ∧ vecEuclideanNorm (y - c) < b + s} =
      eBall c (b + s) \ eBall c b := by
    ext y
    change (_ ∧ _) ↔ (vecEuclideanNorm (y - c) < b + s ∧ ¬ vecEuclideanNorm (y - c) < b)
    rw [not_lt, and_comm]
  have hsub : eBall c b ⊆ eBall c (b + s) := fun y hy =>
    (show vecEuclideanNorm (y - c) < b from hy).trans_le (le_add_of_nonneg_right hs)
  rw [e, measure_sdiff hsub (installProfile_measurableSet_eBall c b).nullMeasurableSet
    (installProfile_volume_eBall_ne_top c hb),
    installProfile_volume_eBall c hbs, installProfile_volume_eBall c hb,
    ← ENNReal.sub_mul (fun _ _ => volume_euclideanBall_ne_top _ zero_le_one),
    ← ENNReal.ofReal_sub _ (pow_nonneg hb.le d)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h := abs_pow_sub_pow_le (b + s) b d
  have h1 : |b + s - b| = s := by
    rw [add_sub_cancel_left, abs_of_nonneg hs]
  have h2 : max |b + s| |b| = b + s := by
    rw [abs_of_pos hbs, abs_of_pos hb, max_eq_left (le_add_of_nonneg_right hs)]
  rw [h1, h2] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))

/-- The real inequality for one dyadic shell about a candidate (Section 13). -/
private theorem installProfile_shell_algebra (hd : 3 ≤ d) {D r s P : ℝ} (hD : 0 < D)
    (hr : 0 < r) (hs : 0 < s) (hP : 0 ≤ P) :
    (0.24 * D) ^ (1 - (d : ℝ)) / (s / 1000) * ((4 * D / s) ^ (d - 2) * P) *
        (d * (1.05 * r + s + s) ^ (d - 1) * s) ≤
      (0.24 ^ (1 - (d : ℝ)) * 1000 * 4 ^ (d - 2) * d * 2 ^ (d - 2)) * P *
        ((1.05 * r / D) * (1.05 * r / s) ^ (d - 2) + 2 ^ (d - 1) * (s / D)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have e0 : (0.24 * D) ^ (1 - ((m + 2 : ℕ) : ℝ)) =
      0.24 ^ (1 - ((m + 2 : ℕ) : ℝ)) * (D ^ (m + 1))⁻¹ := by
    rw [Real.mul_rpow (by norm_num) hD.le]
    congr 1
    rw [show (1 : ℝ) - ((m + 2 : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hD.le, Real.rpow_natCast]
  have hsub1 : m + 2 - 2 = m := by omega
  have hsub2 : m + 2 - 1 = m + 1 := by omega
  rw [e0, hsub1, hsub2]
  have hA : 0 ≤ (0.24 : ℝ) ^ (1 - ((m + 2 : ℕ) : ℝ)) := Real.rpow_nonneg (by norm_num) _
  generalize (0.24 : ℝ) ^ (1 - ((m + 2 : ℕ) : ℝ)) = A at hA ⊢
  have hpow : (1.05 * r + s + s) ^ (m + 1) ≤
      2 ^ m * ((1.05 * r) ^ (m + 1) + 2 ^ (m + 1) * s ^ (m + 1)) := by
    have h := add_pow_le (show (0 : ℝ) ≤ 1.05 * r by positivity)
      (show (0 : ℝ) ≤ 2 * s by positivity) (m + 1)
    rw [show 1.05 * r + s + s = 1.05 * r + 2 * s by ring]
    rwa [Nat.add_sub_cancel, mul_pow 2 s] at h
  have hD' := hD.ne'
  have hs' := hs.ne'
  have key : A * (D ^ (m + 1))⁻¹ / (s / 1000) * ((4 * D / s) ^ m * P) *
      (((m + 2 : ℕ) : ℝ) * (2 ^ m * ((1.05 * r) ^ (m + 1) + 2 ^ (m + 1) * s ^ (m + 1))) * s) =
      (A * 1000 * 4 ^ m * ((m + 2 : ℕ) : ℝ) * 2 ^ m) * P *
        ((1.05 * r / D) * (1.05 * r / s) ^ m + 2 ^ (m + 1) * (s / D)) := by
    rw [div_pow (4 * D), mul_pow 4 D, div_pow (1.05 * r) s, pow_succ D, pow_succ (1.05 * r),
      pow_succ s]
    field_simp
  refine le_trans ?_ key.le
  have h0 : 0 ≤ A * (D ^ (m + 1))⁻¹ / (s / 1000) * ((4 * D / s) ^ m * P) := by
    have h1 : 0 ≤ (D ^ (m + 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hD.le _)
    exact mul_nonneg (div_nonneg (mul_nonneg hA h1) (by positivity))
      (mul_nonneg (pow_nonneg (by positivity) _) hP)
  refine mul_le_mul_of_nonneg_left ?_ h0
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hs.le

/-- **The far-field integral** (Section 13). Here `x` is off the balls
`B_{1.5 r̃_α}(x_α)`, `E` lies in the annulus `ℓ₀/2 ≤ |x - y| ≤ 4R` at distance
`𝔡_α(y) = |y - x_α| - 1.05 r̃_α ≥ .04 r̃_α` from every candidate, and
`L(y) ≥ min{|x - y|, 𝔡(y)}/1000`. -/
theorem installProfile_far_integral (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : RepairCtx d) (n : ℕ) (γ : GroupBall d),
      γ.ancestry.Finite → (groupCores γ).Finite → 0 ≤ c.p.K.cShell →
      (∀ co ∈ groupCores γ, 0 ≤ co.radius) → (∀ α ∈ γ.ancestry, 0 < α.radius) →
      (∀ co ∈ groupCores γ, ∃ α ∈ γ.ancestry,
        vecEuclideanNorm (co.center - α.center) ≤ α.radius) →
      ∀ x : Vec d, (∀ α ∈ γ.ancestry, 1.5 * α.radius ≤ vecEuclideanNorm (x - α.center)) →
      ∀ (R ℓ₀ : ℝ), 0 < ℓ₀ → ℓ₀ ≤ 8 * R → ∀ E : Set (Vec d), MeasurableSet E →
        (∀ y ∈ E, ℓ₀ / 2 ≤ vecEuclideanNorm (x - y) ∧ vecEuclideanNorm (x - y) ≤ 4 * R ∧
          ∀ α ∈ γ.ancestry,
            0.04 * α.radius ≤ vecEuclideanNorm (y - α.center) - 1.05 * α.radius) →
        ∀ L : Vec d → ℝ, (∀ y ∈ E, ∃ α ∈ γ.ancestry,
          (∀ β ∈ γ.ancestry, vecEuclideanNorm (y - α.center) - 1.05 * α.radius ≤
            vecEuclideanNorm (y - β.center) - 1.05 * β.radius) ∧
          min (vecEuclideanNorm (x - y))
            (vecEuclideanNorm (y - α.center) - 1.05 * α.radius) / 1000 ≤ L y) →
        ∫⁻ y in E, ENNReal.ofReal
            (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y * c.profile n γ y) ≤
          ENNReal.ofReal (K * (Real.log (8 * R / ℓ₀) + 1 + γ.ancestry.ncard) *
            c.profile n γ x) := by
  obtain ⟨Ka, hKa, hann⟩ := installProfile_log_annulus d
  let V := volume (euclideanBall (0 : Vec d) 1)
  have hVt : V ≠ ⊤ := volume_euclideanBall_ne_top _ zero_le_one
  let K₁ : ℝ := 4000 * 5 ^ (d - 2) * Ka
  let K₂ : ℝ := (0.24 ^ (1 - (d : ℝ)) * 1000 * 4 ^ (d - 2) * d * 2 ^ (d - 2)) *
    (2 * 0.7 * 26.25 ^ (d - 2) + 2 ^ (d - 1) * 1.14) * V.toReal
  have hK₁ : 0 ≤ K₁ := by positivity
  have hA24 : (0 : ℝ) ≤ 0.24 ^ (1 - (d : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hK₂ : 0 ≤ K₂ := by
    have hV : 0 ≤ V.toReal := ENNReal.toReal_nonneg
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hA24 (by norm_num)) (by positivity)) (Nat.cast_nonneg _)) (by positivity))
      (by positivity)) hV
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
  intro c n γ hfin hcfin hcS hcor hαpos hcos x hx R ℓ₀ hℓ₀ hℓR E hE hEprop L hL
  let r : CandBall d → Vec d → ℝ := fun α y =>
    vecEuclideanNorm (y - α.center) - 1.05 * α.radius
  have hPx : 0 ≤ c.profile n γ x :=
    installProfile_profile_nonneg c n hcfin hfin hcS hcor (fun α hα => (hαpos α hα).le) x
  have hR : 0 < R := by linarith only [hℓ₀, hℓR]
  have htri (a b e : Vec d) : vecEuclideanNorm (a - e) ≤
      vecEuclideanNorm (a - b) + vecEuclideanNorm (b - e) := by
    have h := vecEuclideanNorm_add_le (a - b) (b - e)
    rwa [sub_add_sub_cancel] at h
  have hxc (co : CoreBall d) (hco : co ∈ groupCores γ) :
      0 < vecEuclideanNorm (x - co.center) := by
    obtain ⟨α, hα, h⟩ := hcos co hco
    have h1 := htri x co.center α.center
    linarith only [h1, h, hx α hα, hαpos α hα]
  have hxα (α : CandBall d) (hα : α ∈ γ.ancestry) :
      0 < vecEuclideanNorm (x - α.center) := by
    linarith only [hx α hα, hαpos α hα]
  -- comparison of the profile from lower bounds on the distance to the centres
  have hcomp (y : Vec d) (m k : ℝ) (hk : 1 ≤ k)
      (hm : ∀ α ∈ γ.ancestry, m ≤ r α y)
      (hcmp : ∀ e : Vec d, m ≤ vecEuclideanNorm (y - e) →
        vecEuclideanNorm (x - e) ≤ k * vecEuclideanNorm (y - e)) :
      c.profile n γ y ≤ k ^ (d - 2) * c.profile n γ x := by
    refine installProfile_profile_compare c n hcfin hfin hcS hcor
      (fun α hα => (hαpos α hα).le) hk (fun co hco => ⟨hxc co hco, hcmp _ ?_⟩)
      (fun α hα => ⟨hxα α hα, hcmp _ ?_⟩)
    · obtain ⟨α, hα, h⟩ := hcos co hco
      have h1 := htri y co.center α.center
      have h2 := hm α hα
      simp only [r] at h2
      linarith only [h, h1, h2, hαpos α hα]
    · have h2 := hm α hα
      simp only [r] at h2
      linarith only [h2, hαpos α hα]
  -- the part comparable to `|x - y|`
  let E₁ : Set (Vec d) := E ∩ {y | ∀ α ∈ γ.ancestry, vecEuclideanNorm (x - y) / 4 ≤ r α y}
  have hrm (α : CandBall d) : Measurable (r α) :=
    ((continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).measurable).sub_const _
  have hE₁m : MeasurableSet E₁ := by
    refine hE.inter ?_
    have e : {y | ∀ α ∈ γ.ancestry, vecEuclideanNorm (x - y) / 4 ≤ r α y} =
        ⋂ α ∈ γ.ancestry, {y | vecEuclideanNorm (x - y) / 4 ≤ r α y} := by
      ext y
      simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    exact MeasurableSet.biInter hfin.countable fun α _ =>
      measurableSet_le ((installProfile_measurable_dist x).div_const _) (hrm α)
  have h₁ : ∫⁻ y in E₁, ENNReal.ofReal
      (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y * c.profile n γ y) ≤
      ENNReal.ofReal (K₁ * (Real.log (8 * R / ℓ₀) + 1) * c.profile n γ x) := by
    let M : ℝ := 4000 * 5 ^ (d - 2) * c.profile n γ x
    have hM : 0 ≤ M := mul_nonneg (by positivity) hPx
    have hpt : ∀ y ∈ E₁, ENNReal.ofReal
        (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y * c.profile n γ y) ≤
        ENNReal.ofReal M * ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-(d : ℝ))) := by
      intro y hy
      obtain ⟨hyE, hyfar⟩ := hy
      obtain ⟨hlo, _, _⟩ := hEprop y hyE
      have ht : 0 < vecEuclideanNorm (x - y) := by linarith only [hlo, hℓ₀]
      obtain ⟨α, hα, _, hLy⟩ := hL y hyE
      have hLlow : vecEuclideanNorm (x - y) / 4000 ≤ L y := by
        have h := hyfar α hα
        have : vecEuclideanNorm (x - y) / 4 ≤ min (vecEuclideanNorm (x - y)) (r α y) :=
          le_min (by linarith only [ht]) h
        simp only [r] at this
        linarith only [this, hLy]
      have hLpos : 0 < L y := lt_of_lt_of_le (by positivity) hLlow
      have hP : c.profile n γ y ≤ 5 ^ (d - 2) * c.profile n γ x := by
        refine hcomp y (vecEuclideanNorm (x - y) / 4) 5 (by norm_num) hyfar fun e he => ?_
        have h := htri x y e
        linarith only [h, he]
      have hPy : 0 ≤ c.profile n γ y :=
        installProfile_profile_nonneg c n hcfin hfin hcS hcor
          (fun α hα => (hαpos α hα).le) y
      rw [← ENNReal.ofReal_mul hM]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk : 0 ≤ vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) := Real.rpow_nonneg ht.le _
      have h1 : vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y ≤
          vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / (vecEuclideanNorm (x - y) / 4000) :=
        div_le_div_of_nonneg_left hk (by positivity) hLlow
      have h2 : vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / (vecEuclideanNorm (x - y) / 4000) =
          4000 * vecEuclideanNorm (x - y) ^ (-(d : ℝ)) := by
        have e : vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) =
            vecEuclideanNorm (x - y) * vecEuclideanNorm (x - y) ^ (-(d : ℝ)) := by
          rw [show (1 : ℝ) - d = 1 + -(d : ℝ) from sub_eq_add_neg _ _, Real.rpow_add ht,
            Real.rpow_one]
        rw [e]
        field_simp
      refine (mul_le_mul (h1.trans_eq h2) hP hPy
        (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _))).trans_eq ?_
      simp only [M]
      ring
    have hsub : E₁ ⊆ {y | ℓ₀ / 2 ≤ vecEuclideanNorm (x - y) ∧
        vecEuclideanNorm (x - y) ≤ 4 * R} := fun y hy =>
      ⟨(hEprop y hy.1).1, (hEprop y hy.1).2.1⟩
    refine (setLIntegral_mono' hE₁m hpt).trans ?_
    rw [lintegral_const_mul _ (((installProfile_measurable_dist x).pow_const _).ennreal_ofReal)]
    refine (mul_le_mul_right ((lintegral_mono_set hsub).trans
      (hann x (ℓ₀ / 2) (4 * R) (half_pos hℓ₀) (by linarith only [hℓR]))) _).trans ?_
    rw [← ENNReal.ofReal_mul hM]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show 4 * R / (ℓ₀ / 2) = 8 * R / ℓ₀ by field_simp; ring]
    simp only [M, K₁]
    ring
  -- the part near one candidate
  let Eα : CandBall d → Set (Vec d) := fun α =>
    E ∩ {y | (∀ β ∈ γ.ancestry, r α y ≤ r β y) ∧ r α y < vecEuclideanNorm (x - y) / 4}
  have hEαm (α : CandBall d) : MeasurableSet (Eα α) := by
    have e : {y | (∀ β ∈ γ.ancestry, r α y ≤ r β y) ∧ r α y < vecEuclideanNorm (x - y) / 4} =
        (⋂ β ∈ γ.ancestry, {y | r α y ≤ r β y}) ∩
          {y | r α y < vecEuclideanNorm (x - y) / 4} := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine hE.inter ?_
    rw [e]
    exact (MeasurableSet.biInter hfin.countable fun β _ =>
      measurableSet_le (hrm α) (hrm β)).inter
        (measurableSet_lt (hrm α) ((installProfile_measurable_dist x).div_const _))
  have h₂ (α : CandBall d) (hα : α ∈ γ.ancestry) : ∫⁻ y in Eα α, ENNReal.ofReal
      (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y * c.profile n γ y) ≤
      ENNReal.ofReal (K₂ * c.profile n γ x) := by
    let D := vecEuclideanNorm (x - α.center)
    let ρ := α.radius
    have hρ : 0 < ρ := hαpos α hα
    have hD : 1.5 * ρ ≤ D := hx α hα
    have hD0 : 0 < D := hxα α hα
    have hratio : 1 ≤ 0.57 * D / (0.04 * ρ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hD, hρ]
    let N := ⌊Real.logb 2 (0.57 * D / (0.04 * ρ))⌋₊
    have hlog : 0 ≤ Real.logb 2 (0.57 * D / (0.04 * ρ)) := Real.logb_nonneg one_lt_two hratio
    have hNlo : 0.04 * ρ * 2 ^ N ≤ 0.57 * D := by
      have h1 : (N : ℝ) ≤ Real.logb 2 (0.57 * D / (0.04 * ρ)) := Nat.floor_le hlog
      rw [Real.le_logb_iff_rpow_le one_lt_two (zero_lt_one.trans_le hratio),
        Real.rpow_natCast, le_div_iff₀ (by positivity), mul_comm] at h1
      exact h1
    have hNhi : 0.57 * D < 0.04 * ρ * 2 ^ (N + 1) := by
      have h1 : Real.logb 2 (0.57 * D / (0.04 * ρ)) < ((N + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one _
      rw [Real.logb_lt_iff_lt_rpow one_lt_two (zero_lt_one.trans_le hratio),
        Real.rpow_natCast, div_lt_iff₀ (by positivity)] at h1
      linarith only [h1]
    let s : ℕ → ℝ := fun k => 0.04 * ρ * 2 ^ k
    have hs (k : ℕ) : 0 < s k := by positivity
    let Sh : ℕ → Set (Vec d) := fun k => Eα α ∩ {y | s k ≤ r α y ∧ r α y < s (k + 1)}
    -- the geometry of a point near `α`
    have hgeo : ∀ y ∈ Eα α, 0.24 * D ≤ vecEuclideanNorm (x - y) ∧
        vecEuclideanNorm (x - y) ≤ 2.27 * D ∧ r α y ≤ 0.57 * D ∧ 0.04 * ρ ≤ r α y := by
      intro y hy
      obtain ⟨hyE, _, hylt⟩ := hy
      have h04 : 0.04 * ρ ≤ r α y := (hEprop y hyE).2.2 α hα
      have h1 := htri x y α.center
      have h2 := htri y x α.center
      rw [vecEuclideanNorm_sub_comm y x] at h2
      have hry : vecEuclideanNorm (y - α.center) = r α y + 1.05 * ρ := by
        simp only [r, ρ]
        ring
      change D ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - α.center) at h1
      change vecEuclideanNorm (y - α.center) ≤ vecEuclideanNorm (x - y) + D at h2
      rw [hry] at h1 h2
      have h3 : vecEuclideanNorm (x - y) ≤ D + (r α y + 1.05 * ρ) := by
        have h := htri x α.center y
        rw [vecEuclideanNorm_sub_comm α.center y, hry] at h
        exact h
      refine ⟨by linarith only [h1, hylt, hD, hρ], by linarith only [h3, hylt, hD, hρ],
        by linarith only [h3, hylt, hD, hρ], h04⟩
    have hcover : Eα α ⊆ ⋃ k : Fin (N + 1), Sh k := by
      intro y hy
      obtain ⟨_, _, h57, h04⟩ := hgeo y hy
      have hex : ∃ k : ℕ, r α y < s (k + 1) := ⟨N, h57.trans_lt hNhi⟩
      have hk : Nat.find hex ≤ N := Nat.find_min' hex (h57.trans_lt hNhi)
      refine mem_iUnion.mpr ⟨⟨Nat.find hex, Nat.lt_succ_of_le hk⟩, hy, ?_, Nat.find_spec hex⟩
      change s (Nat.find hex) ≤ r α y
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0]
        simp only [s, pow_zero, mul_one]
        exact h04
      · have h := Nat.find_min hex (Nat.sub_one_lt_of_lt h0)
        rw [Nat.sub_add_cancel h0] at h
        exact not_lt.mp h
    let G : ℕ → ℝ := fun k =>
      (0.24 ^ (1 - (d : ℝ)) * 1000 * 4 ^ (d - 2) * d * 2 ^ (d - 2)) * c.profile n γ x *
        ((1.05 * ρ / D) * (1.05 * ρ / s k) ^ (d - 2) + 2 ^ (d - 1) * (s k / D))
    have hA' : 0 ≤ (0.24 ^ (1 - (d : ℝ)) * 1000 * 4 ^ (d - 2) * d * 2 ^ (d - 2)) *
        c.profile n γ x :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA24 (by norm_num))
        (by positivity)) (Nat.cast_nonneg _)) (by positivity)) hPx
    have hG0 (k : ℕ) : 0 ≤ G k := by
      refine mul_nonneg hA' (add_nonneg (mul_nonneg ?_ (pow_nonneg ?_ _))
        (mul_nonneg (by positivity) (div_nonneg (hs k).le hD0.le)))
      · exact div_nonneg (by positivity) hD0.le
      · exact div_nonneg (by positivity) (hs k).le
    have hSh (k : ℕ) : ∫⁻ y in Sh k, ENNReal.ofReal
        (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y * c.profile n γ y) ≤
        ENNReal.ofReal (G k) * V := by
      have hShm : MeasurableSet (Sh k) :=
        (hEαm α).inter ((measurableSet_le measurable_const (hrm α)).inter
          (measurableSet_lt (hrm α) measurable_const))
      let M : ℝ := (0.24 * D) ^ (1 - (d : ℝ)) / (s k / 1000) *
        ((4 * D / s k) ^ (d - 2) * c.profile n γ x)
      have hM : 0 ≤ M :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _)
          (div_nonneg (hs k).le (by norm_num)))
          (mul_nonneg (pow_nonneg (div_nonneg (by positivity) (hs k).le) _) hPx)
      have hpt : ∀ y ∈ Sh k, ENNReal.ofReal
          (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y * c.profile n γ y) ≤
          ENNReal.ofReal M := by
        intro y hy
        obtain ⟨hyα, hslo, _⟩ := hy
        obtain ⟨h24, h227, h57, _⟩ := hgeo y hyα
        obtain ⟨hyE, hymin, hylt⟩ := hyα
        have ht : 0 < vecEuclideanNorm (x - y) := lt_of_lt_of_le (by positivity) h24
        obtain ⟨β, hβ, hβmin, hLy⟩ := hL y hyE
        have heq : r β y = r α y := le_antisymm (hβmin α hα) (hymin β hβ)
        have hLlow : s k / 1000 ≤ L y := by
          have h : s k ≤ min (vecEuclideanNorm (x - y)) (r β y) := by
            rw [heq]
            exact le_min (by linarith only [hslo, hylt, ht]) hslo
          change min (vecEuclideanNorm (x - y)) (r β y) / 1000 ≤ L y at hLy
          linarith only [h, hLy]
        have hLpos : 0 < L y := lt_of_lt_of_le (div_pos (hs k) (by norm_num)) hLlow
        have hsD : s k ≤ 0.57 * D := hslo.trans h57
        have hk1 : 1 ≤ 4 * D / s k := by
          rw [le_div_iff₀ (hs k)]
          linarith only [hsD, hD0]
        have hP : c.profile n γ y ≤ (4 * D / s k) ^ (d - 2) * c.profile n γ x := by
          refine hcomp y (s k) (4 * D / s k) hk1
            (fun β hβ => hslo.trans (hymin β hβ)) fun e he => ?_
          have h := htri x y e
          have h2 : 2.27 * D ≤ (4 * D / s k - 1) * vecEuclideanNorm (y - e) := by
            have h3 : (4 * D / s k - 1) * s k = 4 * D - s k := by
              rw [sub_mul, div_mul_cancel₀ _ (hs k).ne', one_mul]
            have h4 := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hk1)
            linarith only [h3, h4, hsD, hD0]
          linarith only [h, h2, h227]
        have hPy : 0 ≤ c.profile n γ y :=
          installProfile_profile_nonneg c n hcfin hfin hcS hcor
            (fun α hα => (hαpos α hα).le) y
        refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ hP hPy
          (div_nonneg (Real.rpow_nonneg (by positivity) _)
            (div_nonneg (hs k).le (by norm_num))))
        have hexp : (1 : ℝ) - d ≤ 0 := by
          have : (3 : ℝ) ≤ d := by exact_mod_cast hd
          linarith only [this]
        exact div_le_div₀ (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_le_rpow_of_nonpos (by positivity) h24 hexp)
          (div_pos (hs k) (by norm_num)) hLlow
      have hsub : Sh k ⊆ {y | 1.05 * ρ + s k ≤ vecEuclideanNorm (y - α.center) ∧
          vecEuclideanNorm (y - α.center) < 1.05 * ρ + s k + s k} := by
        intro y hy
        obtain ⟨_, hlo, hhi⟩ := hy
        have e : s (k + 1) = s k + s k := by
          simp only [s, pow_succ]
          ring
        rw [e] at hhi
        change s k ≤ vecEuclideanNorm (y - α.center) - 1.05 * ρ at hlo
        change vecEuclideanNorm (y - α.center) - 1.05 * ρ < s k + s k at hhi
        exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
      refine (setLIntegral_mono' hShm hpt).trans ?_
      rw [setLIntegral_const]
      have hvol := installProfile_volume_annulus α.center (b := 1.05 * ρ + s k)
        (s := s k) (by have := hs k; positivity) (hs k).le
      refine (mul_le_mul_right ((measure_mono hsub).trans hvol) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hM]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact installProfile_shell_algebra hd hD0 hρ (hs k) hPx
    have hsum : ∑ k ∈ Finset.range (N + 1), G k ≤
        (0.24 ^ (1 - (d : ℝ)) * 1000 * 4 ^ (d - 2) * d * 2 ^ (d - 2)) * c.profile n γ x *
          (2 * 0.7 * 26.25 ^ (d - 2) + 2 ^ (d - 1) * 1.14) := by
      simp only [G]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA'
      · have hterm (k : ℕ) : (1.05 * ρ / D) * (1.05 * ρ / s k) ^ (d - 2) ≤
            0.7 * 26.25 ^ (d - 2) * (1 / 2) ^ k := by
          have h1 : 1.05 * ρ / D ≤ 0.7 := by
            rw [div_le_iff₀ hD0]
            linarith only [hD]
          have h2 : 1.05 * ρ / s k = 26.25 * (1 / 2) ^ k := by
            have hρ' := hρ.ne'
            simp only [s, one_div, inv_pow]
            field_simp
            ring
          have h3 : ((1 / 2 : ℝ) ^ k) ^ (d - 2) ≤ (1 / 2) ^ k :=
            pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
              (by omega)
          rw [h2, mul_pow, mul_assoc]
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 (by positivity))
            (by positivity) (by norm_num)
        refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (installProfile_sum_half N)
          (by positivity)).trans (le_of_eq ?_)
        ring
      · rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have e : ∑ k ∈ Finset.range (N + 1), s k / D =
            0.04 * ρ / D * ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [s]
          ring
        rw [e]
        refine (mul_le_mul_of_nonneg_left (installProfile_sum_pow N)
          (div_nonneg (by positivity) hD0.le)).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
        linarith only [hNlo]
    calc
      _ ≤ ∫⁻ y in ⋃ k : Fin (N + 1), Sh k, ENNReal.ofReal
          (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y * c.profile n γ y) :=
        lintegral_mono_set hcover
      _ ≤ ∑' k : Fin (N + 1), ∫⁻ y in Sh k, ENNReal.ofReal
          (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y * c.profile n γ y) :=
        lintegral_iUnion_le _ _
      _ ≤ ∑' k : Fin (N + 1), ENNReal.ofReal (G k) * V :=
        ENNReal.tsum_le_tsum fun k => hSh k
      _ = ENNReal.ofReal ((∑ k ∈ Finset.range (N + 1), G k) * V.toReal) := by
        rw [tsum_fintype, ← Finset.sum_mul,
          Fin.sum_univ_eq_sum_range (fun k => ENNReal.ofReal (G k)),
          ← ENNReal.ofReal_sum_of_nonneg (fun k _ => hG0 k),
          ENNReal.ofReal_mul (Finset.sum_nonneg fun k _ => hG0 k),
          ENNReal.ofReal_toReal hVt]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_right hsum ENNReal.toReal_nonneg).trans (le_of_eq ?_)
        simp only [K₂]
        ring
  -- assembly
  have hcover : E ⊆ E₁ ∪ ⋃ α : hfin.toFinset, Eα α := by
    intro y hy
    by_cases h : ∀ α ∈ γ.ancestry, vecEuclideanNorm (x - y) / 4 ≤ r α y
    · exact Or.inl ⟨hy, h⟩
    refine Or.inr ?_
    push Not at h
    obtain ⟨β, hβ, hlt⟩ := h
    obtain ⟨α, hα, hmin, _⟩ := hL y hy
    exact mem_iUnion.mpr ⟨⟨α, hfin.mem_toFinset.mpr hα⟩, hy, hmin,
      (hmin β hβ).trans_lt hlt⟩
  have hlog : 0 ≤ Real.log (8 * R / ℓ₀) :=
    Real.log_nonneg ((one_le_div hℓ₀).mpr hℓR)
  have hncard : (γ.ancestry.ncard : ℝ) = (hfin.toFinset.card : ℝ) := by
    rw [ncard_eq_toFinset_card _ hfin]
  calc
    _ ≤ ∫⁻ y in E₁ ∪ ⋃ α : hfin.toFinset, Eα α, ENNReal.ofReal
        (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y * c.profile n γ y) :=
      lintegral_mono_set hcover
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (K₁ * (Real.log (8 * R / ℓ₀) + 1) * c.profile n γ x) +
        ∑' _α : hfin.toFinset, ENNReal.ofReal (K₂ * c.profile n γ x) := by
      refine add_le_add h₁ ((lintegral_iUnion_le _ _).trans
        (ENNReal.tsum_le_tsum fun α => ?_))
      exact h₂ α (hfin.mem_toFinset.mp α.2)
    _ = ENNReal.ofReal (K₁ * (Real.log (8 * R / ℓ₀) + 1) * c.profile n γ x +
        (γ.ancestry.ncard : ℝ) * (K₂ * c.profile n γ x)) := by
      have h1 : 0 ≤ K₁ * (Real.log (8 * R / ℓ₀) + 1) * c.profile n γ x :=
        mul_nonneg (mul_nonneg hK₁ (by linarith only [hlog])) hPx
      have h2 : 0 ≤ K₂ * c.profile n γ x := mul_nonneg hK₂ hPx
      rw [ENNReal.ofReal_add h1 (mul_nonneg (Nat.cast_nonneg _) h2),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, tsum_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ncard_eq_toFinset_card _ hfin]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : K₁ * (Real.log (8 * R / ℓ₀) + 1) ≤
          max K₁ K₂ * (Real.log (8 * R / ℓ₀) + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hlog])
      have h2 : (γ.ancestry.ncard : ℝ) * K₂ ≤ max K₁ K₂ * γ.ancestry.ncard := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
      have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hPx
      refine le_trans (le_of_eq ?_) (h3.trans_eq ?_)
      · ring
      · ring

end IsotropicDrift.Construction

end
