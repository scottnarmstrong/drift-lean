/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import PDEFoundation.Measure.BallVolume
import IsotropicDrift.Proofs.InstallProfile.Averaging
import IsotropicDrift.Proofs.InstallProfile.Components
import IsotropicDrift.Proofs.InstallProfile.Integrals
import IsotropicDrift.Proofs.InstallProfile.Norms
import IsotropicDrift.Proofs.InstallProfile.Profile

/-!
# The new components in the primitive

The contribution of the components of `W_A` lying in `B_{1.51 r̃_α}(x_α)` for a candidate
`α` of the group (Section 13). They are covered by balls of radius `r̃_α/400`,
to which the local current bounds apply.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem installProfile_root_mul {A : ℝ} (hA : 0 ≤ A) {q : ℝ} (hq : 0 < q) (v : ℝ≥0∞) :
    (ENNReal.ofReal (A ^ q) * v) ^ (1 / q) = ENNReal.ofReal A * v ^ (1 / q) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg hA hq.le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

private theorem installProfile_volume_root (z : Vec d) {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    volume (eBall z a) ^ (1 / q) =
      ENNReal.ofReal ((a ^ d) ^ (1 / q) *
        (volume (euclideanBall (0 : Vec d) 1)).toReal ^ (1 / q)) := by
  have hVt : volume (euclideanBall (0 : Vec d) 1) ≠ ⊤ :=
    volume_euclideanBall_ne_top _ zero_le_one
  have h1q : 0 ≤ 1 / q := by positivity
  rw [installProfile_volume_eBall z ha, ENNReal.mul_rpow_of_nonneg _ _ h1q,
    ENNReal.ofReal_rpow_of_nonneg (pow_nonneg ha.le d) h1q,
    ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg ha.le d) _),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1q, ENNReal.ofReal_toReal hVt]

/-- **The new components** of one candidate (Section 13). -/
theorem installProfile_new (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : RepairCtx d) (n : ℕ) (γ : GroupBall d),
      γ.ancestry.Finite → (groupCores γ).Finite →
      0 ≤ c.p.K.cShell → (∀ co ∈ groupCores γ, 0 ≤ co.radius) →
      (∀ α ∈ γ.ancestry, 0 < α.radius) →
      (∀ co ∈ groupCores γ, ∃ α ∈ γ.ancestry,
        vecEuclideanNorm (co.center - α.center) ≤ α.radius) →
      (∀ α ∈ γ.ancestry, 20 * α.radius ≤ γ.radius ∧
        vecEuclideanNorm (α.center - γ.center) ≤ γ.radius) →
      (∀ α ∈ γ.ancestry, ∀ β ∈ γ.ancestry, α ≠ β →
        6 * (α.radius + β.radius) ≤ vecEuclideanNorm (α.center - β.center)) →
      ∀ x : Vec d, (∀ α ∈ γ.ancestry, 1.5 * α.radius ≤ vecEuclideanNorm (x - α.center)) →
      ∀ ℓm : ℝ, ∀ α ∈ γ.ancestry, ℓm ≤ α.radius / 400 →
      ∀ U W : Set (Vec d), MeasurableSet U → IsOpen U → IsOpen W →
      eBall α.center (1.10 * α.radius) ⊆ U →
      ∀ G G' : Vec d → ℝ≥0∞, Measurable G → Measurable G' → ∀ M₁ M₂ Λs : ℝ,
      0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ Λs →
      (∀ (y : Vec d) (ℓ : ℝ), ℓm ≤ ℓ →
        (∀ β ∈ γ.ancestry, 16 * ℓ ≤ vecEuclideanNorm (y - β.center) - 1.05 * β.radius) →
        eBall y (8 * ℓ) ⊆ eBall γ.center (1.8 * γ.radius) →
        ∫⁻ z in eBall y (2 * ℓ) \ U, G z ^ (2 : ℝ) ≤
          ENNReal.ofReal ((M₁ * c.profile n γ y / ℓ) ^ (2 : ℝ)) *
            volume (eBall y (2 * ℓ))) →
      (∀ (y : Vec d) (ℓ : ℝ), ℓm ≤ ℓ →
        (∀ β ∈ γ.ancestry, 16 * ℓ ≤ vecEuclideanNorm (y - β.center) - 1.05 * β.radius) →
        eBall y (8 * ℓ) ⊆ eBall γ.center (1.8 * γ.radius) →
        ∫⁻ z in eBall y ℓ \ U, G z ^ (2 * (d : ℝ)) ≤
          ENNReal.ofReal ((M₂ * c.profile n γ y / ℓ) ^ (2 * (d : ℝ))) *
            volume (eBall y ℓ)) →
      (∀ 𝒞 ⊆ components W, ∫⁻ y in ⋃₀ 𝒞, G' y ^ (2 : ℝ) ≤
        ENNReal.ofReal (Λs ^ (2 : ℝ)) * ∫⁻ y in ⋃₀ 𝒞 \ U, G y ^ (2 : ℝ)) →
      (∀ 𝒞 ⊆ components W, ∫⁻ y in ⋃₀ 𝒞, G' y ^ (2 * (d : ℝ)) ≤
        ENNReal.ofReal (Λs ^ (2 * (d : ℝ))) *
          ∫⁻ y in ⋃₀ 𝒞 \ U, G y ^ (2 * (d : ℝ))) →
      ∀ 𝒜 ⊆ components W, (∀ C ∈ 𝒜, C ⊆ eBall α.center (1.51 * α.radius)) →
        ∫⁻ y in ⋃₀ 𝒜, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ))) * G' y ≤
          ENNReal.ofReal (K * Λs * (M₁ + M₂) * c.profile n γ x) := by
  obtain ⟨KH, hKH, hold⟩ := installProfile_holder_kernel (d := d) (by omega)
  let V := volume (euclideanBall (0 : Vec d) 1)
  have hVt : V ≠ ⊤ := volume_euclideanBall_ne_top _ zero_le_one
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d : (0 : ℝ) < 2 * d := by linarith only [hdr]
  let Vr : ℝ := V.toReal ^ (1 / (2 * (d : ℝ)))
  have hVr : 0 ≤ Vr := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let K₂ : ℝ := KH * Vr * 1600 * 208 ^ (d - 2)
  let K₁ : ℝ := 2 ^ (d - 1) * 400 * 52 ^ (d - 2) * Real.sqrt (2 ^ d * 3.02 ^ d) * V.toReal
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₁ : 0 ≤ K₁ := by
    have : 0 ≤ V.toReal := ENNReal.toReal_nonneg
    positivity
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
  intro c n γ hfin hcfin hcS hcor hαpos hcos hαR hiso x hxα ℓm α hα hℓm U W hUm hUo hW
    hU110 G G' hG hG' M₁ M₂ Λs hM₁ hM₂ hΛs hloc2 hlocd hsum2 hsumd 𝒜 h𝒜 h𝒜sub
  let ρ := α.radius
  have hρ : 0 < ρ := hαpos α hα
  let s : ℝ := ρ / 400
  have hs : 0 < s := by positivity
  let D := vecEuclideanNorm (x - α.center)
  have hD : 1.5 * ρ ≤ D := hxα α hα
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have htri (a b e : Vec d) : vecEuclideanNorm (a - e) ≤
      vecEuclideanNorm (a - b) + vecEuclideanNorm (b - e) := by
    have h := vecEuclideanNorm_add_le (a - b) (b - e)
    rwa [sub_add_sub_cancel] at h
  have hPpos (y : Vec d) : 0 ≤ c.profile n γ y :=
    installProfile_profile_nonneg c n hcfin hfin hcS hcor (fun β hβ => (hαpos β hβ).le) y
  let h : Vec d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)))
  have hhm : Measurable h :=
    ((installProfile_measurable_dist x).pow_const _).ennreal_ofReal
  -- the annulus and its neighbourhood
  let A : Set (Vec d) := eBall α.center (1.51 * ρ) \ U
  let N : Set (Vec d) := eBall α.center (1.52 * ρ) \ closedEBall α.center (1.09 * ρ)
  have hNm : MeasurableSet N :=
    (installProfile_measurableSet_eBall _ _).diff
      (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
  have hAN : ∀ z ∈ A, eBall z s ⊆ N := by
    intro z hz y hy
    have hz1 : vecEuclideanNorm (z - α.center) < 1.51 * ρ := hz.1
    have hz2 : 1.10 * ρ ≤ vecEuclideanNorm (z - α.center) :=
      not_lt.mp fun h => hz.2 (hU110 h)
    change vecEuclideanNorm (y - z) < ρ / 400 at hy
    have h1 := htri y z α.center
    have h2 := htri z y α.center
    rw [vecEuclideanNorm_sub_comm z y] at h2
    refine ⟨?_, fun h => ?_⟩
    · change vecEuclideanNorm (y - α.center) < 1.52 * ρ
      linarith only [h1, hz1, hy, hρ]
    · change vecEuclideanNorm (y - α.center) ≤ 1.09 * ρ at h
      linarith only [h, h2, hz2, hy, hρ]
  have hNvol : volume N ≤ volume (eBall α.center (2 * ρ)) := by
    refine measure_mono (sdiff_subset.trans fun y hy => ?_)
    exact (show vecEuclideanNorm (y - α.center) < 1.52 * ρ from hy).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) hρ.le)
  -- the geometry of a point of the neighbourhood
  have hNr : ∀ y ∈ N, ∀ β ∈ γ.ancestry,
      0.04 * ρ ≤ vecEuclideanNorm (y - β.center) - 1.05 * β.radius := by
    intro y hy β hβ
    have hy1 : vecEuclideanNorm (y - α.center) < 1.52 * ρ := hy.1
    have hy2 : 1.09 * ρ < vecEuclideanNorm (y - α.center) := not_le.mp hy.2
    by_cases he : α = β
    · rw [← he]
      change 0.04 * ρ ≤ vecEuclideanNorm (y - α.center) - 1.05 * ρ
      linarith only [hy2]
    · have h1 := hiso α hα β hβ he
      have h2 := htri α.center y β.center
      rw [vecEuclideanNorm_sub_comm α.center y] at h2
      change 6 * (ρ + β.radius) ≤ _ at h1
      linarith only [h1, h2, hy1, hρ, hαpos β hβ]
  have hNball : ∀ y ∈ N, eBall y (8 * s) ⊆ eBall γ.center (1.8 * γ.radius) := by
    intro y hy z hz
    have hy1 : vecEuclideanNorm (y - α.center) < 1.52 * ρ := hy.1
    change vecEuclideanNorm (z - y) < 8 * (ρ / 400) at hz
    change vecEuclideanNorm (z - γ.center) < 1.8 * γ.radius
    obtain ⟨h20, hcen⟩ := hαR α hα
    change 20 * ρ ≤ γ.radius at h20
    have h1 := htri z y γ.center
    have h2 := htri y α.center γ.center
    linarith only [h1, h2, hz, hy1, h20, hcen, hρ]
  -- the profile on the neighbourhood
  let k : ℝ := 52 * max 1 (D / ρ)
  have hk : 1 ≤ k := by
    have h := le_max_left (1 : ℝ) (D / ρ)
    simp only [k]
    linarith only [h]
  let Pm : ℝ := k ^ (d - 2) * c.profile n γ x
  have hPm : 0 ≤ Pm := mul_nonneg (pow_nonneg (zero_le_one.trans hk) _) (hPpos x)
  have hP : ∀ y ∈ N, c.profile n γ y ≤ Pm := by
    intro y hy
    have hy1 : vecEuclideanNorm (y - α.center) < 1.52 * ρ := hy.1
    have hcmp (e : Vec d) (he : 0.04 * ρ ≤ vecEuclideanNorm (y - e)) :
        vecEuclideanNorm (x - e) ≤ k * vecEuclideanNorm (y - e) := by
      have h1 := htri x y e
      have h2 := htri x α.center y
      rw [vecEuclideanNorm_sub_comm α.center y] at h2
      have h3 : vecEuclideanNorm (x - y) ≤ 2.02 * D := by
        change vecEuclideanNorm (x - y) ≤ D + vecEuclideanNorm (y - α.center) at h2
        linarith only [h2, hy1, hD, hD0]
      let m := max 1 (D / ρ)
      have hm1 : 1 ≤ m := le_max_left _ _
      have hmD : D ≤ m * ρ := (div_le_iff₀ hρ).mp (le_max_right 1 (D / ρ))
      have h4 : m * (0.04 * ρ) ≤ m * vecEuclideanNorm (y - e) :=
        mul_le_mul_of_nonneg_left he (zero_le_one.trans hm1)
      have h5 : 1 * vecEuclideanNorm (y - e) ≤ m * vecEuclideanNorm (y - e) :=
        mul_le_mul_of_nonneg_right hm1 (vecEuclideanNorm_nonneg _)
      have h6 : 0 ≤ m * vecEuclideanNorm (y - e) :=
        mul_nonneg (zero_le_one.trans hm1) (vecEuclideanNorm_nonneg _)
      change _ ≤ 52 * m * _
      rw [mul_assoc]
      linarith only [h1, h3, hmD, h4, h5, h6]
    have hxe (co : CoreBall d) (hco : co ∈ groupCores γ) :
        0 < vecEuclideanNorm (x - co.center) := by
      obtain ⟨β, hβ, h⟩ := hcos co hco
      have h1 := htri x co.center β.center
      linarith only [h1, h, hxα β hβ, hαpos β hβ]
    refine installProfile_profile_compare c n hcfin hfin hcS hcor
      (fun β hβ => (hαpos β hβ).le) hk (fun co hco => ⟨hxe co hco, hcmp _ ?_⟩)
      (fun β hβ => ⟨by linarith only [hxα β hβ, hαpos β hβ], hcmp _ ?_⟩)
    · obtain ⟨β, hβ, h⟩ := hcos co hco
      have h1 := htri y co.center β.center
      have h2 := hNr y hy β hβ
      linarith only [h, h1, h2, hαpos β hβ]
    · have h2 := hNr y hy β hβ
      linarith only [h2, hαpos β hβ]
  have hr16 : ∀ y ∈ N, ∀ β ∈ γ.ancestry,
      16 * s ≤ vecEuclideanNorm (y - β.center) - 1.05 * β.radius := by
    intro y hy β hβ
    refine le_trans (le_of_eq ?_) (hNr y hy β hβ)
    simp only [s]
    ring
  -- the union of the new components
  obtain ⟨_, _, hopen, _⟩ := installProfile_components_facts hW h𝒜
  have hsubball : ⋃₀ 𝒜 ⊆ eBall α.center (1.51 * ρ) := sUnion_subset h𝒜sub
  have hsubA : ⋃₀ 𝒜 \ U ⊆ A := sdiff_subset_sdiff_left hsubball
  have hAm : MeasurableSet A := (installProfile_measurableSet_eBall _ _).diff hUm
  have h151 : 0 < 1.51 * ρ := by positivity
  have h2ρ : 0 < 2 * ρ := by positivity
  have hBs0 : volume (eBall (0 : Vec d) s) ≠ 0 := (installProfile_volume_eBall_pos _ hs).ne'
  have hBst : volume (eBall (0 : Vec d) s) ≠ ⊤ := installProfile_volume_eBall_ne_top _ hs
  have hBs (y : Vec d) : volume (eBall y s) = volume (eBall (0 : Vec d) s) := by
    rw [installProfile_volume_eBall y hs, installProfile_volume_eBall 0 hs]
  have hKle₁ : K₁ ≤ max K₁ K₂ := le_max_left _ _
  have hKle₂ : K₂ ≤ max K₁ K₂ := le_max_right _ _
  have hfinal (T : ℝ) (hT : T ≤ max K₁ K₂ * Λs * (M₁ + M₂) * c.profile n γ x) :
      ENNReal.ofReal T ≤
        ENNReal.ofReal (max K₁ K₂ * Λs * (M₁ + M₂) * c.profile n γ x) :=
    ENNReal.ofReal_le_ofReal hT
  by_cases hcase : D ≤ 4 * ρ
  · -- Hölder's inequality and the `L^{2d}` bound
    have hPm4 : Pm ≤ 208 ^ (d - 2) * c.profile n γ x := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hk) ?_ _)
        (hPpos x)
      have h : max 1 (D / ρ) ≤ 4 := max_le (by norm_num) ((div_le_iff₀ hρ).mpr hcase)
      simp only [k]
      linarith only [h]
    let Q : ℝ := M₂ * Pm / s
    have hQ : 0 ≤ Q := div_nonneg (mul_nonneg hM₂ hPm) hs.le
    have hAint : ∫⁻ z in A, G z ^ (2 * (d : ℝ)) ≤
        ENNReal.ofReal (Q ^ (2 * (d : ℝ))) * volume N := by
      have h := installProfile_average_fixed (ρ := s) hs (A := A) (N := N) hNm hAN
        (hG.pow_const (2 * (d : ℝ)))
        (M := ENNReal.ofReal (Q ^ (2 * (d : ℝ))) * volume (eBall (0 : Vec d) s))
        (fun y hy => by
          have hsub : A ∩ eBall y s ⊆ eBall y s \ U := fun z hz => ⟨hz.2, hz.1.2⟩
          refine (lintegral_mono_set hsub).trans
            ((hlocd y s hℓm (hr16 y hy) (hNball y hy)).trans ?_)
          rw [hBs]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
            (div_nonneg (mul_nonneg hM₂ (hPpos y)) hs.le)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hP y hy) hM₂) hs.le)
            h2d.le)) _)
      refine h.trans (le_of_eq ?_)
      rw [mul_right_comm, mul_comm (volume (eBall (0 : Vec d) s))⁻¹, mul_assoc _ _ _⁻¹,
        ENNReal.mul_inv_cancel hBs0 hBst, mul_one]
    have hroot : (∫⁻ z in ⋃₀ 𝒜, G' z ^ (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
        ENNReal.ofReal (Λs * (Q * (Real.sqrt (2 * ρ) * Vr))) := by
      have h1 := (hsumd 𝒜 h𝒜).trans (mul_le_mul_right ((lintegral_mono_set hsubA).trans
        (hAint.trans (mul_le_mul_right hNvol _))) _)
      refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans (le_of_eq ?_)
      rw [installProfile_root_mul hΛs h2d, installProfile_root_mul hQ h2d,
        installProfile_volume_root _ h2ρ h2d, ← ENNReal.ofReal_mul hQ,
        ← ENNReal.ofReal_mul hΛs]
      congr 4
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2ρ.le]
      congr 1
      field_simp
    have h6 : 0 < 6 * ρ := by positivity
    have hsub6 : ⋃₀ 𝒜 ⊆ eBall x (6 * ρ) := by
      intro z hz
      have hz1 : vecEuclideanNorm (z - α.center) < 1.51 * ρ := hsubball hz
      change vecEuclideanNorm (z - x) < 6 * ρ
      have h1 := htri z α.center x
      rw [vecEuclideanNorm_sub_comm α.center x] at h1
      change vecEuclideanNorm (z - x) ≤ vecEuclideanNorm (z - α.center) + D at h1
      linarith only [h1, hz1, hcase, hρ]
    have hH := hold x (6 * ρ) h6 (⋃₀ 𝒜) hsub6 G' hG'.aemeasurable
    refine (hH.trans (mul_le_mul_right hroot _)).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hKH (Real.sqrt_nonneg _))]
    refine hfinal _ ?_
    have hsq : Real.sqrt (6 * ρ) * Real.sqrt (2 * ρ) ≤ 4 * ρ := by
      rw [← Real.sqrt_mul h6.le]
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      have := sq_nonneg ρ
      linarith only [this]
    have hQs : Q = 400 * (M₂ * Pm) / ρ := by
      simp only [Q, s]
      field_simp
    have e : KH * Real.sqrt (6 * ρ) * (Λs * (Q * (Real.sqrt (2 * ρ) * Vr))) =
        (KH * Vr * Λs * Q) * (Real.sqrt (6 * ρ) * Real.sqrt (2 * ρ)) := by ring
    rw [e]
    have h0 : 0 ≤ KH * Vr * Λs * Q :=
      mul_nonneg (mul_nonneg (mul_nonneg hKH hVr) hΛs) hQ
    refine (mul_le_mul_of_nonneg_left hsq h0).trans ?_
    have e2 : KH * Vr * Λs * Q * (4 * ρ) = (KH * Vr * 1600) * Λs * M₂ * Pm := by
      rw [hQs]
      have := hρ.ne'
      field_simp
      ring
    rw [e2]
    have h1 : (KH * Vr * 1600) * Λs * M₂ * Pm ≤ K₂ * Λs * M₂ * c.profile n γ x := by
      have h := mul_le_mul_of_nonneg_left hPm4
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKH hVr)
          (by norm_num : (0 : ℝ) ≤ 1600)) hΛs) hM₂)
      refine h.trans_eq ?_
      simp only [K₂]
      ring
    refine h1.trans ?_
    have h2 : K₂ * Λs * M₂ ≤ max K₁ K₂ * Λs * (M₁ + M₂) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hKle₂ hΛs) (le_add_of_nonneg_left hM₁) hM₂
        (mul_nonneg (hK₂.trans hKle₂) hΛs)
    exact mul_le_mul_of_nonneg_right h2 (hPpos x)
  · -- the Cauchy–Schwarz inequality and the `L²` bound
    have hcase' : 4 * ρ < D := not_le.mp hcase
    have hPmD : Pm = 52 ^ (d - 2) * (D / ρ) ^ (d - 2) * c.profile n γ x := by
      have h : max 1 (D / ρ) = D / ρ :=
        max_eq_right ((one_le_div hρ).mpr (by linarith only [hcase', hρ]))
      simp only [Pm, k, h, mul_pow]
    let Q : ℝ := M₁ * Pm / s
    have hQ : 0 ≤ Q := div_nonneg (mul_nonneg hM₁ hPm) hs.le
    have h2s : 0 < 2 * s := by positivity
    have hAint : ∫⁻ z in A, G z ^ (2 : ℝ) ≤
        ENNReal.ofReal (Q ^ (2 : ℝ) * 2 ^ d) * volume N := by
      have h := installProfile_average_fixed (ρ := s) hs (A := A) (N := N) hNm hAN
        (hG.pow_const (2 : ℝ))
        (M := ENNReal.ofReal (Q ^ (2 : ℝ) * 2 ^ d) * volume (eBall (0 : Vec d) s))
        (fun y hy => by
          have hsub : A ∩ eBall y s ⊆ eBall y (2 * s) \ U := fun z hz =>
            ⟨(show vecEuclideanNorm (z - y) < s from hz.2).trans_le
              (by linarith only [hs]), hz.1.2⟩
          refine (lintegral_mono_set hsub).trans
            ((hloc2 y s hℓm (hr16 y hy) (hNball y hy)).trans ?_)
          rw [installProfile_volume_eBall_mul y hs two_pos, hBs, ← mul_assoc,
            ENNReal.ofReal_mul (Real.rpow_nonneg hQ _)]
          refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (div_nonneg (mul_nonneg hM₁ (hPpos y)) hs.le)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hP y hy) hM₁)
                hs.le) zero_le_two)) _) _)
      refine h.trans (le_of_eq ?_)
      rw [mul_right_comm, mul_comm (volume (eBall (0 : Vec d) s))⁻¹, mul_assoc _ _ _⁻¹,
        ENNReal.mul_inv_cancel hBs0 hBst, mul_one]
    have hQ2 : Q ^ (2 : ℝ) * 2 ^ d = (Q * Real.sqrt (2 ^ d)) ^ (2 : ℝ) := by
      rw [Real.rpow_two, Real.rpow_two, mul_pow, Real.sq_sqrt (by positivity)]
    have hQr : 0 ≤ Q * Real.sqrt (2 ^ d) := mul_nonneg hQ (Real.sqrt_nonneg _)
    have hroot : (∫⁻ z in ⋃₀ 𝒜, G' z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal Λs * (ENNReal.ofReal (Q * Real.sqrt (2 ^ d)) *
          volume (eBall α.center (2 * ρ)) ^ (1 / 2 : ℝ)) := by
      have h1 := (hsum2 𝒜 h𝒜).trans (mul_le_mul_right ((lintegral_mono_set hsubA).trans
        (hAint.trans (mul_le_mul_right hNvol _))) _)
      refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
      rw [installProfile_root_mul hΛs two_pos, hQ2, installProfile_root_mul hQr two_pos]
    let h₀ : ℝ := (D / 2) ^ (1 - (d : ℝ))
    have hh₀ : 0 ≤ h₀ := Real.rpow_nonneg (by positivity) _
    have hh : ∀ z ∈ ⋃₀ 𝒜, h z ≤ ENNReal.ofReal h₀ := by
      intro z hz
      have hz1 : vecEuclideanNorm (z - α.center) < 1.51 * ρ := hsubball hz
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) ?_
        (by linarith only [hdr]))
      have h1 := htri x z α.center
      change D ≤ vecEuclideanNorm (x - z) + vecEuclideanNorm (z - α.center) at h1
      linarith only [h1, hz1, hcase', hρ]
    have hmain : ∫⁻ y in ⋃₀ 𝒜, h y * G' y ≤
        ENNReal.ofReal h₀ * (volume (eBall α.center (1.51 * ρ)) ^ (1 / 2 : ℝ) *
          (∫⁻ z in ⋃₀ 𝒜, G' z ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
      refine (setLIntegral_mono (g := fun z => ENNReal.ofReal h₀ * G' z) (hG'.const_mul _)
        (fun z hz => mul_le_mul_left (hh z hz) _)).trans ?_
      rw [lintegral_const_mul _ hG']
      refine mul_le_mul_right ((installProfile_cauchy_schwarz hG'.aemeasurable).trans ?_) _
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (measure_mono hsubball) (by norm_num)) _
    refine (hmain.trans (mul_le_mul_right (mul_le_mul_right hroot _) _)).trans ?_
    rw [installProfile_volume_root α.center h151 two_pos,
      installProfile_volume_root α.center h2ρ two_pos]
    let a : ℝ := ((1.51 * ρ) ^ d) ^ (1 / 2 : ℝ) * V.toReal ^ (1 / 2 : ℝ)
    let b : ℝ := ((2 * ρ) ^ d) ^ (1 / 2 : ℝ) * V.toReal ^ (1 / 2 : ℝ)
    have ha : 0 ≤ a := mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    change ENNReal.ofReal h₀ * (ENNReal.ofReal a * (ENNReal.ofReal Λs *
      (ENNReal.ofReal (Q * Real.sqrt (2 ^ d)) * ENNReal.ofReal b))) ≤ _
    rw [← ENNReal.ofReal_mul hQr, ← ENNReal.ofReal_mul hΛs, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_mul hh₀]
    refine hfinal _ ?_
    have hab : a * b ≤ Real.sqrt (3.02 ^ d) * ρ ^ d * V.toReal := by
      have hV0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
      have e : a * b = Real.sqrt ((1.51 * ρ) ^ d * (2 * ρ) ^ d) * V.toReal := by
        simp only [a, b, ← Real.sqrt_eq_rpow]
        rw [Real.sqrt_mul (by positivity)]
        have hv : Real.sqrt V.toReal * Real.sqrt V.toReal = V.toReal :=
          Real.mul_self_sqrt hV0
        calc
          _ = Real.sqrt ((1.51 * ρ) ^ d) * Real.sqrt ((2 * ρ) ^ d) *
              (Real.sqrt V.toReal * Real.sqrt V.toReal) := by ring
          _ = _ := by rw [hv]
      have e2 : (1.51 * ρ) ^ d * (2 * ρ) ^ d = 3.02 ^ d * (ρ ^ d) ^ 2 := by
        rw [← mul_pow, ← pow_mul, mul_comm d 2, pow_mul, ← mul_pow]
        congr 1
        ring
      rw [e, e2, Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg hρ.le _)]
    have hhalf : h₀ = 2 ^ (d - 1) * (D ^ (d - 1))⁻¹ := by
      have e1 : (1 : ℝ) - d = -((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        push_cast
        ring
      simp only [h₀]
      rw [e1, Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div,
        div_eq_mul_inv]
    have hpow : (D ^ (d - 1))⁻¹ * (D / ρ) ^ (d - 2) * ρ ^ d / s ≤ 400 * (1 / 4) := by
      obtain ⟨m, hm⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
      have e1 : d - 1 = m + 1 := by omega
      have e2 : d - 2 = m := by omega
      have e : (D ^ (d - 1))⁻¹ * (D / ρ) ^ (d - 2) * ρ ^ d / s = 400 * (ρ / D) := by
        rw [e1, e2, show ρ ^ d = ρ ^ (m + 2) by rw [← hm], div_pow, pow_succ D,
          pow_add ρ m 2]
        have := hρ.ne'
        have := hD0.ne'
        simp only [s]
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_le_div_iff₀ hD0 (by norm_num)]
      linarith only [hcase']
    have hX : 0 ≤ 2 ^ (d - 1) * 52 ^ (d - 2) * Real.sqrt (2 ^ d * 3.02 ^ d) * V.toReal *
        Λs * M₁ * c.profile n γ x := by
      have hV0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hV0) hΛs) hM₁)
        (hPpos x)
    have hstep : h₀ * (a * (Λs * (Q * Real.sqrt (2 ^ d) * b))) ≤
        K₁ * Λs * M₁ * c.profile n γ x := by
      have e : h₀ * (a * (Λs * (Q * Real.sqrt (2 ^ d) * b))) =
          (h₀ * Λs * Q * Real.sqrt (2 ^ d)) * (a * b) := by ring
      rw [e]
      have h0 : 0 ≤ h₀ * Λs * Q * Real.sqrt (2 ^ d) :=
        mul_nonneg (mul_nonneg (mul_nonneg hh₀ hΛs) hQ) (Real.sqrt_nonneg _)
      refine (mul_le_mul_of_nonneg_left hab h0).trans ?_
      have e2 : (h₀ * Λs * Q * Real.sqrt (2 ^ d)) *
            (Real.sqrt (3.02 ^ d) * ρ ^ d * V.toReal) =
          (2 ^ (d - 1) * 52 ^ (d - 2) * Real.sqrt (2 ^ d * 3.02 ^ d) * V.toReal *
            Λs * M₁ * c.profile n γ x) *
            ((D ^ (d - 1))⁻¹ * (D / ρ) ^ (d - 2) * ρ ^ d / s) := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ d), hhalf]
        simp only [Q, hPmD]
        ring
      rw [e2]
      refine (mul_le_mul_of_nonneg_left hpow hX).trans ?_
      have h4 : K₁ * Λs * M₁ * c.profile n γ x =
          (2 ^ (d - 1) * 52 ^ (d - 2) * Real.sqrt (2 ^ d * 3.02 ^ d) * V.toReal *
            Λs * M₁ * c.profile n γ x) * 400 := by
        simp only [K₁]
        ring
      rw [h4]
      exact mul_le_mul_of_nonneg_left (by norm_num) hX
    refine hstep.trans ?_
    have h2 : K₁ * Λs * M₁ ≤ max K₁ K₂ * Λs * (M₁ + M₂) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hKle₁ hΛs) (le_add_of_nonneg_right hM₂) hM₁
        (mul_nonneg (hK₁.trans hKle₁) hΛs)
    exact mul_le_mul_of_nonneg_right h2 (hPpos x)

end IsotropicDrift.Construction

end
