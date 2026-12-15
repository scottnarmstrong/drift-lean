/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import PDEFoundation.Measure.BallVolume
import IsotropicDrift.Proofs.InstallProfile.Components
import IsotropicDrift.Proofs.InstallProfile.FarField
import IsotropicDrift.Proofs.InstallProfile.Integrals
import IsotropicDrift.Proofs.InstallProfile.NewField
import IsotropicDrift.Proofs.InstallProfile.Norms
import IsotropicDrift.Proofs.InstallProfile.Profile

/-!
# The three contributions to the primitive

The splitting `e.rep.split` (Section 13) into near field, far field with
the distant old components, and new components, and the sum of their bounds,
for an abstract current `J`, swept current `J'`, removed set `U` and sweep set `W`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **The bound of `e.rep.split`** (Section 13):
`∫_B |x - y|^{1-d} |J'| ≤ K (1 + Λ_s) (M₁ + M₂) (log(8R/ℓ₀) + 1 + #γ) 𝒫_γ(x)`,
`ℓ₀ = 1000 ℓ_min`. Here `J'` is dominated off `W` by `1_{U^c} J`, the current satisfies the
local bounds with constants `M₁`, `M₂`, and every component of `W` is either small or lies in
`B_{1.51 r̃_α}(x_α)` for a candidate `α`. -/
theorem installProfile_split (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : RepairCtx d) (n : ℕ) (γ : GroupBall d),
      γ.ancestry.Finite → γ.ancestry.Nonempty → (groupCores γ).Finite →
      0 ≤ c.p.K.cShell → (∀ co ∈ groupCores γ, 0 ≤ co.radius) →
      (∀ α ∈ γ.ancestry, 0 < α.radius) →
      (∀ co ∈ groupCores γ, ∃ α ∈ γ.ancestry,
        vecEuclideanNorm (co.center - α.center) ≤ α.radius) →
      (∀ α ∈ γ.ancestry, 20 * α.radius ≤ γ.radius ∧
        vecEuclideanNorm (α.center - γ.center) ≤ γ.radius) →
      (∀ α ∈ γ.ancestry, ∀ β ∈ γ.ancestry, α ≠ β →
        6 * (α.radius + β.radius) ≤ vecEuclideanNorm (α.center - β.center)) →
      ∀ x : Vec d, x ∈ eBall γ.center (1.49 * γ.radius) →
      (∀ α ∈ γ.ancestry, 1.5 * α.radius ≤ vecEuclideanNorm (x - α.center)) →
      ∀ ℓm : ℝ, 0 < ℓm → (∀ α ∈ γ.ancestry, 1000000 * ℓm ≤ α.radius) →
      ∀ U W : Set (Vec d), IsOpen U → IsOpen W →
      (∀ α ∈ γ.ancestry, eBall α.center (1.10 * α.radius) ⊆ U) →
      ∀ J J' : Vec d → Vec d,
      AEMeasurable (fun y => ‖vecEuclideanNorm (J y)‖ₑ)
        (volume.restrict (eBall γ.center (1.8 * γ.radius))) →
      AEMeasurable (fun y => ‖vecEuclideanNorm (J' y)‖ₑ)
        (volume.restrict (eBall γ.center (1.8 * γ.radius))) →
      (∀ᵐ y ∂(volume : Measure (Vec d)), y ∈ eBall γ.center (1.50 * γ.radius) → y ∉ W →
        ‖vecEuclideanNorm (J' y)‖ₑ ≤
          Uᶜ.indicator (fun z => ‖vecEuclideanNorm (J z)‖ₑ) y) →
      ∀ M₁ M₂ Λs : ℝ, 0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ Λs →
      (∀ (y : Vec d) (ℓ : ℝ), ℓm ≤ ℓ →
        (∀ β ∈ γ.ancestry, 16 * ℓ ≤ vecEuclideanNorm (y - β.center) - 1.05 * β.radius) →
        eBall y (8 * ℓ) ⊆ eBall γ.center (1.8 * γ.radius) →
        ∫⁻ z in eBall y (2 * ℓ) \ U, ‖vecEuclideanNorm (J z)‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal ((M₁ * c.profile n γ y / ℓ) ^ (2 : ℝ)) *
            volume (eBall y (2 * ℓ))) →
      (∀ (y : Vec d) (ℓ : ℝ), ℓm ≤ ℓ →
        (∀ β ∈ γ.ancestry, 16 * ℓ ≤ vecEuclideanNorm (y - β.center) - 1.05 * β.radius) →
        eBall y (8 * ℓ) ⊆ eBall γ.center (1.8 * γ.radius) →
        ∫⁻ z in eBall y ℓ \ U, ‖vecEuclideanNorm (J z)‖ₑ ^ (2 * (d : ℝ)) ≤
          ENNReal.ofReal ((M₂ * c.profile n γ y / ℓ) ^ (2 * (d : ℝ))) *
            volume (eBall y ℓ)) →
      (∀ C ∈ components W,
        ∫⁻ z in C, ‖vecEuclideanNorm (J' z)‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (Λs ^ (2 : ℝ)) *
            ∫⁻ z in C \ U, ‖vecEuclideanNorm (J z)‖ₑ ^ (2 : ℝ)) →
      (∀ C ∈ components W,
        ∫⁻ z in C, ‖vecEuclideanNorm (J' z)‖ₑ ^ (2 * (d : ℝ)) ≤
          ENNReal.ofReal (Λs ^ (2 * (d : ℝ))) *
            ∫⁻ z in C \ U, ‖vecEuclideanNorm (J z)‖ₑ ^ (2 * (d : ℝ))) →
      (∀ C ∈ components W, C ⊆ eBall γ.center (1.51 * γ.radius) ∧
        ((∀ w ∈ C, ∀ w' ∈ C, vecEuclideanNorm (w - w') ≤ ℓm / 100) ∨
          ∃ α ∈ γ.ancestry, C ⊆ eBall α.center (1.51 * α.radius))) →
      ∫⁻ y in eBall γ.center (1.50 * γ.radius),
          ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ))) *
            ‖vecEuclideanNorm (J' y)‖ₑ ≤
        ENNReal.ofReal (K * (1 + Λs) * (M₁ + M₂) *
          (Real.log (8 * γ.radius / (1000 * ℓm)) + 1 + γ.ancestry.ncard) *
            c.profile n γ x) := by
  obtain ⟨Kn, hKn, hnear⟩ := installProfile_near hd
  obtain ⟨Kf, hKf, hfar⟩ := installProfile_far hd
  obtain ⟨Kw, hKw, hnew⟩ := installProfile_new hd
  refine ⟨Kn + Kf + Kw, add_nonneg (add_nonneg hKn hKf) hKw, ?_⟩
  intro c n γ hfin hne hcfin hcS hcor hαpos hcos hαR hiso x hx hxα ℓm hℓm hℓα U W hU hW
    hU110 J J' hJ hJ' hoff M₁ M₂ Λs hM₁ hM₂ hΛs hloc2 hlocd hc2 hcd hcomp
  let R := γ.radius
  let B' := eBall γ.center (1.8 * R)
  obtain ⟨α₀, hα₀⟩ := hne
  have hR : 0 < R := by
    have h := (hαR α₀ hα₀).1
    change 20 * α₀.radius ≤ R at h
    linarith only [h, hαpos α₀ hα₀]
  have htri (a b e : Vec d) : vecEuclideanNorm (a - e) ≤
      vecEuclideanNorm (a - b) + vecEuclideanNorm (b - e) := by
    have h := vecEuclideanNorm_add_le (a - b) (b - e)
    rwa [sub_add_sub_cancel] at h
  have hP : 0 ≤ c.profile n γ x :=
    installProfile_profile_nonneg c n hcfin hfin hcS hcor (fun α hα => (hαpos α hα).le) x
  -- measurable representatives
  let G := hJ.mk _
  let G' := hJ'.mk _
  have hG : Measurable G := hJ.measurable_mk
  have hG' : Measurable G' := hJ'.measurable_mk
  have hGint (S : Set (Vec d)) (hS : S ⊆ B') (q : ℝ) :
      ∫⁻ z in S, G z ^ q = ∫⁻ z in S, ‖vecEuclideanNorm (J z)‖ₑ ^ q := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hS) hJ.ae_eq_mk] with z hz
    rw [show G z = ‖vecEuclideanNorm (J z)‖ₑ from hz.symm]
  have hGint' (S : Set (Vec d)) (hS : S ⊆ B') (q : ℝ) :
      ∫⁻ z in S, G' z ^ q = ∫⁻ z in S, ‖vecEuclideanNorm (J' z)‖ₑ ^ q := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hS) hJ'.ae_eq_mk] with z hz
    rw [show G' z = ‖vecEuclideanNorm (J' z)‖ₑ from hz.symm]
  have hCB' : ∀ C ∈ components W, C ⊆ B' := fun C hC =>
    (hcomp C hC).1.trans fun y hy => (show vecEuclideanNorm (y - γ.center) < 1.51 * R
      from hy).trans_le (mul_le_mul_of_nonneg_right (by norm_num) hR.le)
  have hsum (q : ℝ) (M : ℝ≥0∞) (h : ∀ C ∈ components W,
      ∫⁻ z in C, ‖vecEuclideanNorm (J' z)‖ₑ ^ q ≤
        M * ∫⁻ z in C \ U, ‖vecEuclideanNorm (J z)‖ₑ ^ q) :
      ∀ 𝒞 ⊆ components W, ∫⁻ y in ⋃₀ 𝒞, G' y ^ q ≤
        M * ∫⁻ y in ⋃₀ 𝒞 \ U, G y ^ q := by
    intro 𝒞 h𝒞
    refine installProfile_component_sum hW hU h𝒞 (G := fun y => G y ^ q) (fun C hC => ?_)
    rw [hGint' C (hCB' C hC), hGint (C \ U) (sdiff_subset.trans (hCB' C hC))]
    exact h C hC
  have hsum2 := hsum 2 _ hc2
  have hsumd := hsum (2 * (d : ℝ)) _ hcd
  have hGloc2 : ∀ (y : Vec d) (ℓ : ℝ), ℓm ≤ ℓ →
      (∀ β ∈ γ.ancestry, 16 * ℓ ≤ vecEuclideanNorm (y - β.center) - 1.05 * β.radius) →
      eBall y (8 * ℓ) ⊆ eBall γ.center (1.8 * γ.radius) →
      ∫⁻ z in eBall y (2 * ℓ) \ U, G z ^ (2 : ℝ) ≤
        ENNReal.ofReal ((M₁ * c.profile n γ y / ℓ) ^ (2 : ℝ)) *
          volume (eBall y (2 * ℓ)) := by
    intro y ℓ h1 h2 h3
    have hℓ : 0 < ℓ := hℓm.trans_le h1
    have hsub : eBall y (2 * ℓ) ⊆ eBall y (8 * ℓ) := fun z hz =>
      (show vecEuclideanNorm (z - y) < 2 * ℓ from hz).trans_le (by linarith only [hℓ])
    rw [hGint _ (sdiff_subset.trans (hsub.trans h3))]
    exact hloc2 y ℓ h1 h2 h3
  have hGlocd : ∀ (y : Vec d) (ℓ : ℝ), ℓm ≤ ℓ →
      (∀ β ∈ γ.ancestry, 16 * ℓ ≤ vecEuclideanNorm (y - β.center) - 1.05 * β.radius) →
      eBall y (8 * ℓ) ⊆ eBall γ.center (1.8 * γ.radius) →
      ∫⁻ z in eBall y ℓ \ U, G z ^ (2 * (d : ℝ)) ≤
        ENNReal.ofReal ((M₂ * c.profile n γ y / ℓ) ^ (2 * (d : ℝ))) *
          volume (eBall y ℓ) := by
    intro y ℓ h1 h2 h3
    have hℓ : 0 < ℓ := hℓm.trans_le h1
    have hsub : eBall y ℓ ⊆ eBall y (8 * ℓ) := fun z hz =>
      (show vecEuclideanNorm (z - y) < ℓ from hz).trans_le (by linarith only [hℓ])
    rw [hGint _ (sdiff_subset.trans (hsub.trans h3))]
    exact hlocd y ℓ h1 h2 h3
  -- the classes of components
  let ℓ₀ : ℝ := 1000 * ℓm
  have hℓ₀ : 0 < ℓ₀ := by positivity
  let small : Set (Vec d) → Prop := fun C =>
    ∀ w ∈ C, ∀ w' ∈ C, vecEuclideanNorm (w - w') ≤ ℓm / 100
  let 𝒩 : Set (Set (Vec d)) := {C ∈ components W | small C ∧ (C ∩ eBall x ℓ₀).Nonempty}
  let ℱ : Set (Set (Vec d)) := {C ∈ components W | small C ∧ ¬ (C ∩ eBall x ℓ₀).Nonempty}
  let 𝒜 : CandBall d → Set (Set (Vec d)) := fun α =>
    {C ∈ components W | C ⊆ eBall α.center (1.51 * α.radius)}
  have h𝒩 : 𝒩 ⊆ components W := fun C hC => hC.1
  have hℱ : ℱ ⊆ components W := fun C hC => hC.1
  have h𝒜 (α : CandBall d) : 𝒜 α ⊆ components W := fun C hC => hC.1
  have hNsub : ⋃₀ 𝒩 ⊆ eBall x (2 * ℓ₀) := by
    intro w hw
    obtain ⟨C, ⟨_, hsm, w₁, hw₁, hw₁x⟩, hwC⟩ := hw
    change vecEuclideanNorm (w - x) < 2 * ℓ₀
    have h1 := htri w w₁ x
    have h2 := hsm w hwC w₁ hw₁
    change vecEuclideanNorm (w₁ - x) < ℓ₀ at hw₁x
    simp only [ℓ₀] at hw₁x ⊢
    linarith only [h1, h2, hw₁x, hℓm]
  -- the near field
  have hdx (α : CandBall d) (hα : α ∈ γ.ancestry) :
      16 * (2 * ℓ₀) ≤ vecEuclideanNorm (x - α.center) - 1.05 * α.radius := by
    simp only [ℓ₀]
    linarith only [hxα α hα, hℓα α hα, hℓm]
  have hxball : eBall x (8 * (2 * ℓ₀)) ⊆ eBall γ.center (1.8 * γ.radius) := by
    intro z hz
    change vecEuclideanNorm (z - γ.center) < 1.8 * R
    change vecEuclideanNorm (z - x) < 8 * (2 * ℓ₀) at hz
    have h1 := htri z x γ.center
    have hx' : vecEuclideanNorm (x - γ.center) < 1.49 * R := hx
    have h2 := (hαR α₀ hα₀).1
    change 20 * α₀.radius ≤ R at h2
    simp only [ℓ₀] at hz
    linarith only [h1, hz, hx', h2, hℓα α₀ hα₀, hℓm, hR]
  have hnearI := hnear x ℓ₀ hℓ₀ U (⋃₀ 𝒩) G G' hG hG' M₂ (c.profile n γ x) Λs hM₂ hP hΛs
    (hGlocd x (2 * ℓ₀) (by simp only [ℓ₀]; linarith only [hℓm]) hdx hxball) hNsub
    (hsumd 𝒩 h𝒩)
  have hfarI := hfar c n γ hfin ⟨α₀, hα₀⟩ hcfin hcS hcor hαpos hcos
    (fun α hα => (hαR α hα).1) x hx hxα ℓm hℓm
    (fun α hα => by linarith only [hℓα α hα, hℓm]) U W hU.measurableSet hU hW hU110 G G' hG hG'
    M₁ Λs hM₁ hΛs hGloc2 hsum2 ℱ hℱ (fun C hC => by
      refine ⟨(hcomp C hC.1).1, hC.2.1, fun w hw => not_lt.mp fun h => hC.2.2 ⟨w, hw, ?_⟩⟩
      change vecEuclideanNorm (w - x) < ℓ₀
      rwa [vecEuclideanNorm_sub_comm])
  have hnewI (α : CandBall d) (hα : α ∈ γ.ancestry) :=
    hnew c n γ hfin hcfin hcS hcor hαpos hcos hαR hiso x hxα ℓm α hα
      (by linarith only [hℓα α hα, hℓm]) U W hU.measurableSet hU hW (hU110 α hα) G G' hG hG'
      M₁ M₂ Λs hM₁ hM₂ hΛs hGloc2 hGlocd hsum2 hsumd (𝒜 α) (h𝒜 α) (fun C hC => hC.2)
  -- the splitting
  let h : Vec d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)))
  have hhm : Measurable h :=
    ((installProfile_measurable_dist x).pow_const _).ennreal_ofReal
  let B := eBall γ.center (1.50 * R)
  have hBB' : B ⊆ B' := fun y hy => (show vecEuclideanNorm (y - γ.center) < 1.50 * R
    from hy).trans_le (mul_le_mul_of_nonneg_right (by norm_num) hR.le)
  have hsplit : ∫⁻ y in B, h y * ‖vecEuclideanNorm (J' y)‖ₑ ≤
      (∫⁻ y in B \ U, h y * G y) + ∫⁻ y in W, h y * G' y := by
    have hae : ∀ᵐ y ∂volume.restrict B, h y * ‖vecEuclideanNorm (J' y)‖ₑ ≤
        Uᶜ.indicator (fun y => h y * G y) y + W.indicator (fun y => h y * G' y) y := by
      filter_upwards [ae_restrict_of_ae hoff,
        ae_restrict_mem (installProfile_measurableSet_eBall γ.center _),
        ae_mono (Measure.restrict_mono_set volume hBB') hJ.ae_eq_mk,
        ae_mono (Measure.restrict_mono_set volume hBB') hJ'.ae_eq_mk] with y h1 h2 h3 h4
      by_cases hyW : y ∈ W
      · rw [indicator_of_mem hyW, show G' y = ‖vecEuclideanNorm (J' y)‖ₑ from h4.symm]
        exact le_add_self
      · refine le_trans ?_ le_self_add
        refine (mul_le_mul_right (h1 h2 hyW) _).trans (le_of_eq ?_)
        by_cases hyU : y ∈ Uᶜ
        · rw [indicator_of_mem hyU, indicator_of_mem hyU,
            show G y = ‖vecEuclideanNorm (J y)‖ₑ from h3.symm]
        · rw [indicator_of_notMem hyU, indicator_of_notMem hyU, mul_zero]
    refine (lintegral_mono_ae hae).trans ?_
    have hm1 : Measurable (Uᶜ.indicator fun y => h y * G y) :=
      (hhm.mul hG).indicator hU.measurableSet.compl
    rw [lintegral_add_left hm1]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [setLIntegral_indicator hU.measurableSet.compl, sdiff_eq, inter_comm]
    · rw [setLIntegral_indicator hW.measurableSet]
      exact lintegral_mono_set inter_subset_left
  have hWcover : W ⊆ ⋃₀ 𝒩 ∪ ⋃₀ ℱ ∪ ⋃ α : hfin.toFinset, ⋃₀ (𝒜 α) := by
    intro y hy
    let C := connectedComponentIn W y
    have hC : C ∈ components W := ⟨y, hy, rfl⟩
    have hyC : y ∈ C := mem_connectedComponentIn hy
    rcases (hcomp C hC).2 with hsm | ⟨α, hα, hsub⟩
    · by_cases hm : (C ∩ eBall x ℓ₀).Nonempty
      · exact Or.inl (Or.inl ⟨C, ⟨hC, hsm, hm⟩, hyC⟩)
      · exact Or.inl (Or.inr ⟨C, ⟨hC, hsm, hm⟩, hyC⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨α, hfin.mem_toFinset.mpr hα⟩, C, ⟨hC, hsub⟩, hyC⟩)
  have hBU : B \ U ⊆ (eBall x (2 * ℓ₀) \ U) ∪ (B \ (U ∪ eBall x ℓ₀)) := by
    intro y hy
    by_cases hyx : y ∈ eBall x ℓ₀
    · refine Or.inl ⟨?_, hy.2⟩
      exact (show vecEuclideanNorm (y - x) < ℓ₀ from hyx).trans_le
        (by linarith only [hℓ₀])
    · exact Or.inr ⟨hy.1, fun h => h.elim hy.2 hyx⟩
  let L : ℝ := Real.log (8 * γ.radius / (1000 * ℓm)) + 1 + γ.ancestry.ncard
  have hℓR : 1000 * ℓm ≤ 8 * R := by
    have h2 := (hαR α₀ hα₀).1
    change 20 * α₀.radius ≤ R at h2
    linarith only [h2, hℓα α₀ hα₀, hℓm, hαpos α₀ hα₀]
  have hlog : 0 ≤ Real.log (8 * γ.radius / (1000 * ℓm)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr hℓR)
  have hL1 : 1 ≤ L := by
    have h : (0 : ℝ) ≤ γ.ancestry.ncard := Nat.cast_nonneg _
    simp only [L]
    linarith only [hlog, h]
  have hncard : (γ.ancestry.ncard : ℝ) ≤ L := by
    simp only [L]
    linarith only [hlog]
  have hnewsum : ∑' α : hfin.toFinset, ∫⁻ y in ⋃₀ (𝒜 α), h y * G' y ≤
      ENNReal.ofReal ((γ.ancestry.ncard : ℝ) *
        (Kw * Λs * (M₁ + M₂) * c.profile n γ x)) := by
    refine (ENNReal.tsum_le_tsum fun α : hfin.toFinset =>
      hnewI α (hfin.mem_toFinset.mp α.2)).trans (le_of_eq ?_)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ncard_eq_toFinset_card _ hfin]
  have htotal : (∫⁻ y in B \ U, h y * G y) + ∫⁻ y in W, h y * G' y ≤
      ((∫⁻ y in eBall x (2 * ℓ₀) \ U, h y * G y) + ∫⁻ y in ⋃₀ 𝒩, h y * G' y) +
      ((∫⁻ y in B \ (U ∪ eBall x ℓ₀), h y * G y) + ∫⁻ y in ⋃₀ ℱ, h y * G' y) +
      ∑' α : hfin.toFinset, ∫⁻ y in ⋃₀ (𝒜 α), h y * G' y := by
    have h1 : ∫⁻ y in B \ U, h y * G y ≤
        (∫⁻ y in eBall x (2 * ℓ₀) \ U, h y * G y) +
          ∫⁻ y in B \ (U ∪ eBall x ℓ₀), h y * G y :=
      (lintegral_mono_set hBU).trans (lintegral_union_le _ _ _)
    have h2 : ∫⁻ y in W, h y * G' y ≤
        (∫⁻ y in ⋃₀ 𝒩, h y * G' y) + (∫⁻ y in ⋃₀ ℱ, h y * G' y) +
          ∑' α : hfin.toFinset, ∫⁻ y in ⋃₀ (𝒜 α), h y * G' y := by
      refine (lintegral_mono_set hWcover).trans ((lintegral_union_le _ _ _).trans ?_)
      exact add_le_add (lintegral_union_le _ _ _) (lintegral_iUnion_le _ _)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring
  refine hsplit.trans (htotal.trans ?_)
  refine (add_le_add (add_le_add hnearI hfarI) hnewsum).trans ?_
  have hX : 0 ≤ Kn * (1 + Λs) * M₂ * c.profile n γ x :=
    mul_nonneg (mul_nonneg (mul_nonneg hKn (by linarith only [hΛs])) hM₂) hP
  have hY : 0 ≤ Kf * (1 + Λs) * M₁ * L * c.profile n γ x :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKf (by linarith only [hΛs])) hM₁)
      (zero_le_one.trans hL1)) hP
  have hZ : 0 ≤ (γ.ancestry.ncard : ℝ) * (Kw * Λs * (M₁ + M₂) * c.profile n γ x) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hKw hΛs) (add_nonneg hM₁ hM₂)) hP)
  rw [← ENNReal.ofReal_add hX hY, ← ENNReal.ofReal_add (add_nonneg hX hY) hZ]
  refine ENNReal.ofReal_le_ofReal ?_
  have hΛ1 : 0 ≤ 1 + Λs := by linarith only [hΛs]
  have hM : 0 ≤ M₁ + M₂ := add_nonneg hM₁ hM₂
  have hx1 : Kn * (1 + Λs) * M₂ * c.profile n γ x ≤
      Kn * (1 + Λs) * (M₁ + M₂) * L * c.profile n γ x := by
    refine mul_le_mul_of_nonneg_right ?_ hP
    have h1 : Kn * (1 + Λs) * M₂ ≤ Kn * (1 + Λs) * (M₁ + M₂) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hM₁) (mul_nonneg hKn hΛ1)
    exact h1.trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hKn hΛ1) hM) hL1)
  have hy1 : Kf * (1 + Λs) * M₁ * L * c.profile n γ x ≤
      Kf * (1 + Λs) * (M₁ + M₂) * L * c.profile n γ x := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (zero_le_one.trans hL1)) hP
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM₂) (mul_nonneg hKf hΛ1)
  have hz1 : (γ.ancestry.ncard : ℝ) * (Kw * Λs * (M₁ + M₂) * c.profile n γ x) ≤
      Kw * (1 + Λs) * (M₁ + M₂) * L * c.profile n γ x := by
    have h1 : Kw * Λs * (M₁ + M₂) ≤ Kw * (1 + Λs) * (M₁ + M₂) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hKw) hM
    have h2 := mul_le_mul hncard (mul_le_mul_of_nonneg_right h1 hP)
      (mul_nonneg (mul_nonneg (mul_nonneg hKw hΛs) hM) hP) (zero_le_one.trans hL1)
    exact h2.trans_eq (by ring)
  refine (add_le_add (add_le_add hx1 hy1) hz1).trans_eq ?_
  simp only [L]
  ring

end IsotropicDrift.Construction

end
