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
import IsotropicDrift.Proofs.InstallProfile.FarIntegral
import IsotropicDrift.Proofs.InstallProfile.Integrals
import IsotropicDrift.Proofs.InstallProfile.Norms
import IsotropicDrift.Proofs.InstallProfile.Profile

/-!
# The near and the far field of the primitive

The near field (Section 13) and the far field with the distant old components. Here `G` is the size of the current `J`, `G'` that of `J̃ = J - ∇·Q`, `U` the
removed set `U'`, and `W` the sweep set `W_A`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem installProfile_rpow_inv_mul {A : ℝ} (hA : 0 ≤ A) {q : ℝ} (hq : 0 < q)
    (v : ℝ≥0∞) :
    (ENNReal.ofReal (A ^ q) * v) ^ (1 / q) = ENNReal.ofReal A * v ^ (1 / q) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg hA hq.le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- **The near field** (Section 13). -/
theorem installProfile_near (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Vec d) (ℓ₀ : ℝ), 0 < ℓ₀ → ∀ U N : Set (Vec d),
      ∀ G G' : Vec d → ℝ≥0∞, Measurable G → Measurable G' → ∀ M₂ P Λs : ℝ,
      0 ≤ M₂ → 0 ≤ P → 0 ≤ Λs →
      ∫⁻ y in eBall x (2 * ℓ₀) \ U, G y ^ (2 * (d : ℝ)) ≤
        ENNReal.ofReal ((M₂ * P / (2 * ℓ₀)) ^ (2 * (d : ℝ))) * volume (eBall x (2 * ℓ₀)) →
      N ⊆ eBall x (2 * ℓ₀) →
      ∫⁻ y in N, G' y ^ (2 * (d : ℝ)) ≤
        ENNReal.ofReal (Λs ^ (2 * (d : ℝ))) * ∫⁻ y in N \ U, G y ^ (2 * (d : ℝ)) →
      (∫⁻ y in eBall x (2 * ℓ₀) \ U,
          ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ))) * G y) +
        ∫⁻ y in N, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ))) * G' y ≤
        ENNReal.ofReal (K * (1 + Λs) * M₂ * P) := by
  obtain ⟨KH, hKH, hold⟩ := installProfile_holder_kernel (d := d) (by omega)
  let V := volume (euclideanBall (0 : Vec d) 1)
  have hVt : V ≠ ⊤ := volume_euclideanBall_ne_top _ zero_le_one
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d : (0 : ℝ) < 2 * d := by linarith only [hdr]
  let Vr : ℝ := V.toReal ^ (1 / (2 * (d : ℝ)))
  have hVr : 0 ≤ Vr := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨KH * Vr, mul_nonneg hKH hVr, ?_⟩
  intro x ℓ₀ hℓ U N G G' hG hG' M₂ P Λs hM hP hΛ hloc hN hsum
  have h2ℓ : 0 < 2 * ℓ₀ := by positivity
  let A := M₂ * P / (2 * ℓ₀)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hM hP) h2ℓ.le
  have hvol : volume (eBall x (2 * ℓ₀)) ^ (1 / (2 * (d : ℝ))) =
      ENNReal.ofReal (Real.sqrt (2 * ℓ₀) * Vr) := by
    rw [installProfile_volume_eBall x h2ℓ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg h2ℓ.le d) (by positivity),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    · congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2ℓ.le]
      congr 1
      field_simp
    · change V ^ (1 / (2 * (d : ℝ))) = ENNReal.ofReal Vr
      simp only [Vr]
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal hVt]
  -- the common bound of the two `L^{2d}` factors
  have hI : (∫⁻ y in eBall x (2 * ℓ₀) \ U, G y ^ (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
      ENNReal.ofReal (A * (Real.sqrt (2 * ℓ₀) * Vr)) := by
    refine (ENNReal.rpow_le_rpow hloc (by positivity)).trans (le_of_eq ?_)
    rw [installProfile_rpow_inv_mul hA h2d, hvol, ← ENNReal.ofReal_mul hA]
  have h1 := hold x (2 * ℓ₀) h2ℓ (eBall x (2 * ℓ₀) \ U) sdiff_subset G hG.aemeasurable
  have h2 := hold x (2 * ℓ₀) h2ℓ N hN G' hG'.aemeasurable
  have hI' : (∫⁻ y in N, G' y ^ (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
      ENNReal.ofReal (Λs * (A * (Real.sqrt (2 * ℓ₀) * Vr))) := by
    have h := hsum.trans (mul_le_mul_right (lintegral_mono_set
      (sdiff_subset_sdiff_left hN : N \ U ⊆ eBall x (2 * ℓ₀) \ U)) _)
    refine (ENNReal.rpow_le_rpow h (by positivity)).trans ?_
    rw [installProfile_rpow_inv_mul hΛ h2d, ENNReal.ofReal_mul hΛ]
    exact mul_le_mul_right hI _
  refine (add_le_add (h1.trans (mul_le_mul_right hI _))
    (h2.trans (mul_le_mul_right hI' _))).trans (le_of_eq ?_)
  have hs : Real.sqrt (2 * ℓ₀) * Real.sqrt (2 * ℓ₀) = 2 * ℓ₀ := Real.mul_self_sqrt h2ℓ.le
  have hX : 0 ≤ A * (Real.sqrt (2 * ℓ₀) * Vr) :=
    mul_nonneg hA (mul_nonneg (Real.sqrt_nonneg _) hVr)
  have hY : 0 ≤ KH * Real.sqrt (2 * ℓ₀) := mul_nonneg hKH (Real.sqrt_nonneg _)
  rw [← ENNReal.ofReal_mul hY, ← ENNReal.ofReal_mul hY, ← ENNReal.ofReal_add
    (mul_nonneg hY hX) (mul_nonneg hY (mul_nonneg hΛ hX))]
  congr 1
  have e : KH * Real.sqrt (2 * ℓ₀) * (A * (Real.sqrt (2 * ℓ₀) * Vr)) =
      KH * Vr * M₂ * P := by
    have h : A * (2 * ℓ₀) = M₂ * P := div_mul_cancel₀ _ h2ℓ.ne'
    calc
      _ = KH * Vr * (A * (Real.sqrt (2 * ℓ₀) * Real.sqrt (2 * ℓ₀))) := by ring
      _ = _ := by
        rw [hs, h]
        ring
  rw [mul_left_comm (KH * Real.sqrt (2 * ℓ₀)) Λs, e]
  ring

/-- **The far field** (Section 13), with the distant old components. -/
theorem installProfile_far (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : RepairCtx d) (n : ℕ) (γ : GroupBall d),
      γ.ancestry.Finite → γ.ancestry.Nonempty → (groupCores γ).Finite →
      0 ≤ c.p.K.cShell → (∀ co ∈ groupCores γ, 0 ≤ co.radius) →
      (∀ α ∈ γ.ancestry, 0 < α.radius) →
      (∀ co ∈ groupCores γ, ∃ α ∈ γ.ancestry,
        vecEuclideanNorm (co.center - α.center) ≤ α.radius) →
      (∀ α ∈ γ.ancestry, 20 * α.radius ≤ γ.radius) →
      ∀ x : Vec d, x ∈ eBall γ.center (1.49 * γ.radius) →
      (∀ α ∈ γ.ancestry, 1.5 * α.radius ≤ vecEuclideanNorm (x - α.center)) →
      ∀ ℓm : ℝ, 0 < ℓm → (∀ α ∈ γ.ancestry, 40000 * ℓm ≤ α.radius) →
      ∀ U W : Set (Vec d), MeasurableSet U → IsOpen U → IsOpen W →
      (∀ α ∈ γ.ancestry, eBall α.center (1.10 * α.radius) ⊆ U) →
      ∀ G G' : Vec d → ℝ≥0∞, Measurable G → Measurable G' → ∀ M₁ Λs : ℝ, 0 ≤ M₁ → 0 ≤ Λs →
      (∀ (y : Vec d) (ℓ : ℝ), ℓm ≤ ℓ →
        (∀ α ∈ γ.ancestry, 16 * ℓ ≤ vecEuclideanNorm (y - α.center) - 1.05 * α.radius) →
        eBall y (8 * ℓ) ⊆ eBall γ.center (1.8 * γ.radius) →
        ∫⁻ z in eBall y (2 * ℓ) \ U, G z ^ (2 : ℝ) ≤
          ENNReal.ofReal ((M₁ * c.profile n γ y / ℓ) ^ (2 : ℝ)) *
            volume (eBall y (2 * ℓ))) →
      (∀ 𝒞 ⊆ components W, ∫⁻ y in ⋃₀ 𝒞, G' y ^ (2 : ℝ) ≤
        ENNReal.ofReal (Λs ^ (2 : ℝ)) * ∫⁻ y in ⋃₀ 𝒞 \ U, G y ^ (2 : ℝ)) →
      ∀ ℱ ⊆ components W, (∀ C ∈ ℱ, C ⊆ eBall γ.center (1.51 * γ.radius) ∧
        (∀ w ∈ C, ∀ w' ∈ C, vecEuclideanNorm (w - w') ≤ ℓm / 100) ∧
        ∀ w ∈ C, 1000 * ℓm ≤ vecEuclideanNorm (x - w)) →
      (∫⁻ y in eBall γ.center (1.50 * γ.radius) \ (U ∪ eBall x (1000 * ℓm)),
          ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ))) * G y) +
        ∫⁻ y in ⋃₀ ℱ, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ))) * G' y ≤
        ENNReal.ofReal (K * (1 + Λs) * M₁ *
          (Real.log (8 * γ.radius / (1000 * ℓm)) + 1 + γ.ancestry.ncard) *
            c.profile n γ x) := by
  obtain ⟨KF, hKF, hfarI⟩ := installProfile_far_integral hd
  refine ⟨11 ^ d * 4 ^ (d - 1) * KF, by positivity, ?_⟩
  intro c n γ hfin hne hcfin hcS hcor hαpos hcos hαR x hx hxα ℓm hℓm hℓα U W hUm hUo hW hU110
    G G' hG hG' M₁ Λs hM₁ hΛs hloc hsum ℱ hℱ hℱp
  let R := γ.radius
  obtain ⟨α₀, hα₀⟩ := hne
  have hR : 0 < R := by
    have h := hαR α₀ hα₀
    linarith only [h, hαpos α₀ hα₀]
  have hne' : hfin.toFinset.Nonempty := ⟨α₀, hfin.mem_toFinset.mpr hα₀⟩
  let r : CandBall d → Vec d → ℝ := fun α y =>
    vecEuclideanNorm (y - α.center) - 1.05 * α.radius
  let D : Vec d → ℝ := fun y => hfin.toFinset.inf' hne' fun α => r α y
  let L : Vec d → ℝ := fun y => min (vecEuclideanNorm (x - y)) (D y) / 1000
  have htri (a b e : Vec d) : vecEuclideanNorm (a - e) ≤
      vecEuclideanNorm (a - b) + vecEuclideanNorm (b - e) := by
    have h := vecEuclideanNorm_add_le (a - b) (b - e)
    rwa [sub_add_sub_cancel] at h
  have hrc (α : CandBall d) : Continuous (r α) :=
    (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).sub
      continuous_const
  have hDc : Continuous D := by
    have h := Continuous.finset_inf' hne' (f := fun α y => r α y) fun α _ => hrc α
    have e : D = hfin.toFinset.inf' hne' (fun α y => r α y) := by
      funext y
      simp only [D, Finset.inf'_apply]
    rw [e]
    exact h
  have hLm : Measurable L :=
    (((continuous_vecEuclideanNorm.comp (continuous_const.sub continuous_id)).min
      hDc).div_const _).measurable
  have hDle (α : CandBall d) (hα : α ∈ γ.ancestry) (y : Vec d) : D y ≤ r α y :=
    Finset.inf'_le _ (hfin.mem_toFinset.mpr hα)
  have hDarg (y : Vec d) : ∃ α ∈ γ.ancestry, D y = r α y := by
    obtain ⟨α, hα, h⟩ := hfin.toFinset.exists_mem_eq_inf' hne' fun α => r α y
    exact ⟨α, hfin.mem_toFinset.mp hα, h⟩
  have hDlip (y z : Vec d) : D y ≤ D z + vecEuclideanNorm (y - z) := by
    obtain ⟨α, hα, h⟩ := hDarg z
    refine (hDle α hα y).trans ?_
    rw [h]
    simp only [r]
    have h' := htri y z α.center
    linarith only [h']
  have hxlip (y z : Vec d) : vecEuclideanNorm (x - y) ≤
      vecEuclideanNorm (x - z) + vecEuclideanNorm (y - z) := by
    have h := htri x z y
    rwa [vecEuclideanNorm_sub_comm z y] at h
  have hLlip (y z : Vec d) : |L y - L z| ≤ vecEuclideanNorm (y - z) / 1000 := by
    have key (a b : Vec d) : min (vecEuclideanNorm (x - a)) (D a) ≤
        min (vecEuclideanNorm (x - b)) (D b) + vecEuclideanNorm (a - b) := by
      rw [← min_add_add_right]
      exact min_le_min (hxlip a b) (hDlip a b)
    have h₁ := key y z
    have h₂ := key z y
    rw [vecEuclideanNorm_sub_comm z y] at h₂
    rw [abs_le]
    simp only [L]
    exact ⟨by linarith only [h₂], by linarith only [h₁]⟩
  have hℓαmin (y : Vec d) (t : ℝ) (ht : ∀ α ∈ γ.ancestry, t * α.radius ≤ r α y) (m : ℝ)
      (hm : ∀ α ∈ γ.ancestry, m ≤ t * α.radius) : m ≤ D y := by
    obtain ⟨α, hα, h⟩ := hDarg y
    rw [h]
    exact (hm α hα).trans (ht α hα)
  -- the anchors
  let F : Set (Vec d) := eBall γ.center (1.50 * R) \ (U ∪ eBall x (1000 * ℓm))
  let Z : Set (Vec d) := {z | vecEuclideanNorm (z - γ.center) < 1.51 * R ∧ z ∉ U ∧
    1000 * ℓm ≤ vecEuclideanNorm (x - z)}
  have hFZ : F ⊆ Z := by
    intro z hz
    obtain ⟨hzB, hz⟩ := hz
    refine ⟨?_, fun h => hz (Or.inl h), ?_⟩
    · exact (show vecEuclideanNorm (z - γ.center) < 1.50 * R from hzB).trans_le
        (mul_le_mul_of_nonneg_right (by norm_num) hR.le)
    · refine not_lt.mp fun h => hz (Or.inr ?_)
      change vecEuclideanNorm (z - x) < 1000 * ℓm
      rwa [vecEuclideanNorm_sub_comm]
  have hZr (z : Vec d) (hz : z ∈ Z) (α : CandBall d) (hα : α ∈ γ.ancestry) :
      0.05 * α.radius ≤ r α z := by
    have h : ¬ vecEuclideanNorm (z - α.center) < 1.10 * α.radius := fun h =>
      hz.2.1 (hU110 α hα h)
    simp only [r]
    linarith only [not_lt.mp h]
  have hZL (z : Vec d) (hz : z ∈ Z) : ℓm ≤ L z := by
    have h1 : 1000 * ℓm ≤ D z := by
      refine hℓαmin z 0.05 (hZr z hz) _ fun α hα => ?_
      linarith only [hℓα α hα, hℓm]
    have h2 := le_min hz.2.2 h1
    simp only [L]
    linarith only [h2]
  let E : Set (Vec d) := {y | 500 * ℓm ≤ vecEuclideanNorm (x - y) ∧
    vecEuclideanNorm (x - y) ≤ 4 * R ∧ (∀ α ∈ γ.ancestry, 0.04 * α.radius ≤ r α y) ∧
    vecEuclideanNorm (y - γ.center) ≤ 1.6 * R}
  have hEm : MeasurableSet E := by
    have hx' : Measurable fun y : Vec d => vecEuclideanNorm (x - y) :=
      installProfile_measurable_dist x
    have e : E = {y | 500 * ℓm ≤ vecEuclideanNorm (x - y)} ∩
        {y | vecEuclideanNorm (x - y) ≤ 4 * R} ∩
        (⋂ α ∈ γ.ancestry, {y | 0.04 * α.radius ≤ r α y}) ∩
        {y | vecEuclideanNorm (y - γ.center) ≤ 1.6 * R} := by
      ext y
      simp only [E, mem_ofPred_eq, mem_inter_iff, mem_iInter, and_assoc]
    rw [e]
    refine (((measurableSet_le measurable_const hx').inter
      (measurableSet_le hx' measurable_const)).inter
      (MeasurableSet.biInter hfin.countable fun α _ =>
        measurableSet_le measurable_const (hrc α).measurable)).inter
      (measurableSet_le (continuous_vecEuclideanNorm.comp
        (continuous_id.sub continuous_const)).measurable measurable_const)
  have hZE (y z : Vec d) (hz : z ∈ Z) (hyz : vecEuclideanNorm (y - z) < L z / 10) :
      y ∈ E := by
    have hLx : L z ≤ vecEuclideanNorm (x - z) / 1000 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hLr (α : CandBall d) (hα : α ∈ γ.ancestry) : L z ≤ r α z / 1000 :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (hDle α hα z)) (by norm_num)
    have hxz : vecEuclideanNorm (x - z) ≤ 3 * R := by
      have h := htri x γ.center z
      rw [vecEuclideanNorm_sub_comm γ.center z] at h
      have hx' : vecEuclideanNorm (x - γ.center) < 1.49 * R := hx
      linarith only [h, hx', hz.1]
    have h1 := hxlip z y
    rw [vecEuclideanNorm_sub_comm z y] at h1
    have h2 := hxlip y z
    refine ⟨?_, ?_, fun α hα => ?_, ?_⟩
    · linarith only [h1, hyz, hLx, hz.2.2, hℓm]
    · linarith only [h2, hyz, hLx, hxz, hR]
    · have h3 := htri z y α.center
      rw [vecEuclideanNorm_sub_comm z y] at h3
      have h4 := hZr z hz α hα
      have h5 := hLr α hα
      simp only [r] at h4 h5 ⊢
      linarith only [h3, h4, h5, hyz, hαpos α hα]
    · have h3 := htri y z γ.center
      linarith only [h3, hz.1, hyz, hLx, hxz, hR]
  -- the components with points off `U`
  let ℱ' : Set (Set (Vec d)) := {C ∈ ℱ | (C \ U).Nonempty}
  have hℱ' : ℱ' ⊆ components W := fun C hC => hℱ hC.1
  obtain ⟨hcount, hdis, hopen, _⟩ := installProfile_components_facts hW hℱ'
  have : Countable ℱ' := hcount.to_subtype
  have hanchor (C : ℱ') : ∃ z, z ∈ (C : Set (Vec d)) \ U := C.2.2
  choose zC hzC using hanchor
  have hzZ (C : ℱ') : zC C ∈ Z := by
    obtain ⟨h1, _, h3⟩ := hℱp C C.2.1
    exact ⟨h1 (hzC C).1, (hzC C).2, h3 _ (hzC C).1⟩
  let h : Vec d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)))
  have hhm : Measurable h :=
    ((installProfile_measurable_dist x).pow_const _).ennreal_ofReal
  have hunion (𝒟 : Set ℱ') : ∫⁻ y in ⋃ C ∈ 𝒟, (C : Set (Vec d)), h y * G' y =
      ∑' C : 𝒟, ∫⁻ y in ((C : ℱ') : Set (Vec d)), h y * G' y := by
    refine lintegral_biUnion (to_countable 𝒟) (fun C _ => (hopen C C.2).measurableSet) ?_ _
    exact fun C _ C' _ hne => hdis C.2 C'.2 fun e => hne (Subtype.ext e)
  -- the integral over `⋃ ℱ` is carried by `ℱ'`
  have hzero : ∫⁻ y in ⋃₀ (ℱ \ ℱ'), h y * G' y = 0 := by
    have hsub : ℱ \ ℱ' ⊆ components W := fun C hC => hℱ hC.1
    have he : ⋃₀ (ℱ \ ℱ') \ U = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨C, hC, hyC⟩ := hy.1
      exact hC.2 ⟨hC.1, y, hyC, hy.2⟩
    have h0 := hsum _ hsub
    rw [he, setLIntegral_empty, mul_zero] at h0
    have h1 := (lintegral_eq_zero_iff (hG'.pow_const _)).mp (nonpos_iff_eq_zero.mp h0)
    refine (lintegral_eq_zero_iff (hhm.mul hG')).mpr ?_
    filter_upwards [h1] with y hy
    have h2 : G' y = 0 := (ENNReal.rpow_eq_zero_iff_of_pos two_pos).mp hy
    change h y * G' y = 0
    rw [h2, mul_zero]
  have hsplit : ∫⁻ y in ⋃₀ ℱ, h y * G' y ≤
      ∑' C : ℱ', ∫⁻ y in (C : Set (Vec d)), h y * G' y := by
    have hsub : ⋃₀ ℱ ⊆ (⋃ C : ℱ', (C : Set (Vec d))) ∪ ⋃₀ (ℱ \ ℱ') := by
      intro y hy
      obtain ⟨C, hC, hyC⟩ := hy
      by_cases hC' : C ∈ ℱ'
      · exact Or.inl (mem_iUnion.mpr ⟨⟨C, hC'⟩, hyC⟩)
      · exact Or.inr ⟨C, ⟨hC, hC'⟩, hyC⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [hzero, add_zero]
    exact lintegral_iUnion_le _ _
  -- the two averaged coverings
  have havF := installProfile_average_integral hLm hLlip (F := F)
    (fun z hz => hℓm.trans_le (hZL z (hFZ hz))) (hhm.mul hG)
  have havC := installProfile_average_family hLm hLlip zC
    (fun C => hℓm.trans_le (hZL _ (hzZ C)))
    (fun C => ∫⁻ y in (C : Set (Vec d)), h y * G' y)
  let T₁ : Vec d → ℝ≥0∞ := fun y =>
    ∫⁻ z in F ∩ {z | vecEuclideanNorm (y - z) < L z / 10}, h z * G z
  let T₂ : Vec d → ℝ≥0∞ := fun y => ∑' C : ℱ', (eBall (zC C) (L (zC C) / 10)).indicator
    (fun _ => ∫⁻ z in (C : Set (Vec d)), h z * G' z) y
  let K₁ : ℝ := 4 ^ (d - 1) * (1 + Λs) * M₁
  have hK₁ : 0 ≤ K₁ := mul_nonneg (mul_nonneg (by positivity) (by linarith only [hΛs])) hM₁
  have hPpos (y : Vec d) : 0 ≤ c.profile n γ y :=
    installProfile_profile_nonneg c n hcfin hfin hcS hcor (fun α hα => (hαpos α hα).le) y
  have hpt (y : Vec d) : installProfileWeight L y * (T₁ y + T₂ y) ≤
      E.indicator (fun y => ENNReal.ofReal K₁ * ENNReal.ofReal
        (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y * c.profile n γ y)) y := by
    let 𝒟 : Set ℱ' := {C | y ∈ eBall (zC C) (L (zC C) / 10)}
    have hT₂ : T₂ y = ∫⁻ z in ⋃ C ∈ 𝒟, (C : Set (Vec d)), h z * G' z := by
      rw [hunion 𝒟, tsum_subtype 𝒟
        (fun C : ℱ' => ∫⁻ z in (C : Set (Vec d)), h z * G' z)]
      rfl
    by_cases hy : y ∈ E
    swap
    · have h1 : T₁ y = 0 := by
        have he : F ∩ {z | vecEuclideanNorm (y - z) < L z / 10} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun z hz => hy (hZE y z (hFZ hz.1) hz.2)
        simp only [T₁, he, setLIntegral_empty]
      have h2 : T₂ y = 0 := by
        refine ENNReal.tsum_eq_zero.mpr fun C => indicator_of_notMem (fun h => hy ?_) _
        exact hZE y (zC C) (hzZ C) h
      rw [h1, h2, add_zero, mul_zero]
      exact zero_le
    rw [indicator_of_mem hy]
    obtain ⟨hylo, hyhi, hyr, hyB⟩ := hy
    have hDy : 500 * ℓm ≤ D y := by
      refine hℓαmin y 0.04 hyr _ fun α hα => ?_
      linarith only [hℓα α hα, hℓm]
    have hLlow : ℓm / 2 ≤ L y := by
      have h2 := le_min hylo hDy
      simp only [L]
      linarith only [h2]
    have hLpos : 0 < L y := lt_of_lt_of_le (half_pos hℓm) hLlow
    have hLx : L y ≤ vecEuclideanNorm (x - y) / 1000 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hxy : 0 < vecEuclideanNorm (x - y) := lt_of_lt_of_le (by positivity) hylo
    let B := eBall y (L y)
    -- the local `L²` bound
    have hQ : ∫⁻ z in B \ U, G z ^ (2 : ℝ) ≤
        ENNReal.ofReal ((M₁ * c.profile n γ y / (2 * L y)) ^ (2 : ℝ)) *
          volume (eBall y (4 * L y)) := by
      have h1 := hloc y (2 * L y) (by linarith only [hLlow]) (fun α hα => by
        have h2 : L y ≤ r α y / 1000 :=
          div_le_div_of_nonneg_right ((min_le_right _ _).trans (hDle α hα y)) (by norm_num)
        have h3 := hyr α hα
        change 16 * (2 * L y) ≤ r α y
        linarith only [h2, h3, hαpos α hα]) (fun z hz => by
        change vecEuclideanNorm (z - γ.center) < 1.8 * R
        have hz' : vecEuclideanNorm (z - y) < 8 * (2 * L y) := hz
        have h2 := htri z y γ.center
        linarith only [h2, hz', hLx, hyhi, hyB, hR])
      rw [show 2 * (2 * L y) = 4 * L y by ring] at h1
      refine le_trans (lintegral_mono_set (sdiff_subset_sdiff_left ?_)) h1
      exact fun z hz => (show vecEuclideanNorm (z - y) < L y from hz).trans_le
        (by linarith only [hLpos])
    let A : ℝ := M₁ * c.profile n γ y / (2 * L y)
    have hA : 0 ≤ A := div_nonneg (mul_nonneg hM₁ (hPpos y)) (by positivity)
    have hroot : (∫⁻ z in B \ U, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (A * 2 ^ d) * volume B ^ (1 / 2 : ℝ) := by
      refine (ENNReal.rpow_le_rpow hQ (by norm_num)).trans (le_of_eq ?_)
      rw [installProfile_volume_eBall_mul y hLpos (by norm_num : (0 : ℝ) < 4),
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]
      have e : A ^ (2 : ℝ) * 4 ^ d = (A * 2 ^ d) ^ (2 : ℝ) := by
        rw [Real.rpow_two, Real.rpow_two, mul_pow, ← pow_mul, mul_comm d 2, pow_mul]
        norm_num
      rw [e, installProfile_rpow_inv_mul (mul_nonneg hA (by positivity)) two_pos]
    let h₀ : ℝ≥0∞ := ENNReal.ofReal ((vecEuclideanNorm (x - y) / 2) ^ (1 - (d : ℝ)))
    have hh₀ : ∀ z ∈ B, h z ≤ h₀ := by
      intro z hz
      change vecEuclideanNorm (z - y) < L y at hz
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (half_pos hxy) ?_ ?_)
      · have h1 := hxlip y z
        rw [vecEuclideanNorm_sub_comm y z] at h1
        linarith only [h1, hz, hLx, hxy]
      · have : (3 : ℝ) ≤ d := by exact_mod_cast hd
        linarith only [this]
    have hBm : MeasurableSet B := installProfile_measurableSet_eBall y _
    -- the part of `F`
    have h1 : T₁ y ≤ h₀ * (volume B ^ (1 / 2 : ℝ) *
        (∫⁻ z in B \ U, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
      have hsub : F ∩ {z | vecEuclideanNorm (y - z) < L z / 10} ⊆ B \ U := by
        intro z hz
        obtain ⟨hzF, hzy⟩ := hz
        refine ⟨?_, (hFZ hzF).2.1⟩
        change vecEuclideanNorm (z - y) < L y
        rw [vecEuclideanNorm_sub_comm]
        have h2 := abs_le.mp (hLlip y z)
        have h3 : 0 ≤ vecEuclideanNorm (y - z) := vecEuclideanNorm_nonneg _
        change vecEuclideanNorm (y - z) < L z / 10 at hzy
        linarith only [h2.1, hzy, h3]
      refine (lintegral_mono_set hsub).trans ?_
      refine (setLIntegral_mono (g := fun z => h₀ * G z) (hG.const_mul _)
        (fun z hz => mul_le_mul_left (hh₀ z hz.1) _)).trans ?_
      rw [lintegral_const_mul _ hG]
      refine mul_le_mul_right ((installProfile_cauchy_schwarz hG.aemeasurable).trans ?_) _
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (measure_mono sdiff_subset)
        (by norm_num)) _
    -- the part of the components
    have h2 : T₂ y ≤ h₀ * (volume B ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal Λs * (∫⁻ z in B \ U, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) := by
      let 𝒟' : Set (Set (Vec d)) := (fun C : ℱ' => (C : Set (Vec d))) '' 𝒟
      have he : (⋃ C ∈ 𝒟, (C : Set (Vec d))) = ⋃₀ 𝒟' := by
        rw [sUnion_image]
      have hsub : ⋃₀ 𝒟' ⊆ B := by
        intro z hz
        obtain ⟨_, ⟨C, hC, rfl⟩, hzC'⟩ := hz
        change vecEuclideanNorm (z - y) < L y
        have h3 := (hℱp C C.2.1).2.1 z hzC' (zC C) (hzC C).1
        have h4 : vecEuclideanNorm (y - zC C) < L (zC C) / 10 := hC
        have h5 := abs_le.mp (hLlip y (zC C))
        have h6 := hZL _ (hzZ C)
        have h7 := htri z (zC C) y
        rw [vecEuclideanNorm_sub_comm (zC C) y] at h7
        have h8 : 0 ≤ vecEuclideanNorm (y - zC C) := vecEuclideanNorm_nonneg _
        linarith only [h3, h4, h5.1, h6, h7, h8, hℓm]
      have hcomp : 𝒟' ⊆ components W := by
        rintro _ ⟨C, _, rfl⟩
        exact hℱ' C.2
      rw [hT₂, he]
      refine (setLIntegral_mono (g := fun z => h₀ * G' z) (hG'.const_mul _)
        (fun z hz => mul_le_mul_left (hh₀ z (hsub hz)) _)).trans ?_
      rw [lintegral_const_mul _ hG']
      refine mul_le_mul_right ((installProfile_cauchy_schwarz hG'.aemeasurable).trans ?_) _
      refine mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono hsub) (by norm_num)) ?_
      have h3 := (hsum _ hcomp).trans (mul_le_mul_right (lintegral_mono_set
        (sdiff_subset_sdiff_left hsub : ⋃₀ 𝒟' \ U ⊆ B \ U)) _)
      refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans (le_of_eq ?_)
      rw [installProfile_rpow_inv_mul hΛs two_pos]
    -- the total
    have hvol : volume B ^ (1 / 2 : ℝ) * volume B ^ (1 / 2 : ℝ) = volume B := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have hsumT : T₁ y + T₂ y ≤
        h₀ * ENNReal.ofReal (1 + Λs) * ENNReal.ofReal (A * 2 ^ d) * volume B := by
      refine (add_le_add h1 h2).trans ?_
      have e : h₀ * (volume B ^ (1 / 2 : ℝ) *
            (∫⁻ z in B \ U, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) +
          h₀ * (volume B ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal Λs * (∫⁻ z in B \ U, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) =
          h₀ * ENNReal.ofReal (1 + Λs) * volume B ^ (1 / 2 : ℝ) *
            (∫⁻ z in B \ U, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_add zero_le_one hΛs, ENNReal.ofReal_one]
        ring
      rw [e]
      refine (mul_le_mul_right hroot _).trans (le_of_eq ?_)
      calc
        _ = h₀ * ENNReal.ofReal (1 + Λs) * ENNReal.ofReal (A * 2 ^ d) *
            (volume B ^ (1 / 2 : ℝ) * volume B ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hvol]
    have hB0 : volume B ≠ 0 := (installProfile_volume_eBall_pos y hLpos).ne'
    have hBt : volume B ≠ ⊤ := installProfile_volume_eBall_ne_top y hLpos
    rw [installProfileWeight_eq hLpos]
    refine (mul_le_mul_right hsumT _).trans (le_of_eq ?_)
    have e : (volume B)⁻¹ *
          (h₀ * ENNReal.ofReal (1 + Λs) * ENNReal.ofReal (A * 2 ^ d) * volume B) =
        h₀ * ENNReal.ofReal (1 + Λs) * ENNReal.ofReal (A * 2 ^ d) := by
      rw [mul_comm (h₀ * ENNReal.ofReal (1 + Λs) * ENNReal.ofReal (A * 2 ^ d)),
        ← mul_assoc, ENNReal.inv_mul_cancel hB0 hBt, one_mul]
    change (volume B)⁻¹ * _ = _
    rw [e]
    have hh0 : 0 ≤ (vecEuclideanNorm (x - y) / 2) ^ (1 - (d : ℝ)) :=
      Real.rpow_nonneg (half_pos hxy).le _
    simp only [h₀]
    rw [← ENNReal.ofReal_mul hh0, ← ENNReal.ofReal_mul
      (mul_nonneg hh0 (by linarith only [hΛs])), ← ENNReal.ofReal_mul hK₁]
    congr 1
    have hhalf : (vecEuclideanNorm (x - y) / 2) ^ (1 - (d : ℝ)) =
        2 ^ (d - 1) * vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) := by
      have e1 : (1 : ℝ) - d = -((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        push_cast
        ring
      rw [e1, Real.rpow_neg (half_pos hxy).le, Real.rpow_neg hxy.le, Real.rpow_natCast,
        Real.rpow_natCast, div_pow, inv_div, div_eq_mul_inv]
    have h4 : (4 : ℝ) ^ (d - 1) = 2 ^ (d - 1) * 2 ^ (d - 1) := by
      rw [← mul_pow]
      norm_num
    have h2d : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hhalf, h2d]
    simp only [A, K₁]
    rw [h4]
    have hL0 := hLpos.ne'
    field_simp
  -- conclusion
  have hℓR : 1000 * ℓm ≤ 8 * R := by
    linarith only [hℓα α₀ hα₀, hαR α₀ hα₀, hαpos α₀ hα₀, hℓm]
  have hfarE := hfarI c n γ hfin hcfin hcS hcor hαpos hcos x hxα R (1000 * ℓm)
    (by positivity) hℓR E hEm (fun y hy => ⟨by linarith only [hy.1], hy.2.1, hy.2.2.1⟩) L
    (fun y _ => by
      obtain ⟨α, hα, he⟩ := hDarg y
      refine ⟨α, hα, fun β hβ => ?_, le_of_eq ?_⟩
      · change r α y ≤ r β y
        rw [← he]
        exact hDle β hβ y
      · change min (vecEuclideanNorm (x - y)) (r α y) / 1000 = L y
        rw [← he])
  have hT := (add_le_add havF (hsplit.trans havC))
  refine hT.trans ?_
  rw [← mul_add]
  have hint : (∫⁻ y, installProfileWeight L y * T₁ y) +
      ∫⁻ y, installProfileWeight L y * T₂ y ≤
      ENNReal.ofReal K₁ * ∫⁻ y in E, ENNReal.ofReal
        (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) / L y * c.profile n γ y) := by
    refine (le_lintegral_add _ _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hEm]
    refine lintegral_mono fun y => ?_
    rw [← mul_add]
    exact hpt y
  refine (mul_le_mul_right (hint.trans (mul_le_mul_right hfarE _)) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hK₁, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [K₁, R]
  ring

end IsotropicDrift.Construction

end
