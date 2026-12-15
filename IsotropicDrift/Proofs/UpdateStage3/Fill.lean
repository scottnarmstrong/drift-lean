/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Proofs.UpdateStage3.Tools
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import IsotropicDrift.Foundations.PatchB.Linear
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Stage 3: the fill `ṽ` of `v = Ψ - Ψ_#` on all the components (Section 11)

Let `I` be the labels of the components of `H(3.6)` meeting `U`, `D = U ∩ H_I(3.6) = ⋃ D_i`, and
`v ∈ H¹₀(U)` extended by zero.  Proposition `p.fill`(ii) applied on `D` (cut mode: the input
extends by zero to `H¹(H_I(3.6))`) gives `ṽ = v + 1_D (Φ_D v - v)` with

* `ṽ ∈ H¹₀(U)`, `v - ṽ ∈ H¹₀(D)`, `ṽ = v` off `D`;
* `∇ṽ = 0` on `U ∩ H_I(3.20)`, and `ṽ` is constant on every `B_β(3.20)`, `β ∈ I`;
* `‖∇ṽ‖_{L²(U)} ≤ (C^{n+1} + 1) ‖∇v‖_{L²(U ∖ H_I(3.20))}`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- An `H¹₀(U)` function is `W^{1,2}_0(U)` with its gradient. -/
theorem stage3_isW10pIn_of_h10 {U : Set (Vec d)} (v : H10Function U) :
    IsW10pIn 2 U v.toFun v.grad :=
  ⟨v.toH1Function.toW1pFunction, v.hasSupportedSmoothApproximation, EventuallyEq.rfl,
    EventuallyEq.rfl⟩

/-- **The fill `ṽ`** (Section 11), see the module docstring. -/
theorem stage3_fill {κ : KitConstants d} {p : ConstructionParams d}
    {ΦD : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
    (hκ : κ.Standing p) (hfill : FillIISpec κ p ΦD) {n : ℕ} {I : Set (Label d)}
    {U D : Set (Vec d)} (hU : IsFillWindow U) (hHyp : FillHypII p n I D)
    (hD : D = U ∩ fillBalls I 3.6) (v : H10Function U)
    (hv0 : ∀ x, x ∉ U → v.toFun x = 0 ∧ v.grad x = 0) :
    ∃ (vt : Vec d → ℝ) (Dvt : Vec d → Vec d),
      IsW10pIn 2 U vt Dvt ∧
      (∀ x, x ∉ D → vt x = v.toFun x ∧ Dvt x = v.grad x) ∧
      (∀ x ∈ D, vt x = ΦD I D v.toFun x) ∧
      IsW10pIn 2 D (fun x => v.toFun x - vt x) (fun x => v.grad x - Dvt x) ∧
      (∀ᵐ x ∂volume.restrict (U ∩ fillBalls I 3.20), Dvt x = 0) ∧
      (∀ β ∈ I, ∃ c : ℝ, ∀ᵐ x ∂volume,
        x ∈ eBall β.center (3.20 * (cRad d * β.radius)) → vt x = c) ∧
      vecLpNorm 2 U Dvt ≤ ENNReal.ofReal (κ.C ^ (n + 1) + 1) *
        vecLpNorm 2 (U \ fillBalls I 3.20) v.grad := by
  classical
  obtain ⟨H, hadm, hIH, hIfin, hcomp, hmax, hDcase⟩ := hHyp
  have hUo : IsOpen U := hU.1
  have hVo : IsOpen (fillBalls I 3.6) := isOpen_fillBalls I 3.6
  have hDo : IsOpen D := hD ▸ hUo.inter hVo
  have hDU : D ⊆ U := hD ▸ inter_subset_left
  have hrad : ∀ β ∈ I, 0 ≤ β.radius := fun β hβ => (hadm.1.1 β (hIH hβ)).1.le
  let w : H1Function D := v.toH1Function.restrict hDo hDU
  have hin : FillIIInput I D w := by
    refine Or.inr ⟨(v.zeroExtend isOpen_univ hUo (subset_univ U)).toH1Function.restrict hVo
      (subset_univ _), ?_⟩
    refine ae_restrict_of_forall_mem hVo.measurableSet fun x hx => ?_
    change U.indicator v.toFun x = D.indicator w.toFun x
    by_cases hxU : x ∈ U
    · have hxD : x ∈ D := hD ▸ ⟨hxU, hx⟩
      rw [indicator_of_mem hxU, indicator_of_mem hxD]
      rfl
    · have hxD : x ∉ D := fun h => hxU (hDU h)
      rw [indicator_of_notMem hxU, indicator_of_notMem hxD]
  obtain ⟨-, -, -, hmain⟩ := hfill hκ n I D ⟨H, hadm, hIH, hIfin, hcomp, hmax, hDcase⟩
  obtain ⟨DΦ, hΦmem, hDΦ2, hΦg, hΦW, -, ha, hb, -, -, -⟩ := hmain w hin
  have hwv : w.toFun = v.toFun := rfl
  have hwg : w.grad = v.grad := rfl
  rw [hwv] at hΦmem hΦg hΦW hb
  rw [hwg] at hΦW ha
  set Φ : Vec d → ℝ := ΦD I D v.toFun with hΦ
  let vt : Vec d → ℝ := fun x => v.toFun x + D.indicator (fun y => Φ y - v.toFun y) x
  let Dvt : Vec d → Vec d := fun x => v.grad x + D.indicator (fun y => DΦ y - v.grad y) x
  have hvtD : ∀ x ∈ D, vt x = Φ x := fun x hx => by
    simp only [vt, indicator_of_mem hx]
    ring
  have hDvtD : ∀ x ∈ D, Dvt x = DΦ x := fun x hx => by
    simp only [Dvt, indicator_of_mem hx]
    abel
  have hoff : ∀ x, x ∉ D → vt x = v.toFun x ∧ Dvt x = v.grad x := fun x hx => by
    simp only [vt, Dvt, indicator_of_notMem hx, add_zero, and_self]
  have hball : ∀ β ∈ I, eBall β.center (3.20 * (cRad d * β.radius)) ⊆ fillBalls I 3.6 := by
    intro β hβ y hy
    have hr : 0 ≤ cRad d * β.radius :=
      IsotropicDrift.Foundations.ConstitutiveCore.expanded_radius_pos hadm (hIH hβ) |>.le
    exact mem_iUnion₂.mpr ⟨β, hβ, (show vecEuclideanNorm (y - β.center) <
      3.20 * (cRad d * β.radius) from hy).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) hr)⟩
  have hvtW : IsW10pIn 2 U vt Dvt := by
    have h1 := stage3_isW10pIn_indicator hUo hDo hDU hΦW
    have h2 := IsotropicDrift.Foundations.PatchB.isW10pIn_comb (stage3_isW10pIn_of_h10 v) h1 1
    refine stage3_isW10pIn_congr h2 (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · simp [vt]
    · simp [Dvt]
  refine ⟨vt, Dvt, hvtW, hoff, hvtD, ?_, ?_, ?_, ?_⟩
  · have h := IsotropicDrift.Foundations.PatchB.isW10pIn_comb hΦW hΦW (-2)
    refine stage3_isW10pIn_congr h ?_ ?_
    · refine ae_restrict_of_forall_mem hDo.measurableSet fun x hx => ?_
      simp only [hvtD x hx]
      ring
    · refine ae_restrict_of_forall_mem hDo.measurableSet fun x hx => ?_
      simp only [hDvtD x hx]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · have hunion : U ∩ fillBalls I 3.20 =
        ⋃ β ∈ I, (U ∩ eBall β.center (3.20 * (cRad d * β.radius))) := by
      ext x
      simp only [fillBalls, mem_inter_iff, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hxU, β, hβ, hx⟩
        exact ⟨β, hβ, hxU, hx⟩
      · rintro ⟨β, hβ, hxU, hx⟩
        exact ⟨hxU, β, hβ, hx⟩
    rw [hunion]
    refine (ae_restrict_biUnion_iff _ hIfin.countable _).mpr fun β hβ => ?_
    have hVo' : IsOpen (U ∩ eBall β.center (3.20 * (cRad d * β.radius))) :=
      hUo.inter (stage3_isOpen_eBall _ _)
    have hVD : U ∩ eBall β.center (3.20 * (cRad d * β.radius)) ⊆ D := fun x hx =>
      hD ▸ ⟨hx.1, hball β hβ hx.2⟩
    obtain ⟨c, hc⟩ := hb β hβ
    have hloc : LocallyIntegrableOn Φ D volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (hΦmem.locallyIntegrable (by norm_num))
    have hlocD : ∀ i, LocallyIntegrableOn (fun x => DΦ x i) D volume := fun i =>
      locallyIntegrableOn_of_locallyIntegrable_restrict ((hDΦ2 i).locallyIntegrable (by norm_num))
    have hzero := stage3_grad_ae_zero_of_const hVo' (hΦg.restrict hVo' hVD)
      (hloc.mono_set hVD) (fun i => (hlocD i).mono_set hVD) (c := c) (by
        refine (ae_restrict_iff' hVo'.measurableSet).mpr ?_
        filter_upwards [hc] with x hx hxV
        have := hx hxV.2
        rwa [indicator_of_mem (hVD hxV)] at this)
    refine (ae_restrict_iff' hVo'.measurableSet).mpr ?_
    filter_upwards [(ae_restrict_iff' hVo'.measurableSet).mp hzero] with x hx hxV
    rw [hDvtD x (hVD hxV)]
    exact hx hxV
  · intro β hβ
    obtain ⟨c, hc⟩ := hb β hβ
    refine ⟨c, ?_⟩
    filter_upwards [hc] with x hx hxb
    rw [← hx hxb]
    by_cases hxD : x ∈ D
    · rw [hvtD x hxD, indicator_of_mem hxD]
    · have hxU : x ∉ U := fun h => hxD (hD ▸ ⟨h, hball β hβ hxb⟩)
      rw [(hoff x hxD).1, (hv0 x hxU).1, indicator_of_notMem hxD]
  · have hmono : fillBalls I 3.20 ⊆ fillBalls I 3.6 :=
      fillBalls_mono_radius hrad (by norm_num)
    have hsplit := stage3_vecLpNorm_split hUo.measurableSet hDo.measurableSet hDU
      (stage3_vecMemLp_of_isW10pIn hvtW) (fun x hx => hDvtD x hx)
      (fun x hx => (hoff x hx.2).2)
    have h1 : vecLpNorm 2 (D \ fillBalls I 3.20) v.grad ≤
        vecLpNorm 2 (U \ fillBalls I 3.20) v.grad :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (sdiff_subset_sdiff_left hDU))
    have h2 : vecLpNorm 2 (U \ D) v.grad ≤ vecLpNorm 2 (U \ fillBalls I 3.20) v.grad := by
      refine eLpNorm_mono_measure _ (Measure.restrict_mono_set _ ?_)
      intro x hx
      refine ⟨hx.1, fun h => hx.2 ?_⟩
      exact hD ▸ ⟨hx.1, hmono h⟩
    have hC : (0 : ℝ) ≤ κ.C ^ (n + 1) := pow_nonneg (zero_le_one.trans κ.one_le_C) _
    calc vecLpNorm 2 U Dvt ≤ vecLpNorm 2 D DΦ + vecLpNorm 2 (U \ D) v.grad := hsplit
      _ ≤ ENNReal.ofReal (κ.C ^ (n + 1)) * vecLpNorm 2 (U \ fillBalls I 3.20) v.grad +
          1 * vecLpNorm 2 (U \ fillBalls I 3.20) v.grad := by
        rw [one_mul]
        exact add_le_add (ha.trans (by gcongr)) h2
      _ = _ := by
        rw [← add_mul, ENNReal.ofReal_add hC zero_le_one, ENNReal.ofReal_one]

end IsotropicDrift.UpdateStage3
