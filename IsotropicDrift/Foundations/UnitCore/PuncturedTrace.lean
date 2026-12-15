/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.H10
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Restricting zero-trace tests past an interior collar

For the comparisons in Section 13, a cutoff supported away from
the removed sets transports a zero-trace test to the punctured domain.
The proof restricts the supported approximation, using only the interior gap.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.UnitCore

variable {d : ℕ} {U V : Set (Vec d)}

/-- If a bounded Lipschitz cutoff meets the original domain only in the
smaller domain, multiplying a zero-trace function by it gives zero trace
on the smaller domain. -/
theorem memH10_restrict_of_cutoff (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (u : H10Function U) {η : Vec d → ℝ} {L M : ℝ}
    (hη : EucLip L η) (hL : 0 ≤ L) (hM : ∀ x, |η x| ≤ M)
    (hηV : U ∩ tsupport η ⊆ V)
    (he : ∀ᵐ x ∂volumeOn V, η x * u x = u x) :
    MemH10 V (u.toH1Function.restrict hV hVU).toFun := by
  let φ : ℕ → H10Function U := fun n =>
    H10Function.ofContDiff hU (u.approx_smooth n) (u.approx_hasCompactSupport n)
      (u.approx_support_subset n)
  let w := (mulLip hU u.toH1Function hη hL hM).restrict hV hVU
  let wₙ (n : ℕ) := (mulLip hU (φ n).toH1Function hη hL hM).restrict hV hVU
  have hmem (n : ℕ) : MemH10 V (wₙ n).toFun := by
    let K := tsupport (u.approx n) ∩ tsupport η
    have hK : IsCompact K := (u.approx_hasCompactSupport n).inter_right isClosed_closure
    have hKV : K ⊆ V := fun _ hx => hηV ⟨u.approx_support_subset n hx.1, hx.2⟩
    refine ⟨toH10OfCompact hV (wₙ n) hKV hK (fun x _ hx => ?_), rfl⟩
    change η x * u.approx n x = 0
    by_cases h : x ∈ tsupport η
    · rw [image_eq_zero_of_notMem_tsupport (fun hu => hx ⟨hu, h⟩), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  have hm : volumeOn V ≤ volumeOn U := Measure.restrict_mono_set _ hVU
  have hval : Tendsto (fun n => eLpNorm (fun x => u x - φ n x) 2 (volumeOn U)) atTop (𝓝 0) :=
    u.tendsto_approx.congr fun n => eLpNorm_sub_swap _ _
  have hgr (i : Fin d) : Tendsto (fun n => eLpNorm
      (fun x => u.grad x i - (φ n).grad x i) 2 (volumeOn U)) atTop (𝓝 0) :=
    (u.tendsto_approx_grad i).congr fun n => eLpNorm_sub_swap _ _
  have htrace : MemH10 V w.toFun := by
    refine memH10_of_tendsto_H1 hV w wₙ hmem ?_ (fun i => ?_)
    · have hlim : Tendsto (fun n => ENNReal.ofReal M *
          eLpNorm (fun x => u x - φ n x) 2 (volumeOn U)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hval (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => bot_le) (fun n => ?_)
      exact (eLpNorm_mono_measure _ hm).trans (eLpNorm_mulLip_sub_value_le hU _ _ hη hL hM)
    · have hlim₁ : Tendsto (fun n => ENNReal.ofReal M *
          eLpNorm (fun x => u.grad x i - (φ n).grad x i) 2 (volumeOn U)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul (hgr i) (Or.inr ENNReal.ofReal_ne_top)
      have hlim₂ : Tendsto (fun n => ENNReal.ofReal L *
          eLpNorm (fun x => u x - φ n x) 2 (volumeOn U)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hval (Or.inr ENNReal.ofReal_ne_top)
      have hlim := hlim₁.add hlim₂
      rw [add_zero] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => bot_le) (fun n => ?_)
      exact (eLpNorm_mono_measure _ hm).trans (eLpNorm_mulLip_sub_grad_le hU _ _ hη hL hM i)
  refine RoughDrift.memH10_of_ae_eq hV _ (ofMemH10 hV w htrace) ?_
  filter_upwards [he] with x hx
  exact hx.symm

/-- A zero-trace function that vanishes on the exterior part of a neighborhood
of the removed compact set keeps zero trace on the punctured domain.
This is the cutoff form of the trace test needed in Section 13. -/
theorem memH10_sdiff_of_zero_on_collar (hU : IsOpen U) {K O : Set (Vec d)}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (u : H10Function U) (hu : ∀ᵐ x ∂volumeOn ((U \ K) ∩ O), u x = 0) :
    MemH10 (U \ K) u.toFun := by
  obtain ⟨Q, hQ, hKQ, hQO, hQc⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨P, hP, hKP, hPQ, hPc⟩ := exists_open_between_and_isCompact_closure hK hQ hKQ
  obtain ⟨f, hf, hfr, hfs, hf1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hQ isClosed_closure hPQ
  have hfc : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    rwa [hfs]
  obtain ⟨L, hL, hLip⟩ := EucLip.of_contDiff_hasCompactSupport (hf.of_le (by simp)) hfc
  let η := fun x => 1 - f x
  have hη : EucLip (0 + L) η := (EucLip.const 1).sub hLip
  have hη₁ (x : Vec d) : |η x| ≤ 1 := by
    obtain ⟨hl, hr⟩ := hfr (Set.mem_range_self x)
    change |1 - f x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    linarith only [hl]
  have hηsupport : tsupport η ⊆ Pᶜ := by
    apply closure_minimal _ hP.isClosed_compl
    intro x hx hxP
    exact hx (sub_eq_zero.mpr ((hf1 x).1 (subset_closure hxP)).symm)
  let V := U \ K
  have hV : IsOpen V := hU.sdiff hK.isClosed
  have hηV : U ∩ tsupport η ⊆ V := fun _ hx => ⟨hx.1,
    fun h => hηsupport hx.2 (hKP h)⟩
  apply memH10_restrict_of_cutoff hU hV sdiff_subset u hη (by simpa only [zero_add] using hL) hη₁ hηV
  have hzero : ∀ᵐ x ∂volumeOn V, x ∈ O → u x = 0 := by
    apply (ae_restrict_iff' hO.measurableSet).mp
    simpa only [volumeOn, Measure.restrict_restrict hO.measurableSet, inter_comm O V] using hu
  filter_upwards [hzero] with x hx
  by_cases hxO : x ∈ O
  · rw [hx hxO, mul_zero]
  · have hfx : f x = 0 := by
      by_contra h
      have hQx : x ∈ Q := hfs ▸ h
      exact hxO (hQO (subset_closure hQx))
    simp only [η, hfx, sub_zero, one_mul]

end IsotropicDrift.Foundations.UnitCore
