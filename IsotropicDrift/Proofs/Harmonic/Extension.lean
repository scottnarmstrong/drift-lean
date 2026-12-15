/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import IsotropicDrift.Foundations.SobolevAdapt.LocalProduct
import PDEFoundation.Sobolev.H1.ZeroBoundaryCutoff
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Local extension for harmonic approximation

The cutoff in Section 8 is identically one on the entire larger ball on the
right of the local extension estimate. Its transition lies outside that
ball, so no cutoff error enters the gradient bound.
-/

public section

open PDE Set MeasureTheory Filter IsotropicDrift.GoodLambda
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem exists_extension_cutoff (x : Vec d) {s : ℝ} (hs : 0 < s) :
    ∃ ζ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ eBall x (4 * s) ∧ EqOn ζ 1 (eBall x (1.05 * (1.9 * s))) := by
  have h₁ : 0 < 1.05 * (1.9 * s) := by positivity
  have h₂ : 0 < 2 * s := by positivity
  have hsub : closure (euclideanBall x (1.05 * (1.9 * s))) ⊆ euclideanBall x (2 * s) :=
    (closure_minimal (euclideanBall_subset_euclideanClosedBall x _)
      (isClosed_euclideanClosedBall x _)).trans
      (euclideanClosedBall_subset_euclideanBall h₁.le (by linarith only [hs]))
  obtain ⟨ζ, hζ, -, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (isOpen_euclideanBall x (2 * s))
      isClosed_closure hsub
  have hts : tsupport ζ ⊆ euclideanClosedBall x (2 * s) := by
    unfold tsupport
    rw [hsupport]
    exact closure_minimal (euclideanBall_subset_euclideanClosedBall x _) (isClosed_euclideanClosedBall x _)
  rw [eBall_eq_roundBall x (by positivity : 0 < 4 * s), eBall_eq_roundBall x h₁]
  exact ⟨ζ, hζ, (isCompact_euclideanClosedBall x h₂.le).of_isClosed_subset
    (isClosed_tsupport ζ) hts, hts.trans
      (euclideanClosedBall_subset_euclideanBall h₂.le (by linarith only [hs])),
    fun y hy => (hone y).1 (subset_closure hy)⟩

/-- Part (ii) of the extension specification supplies the fill on the
concentric ball of radius `1.9 s`, with the original exterior gradient
on the larger ball on the right of the estimate. -/
theorem exists_harmonic_local_extension
    {κ : KitConstants d} {p : ConstructionParams d}
    {ext : Set (Label d) → (Vec d → ℝ) → Vec d → ℝ}
    (hExt : ExtSpec κ p ext) (hp : κ.Standing p)
    {n : ℕ} {Bs : Set (Label d)} (hBs : IsFixedObstacleBalls p n Bs)
    (x : Vec d) {s : ℝ} (hs : 0 < s)
    (hrad : ∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall x (2 * s)).Nonempty →
      β.radius ≤ etaExt d * s) (h : H1Function (eBall x (4 * s))) :
    ∃ H : H1Function (eBall x (1.9 * s)),
      EqOn H.toFun h.toFun (eBall x (1.9 * s) \ obstacleSet Bs) ∧
      vecLpNorm 2 (eBall x (1.9 * s)) H.grad ≤
        ENNReal.ofReal κ.C * vecLpNorm 2 (eBall x (4 * s) \ obstacleSet Bs) h.grad := by
  let U := eBall x (4 * s)
  let B := eBall x (1.9 * s)
  let B' := eBall x (1.05 * (1.9 * s))
  let K := obstacleSet Bs
  have hU : IsOpenBoundedConvexDomain U := by
    rw [show U = euclideanBall x (4 * s) from eBall_eq_roundBall x (by positivity)]
    exact isOpenBoundedConvexDomain_euclideanBall x (by positivity)
  have hB : IsOpen B := by
    rw [show B = euclideanBall x (1.9 * s) from eBall_eq_roundBall x (by positivity)]
    exact isOpen_euclideanBall _ _
  have hB' : IsOpen B' := by
    rw [show B' = euclideanBall x (1.05 * (1.9 * s)) from eBall_eq_roundBall x (by positivity)]
    exact isOpen_euclideanBall _ _
  have hBU : B ⊆ B' := fun _ hy => lt_of_lt_of_le hy
    (show 1.9 * s ≤ 1.05 * (1.9 * s) by linarith only [hs])
  have hB'U : B' ⊆ U := fun _ hy => lt_of_lt_of_le hy
    (show 1.05 * (1.9 * s) ≤ 4 * s by linarith only [hs])
  obtain ⟨ζ, hζ, hζc, hζU, hζone⟩ := exists_extension_cutoff x hs
  let w := h.mulContDiffHasCompactSupportToH10 hU hζ hζc hζU
  let w₀ := w.zeroExtendToH1 isOpen_univ hU.isOpen (subset_univ U)
  let u := w₀.toW1pFunction.restrict isClosed_closure.isOpen_compl (subset_univ Kᶜ)
  have hu : u.toFun = U.indicator w.toH1Function.toFun := rfl
  have hDu : u.grad = U.indicator w.toH1Function.grad := rfl
  have hvalue : EqOn u.toFun h.toFun B' := by
    intro y hy
    rw [hu, indicator_of_mem (hB'U hy)]
    simp only [w, H1Function.mulContDiffHasCompactSupportToH10_toFun, hζone hy, Pi.one_apply, one_mul]
  have hgrad : EqOn u.grad h.grad B' := by
    intro y hy
    have he : ζ =ᶠ[nhds y] (1 : Vec d → ℝ) :=
      Filter.mem_of_superset (hB'.mem_nhds hy) hζone
    have hg : classicalGradient ζ y = 0 := by
      ext i
      rw [classicalGradient_apply, Filter.EventuallyEq.fderiv_eq he]
      simp
    rw [hDu, indicator_of_mem (hB'U hy)]
    simp only [w, H1Function.mulContDiffHasCompactSupportToH10_grad, hζone hy,
      hg, Pi.one_apply, one_smul, smul_zero, add_zero]
  have heta : 0 ≤ etaExt d := by unfold etaExt cZero cRad; positivity
  have hrad' : ∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ B).Nonempty →
      β.radius ≤ etaExt d * (1.9 * s) := by
    intro β hβ hm
    have hsub : B ⊆ eBall x (2 * s) := fun _ hy => lt_of_lt_of_le hy
      (show 1.9 * s ≤ 2 * s by linarith only [hs])
    exact (hrad β hβ (hm.mono (inter_subset_inter_right _ hsub))).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hs]) heta)
  have hdata := hExt hp n Bs hBs
  obtain ⟨DT, hDT, hT, hDT₂, hbound, _⟩ :=
    (hdata.2.2.2.2.2.2.2.1 x (1.9 * s) (by positivity) hrad').2 2 (mem_insert _ _) u
  let Tu : W1pFunction (univ : Set (Vec d)) 2 :=
    ⟨ext Bs u, DT, by simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using hT, hDT₂, hDT⟩
  let H := Tu.toH1Function.restrict hB (subset_univ B)
  refine ⟨H, ?_, hbound.trans ?_⟩
  · intro y hy
    change ext Bs u y = h y
    rw [hdata.1 u y hy.2]
    exact hvalue (hBU hy.1)
  · apply mul_le_mul_right
    apply le_trans (b := vecLpNorm 2 (B' \ K) h.grad)
    · apply le_of_eq
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem (hB'.measurableSet.diff isClosed_closure.measurableSet)]
        with y hy
      exact congrArg vecEuclideanNorm (hgrad hy.1)
    · exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (sdiff_subset_sdiff_left hB'U))

end IsotropicDrift.Construction
