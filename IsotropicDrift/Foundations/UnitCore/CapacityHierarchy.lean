/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import Mathlib.MeasureTheory.Function.EssSup
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.UnitCore.ConductorDecay
import IsotropicDrift.Foundations.UnitCore.QuotientRamp
import IsotropicDrift.Foundations.UnitCore.ExteriorSobolev
import IsotropicDrift.Proofs.Hierarchy.HalfVolume
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# The capacitary decay claim for a repair ball

This is the claim in Section 13. The closed collapsed balls
give the cutoff, l.hierarchy(c) supplies the exterior volume, and the
remaining two external inputs are e.rep.sob and the local zero-drift
conclusion of t.harnack.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open Construction RoughDrift

private theorem forHierarchyScales_combine {d : ℕ}
    {P Q R : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (hp : ForHierarchyScales d P) (hq : ForHierarchyScales d Q)
    (h : ∀ K α S, P K α S → Q K α S → R K α S) : ForHierarchyScales d R := by
  unfold ForHierarchyScales EventuallyDim at *
  filter_upwards [hp, hq] with γ hp hq
  filter_upwards [hp, hq] with c hp hq
  filter_upwards [hp, hq] with rSep hp hq
  filter_upwards [hp, hq] with cShell hp hq
  filter_upwards [hp, hq] with cDrift hp hq
  filter_upwards [hp, hq] with cCap hp hq
  filter_upwards [hp, hq] with cDepth hp hq
  filter_upwards [hp, hq] with c₀ hp hq
  intro K hγ hc hr hShell h₀ E hDrift hCap hDepth α hα hαd
  have hp' := hp K hγ hc hr hShell h₀ E hDrift hCap hDepth α hα hαd
  have hq' := hq K hγ hc hr hShell h₀ E hDrift hCap hDepth α hα hαd
  unfold EventuallyScales at *
  filter_upwards [hp', hq'] with m hp' hq'
  filter_upwards [hp', hq'] with η hp' hq'
  exact fun S hS => h K α S (hp' S hS) (hq' S hS)

private theorem round_eBall {d : ℕ} (x : Vec d) {r : ℝ} (hr : 0 < r) :
    eBall x r = euclideanBall x r := by
  ext y
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm

private theorem round_closedEBall {d : ℕ} (x : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    closedEBall x r = euclideanClosedBall x r := by
  ext y
  exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm

private theorem euclidean_triangle {d : ℕ} (a b c : Vec d) :
    vecEuclideanNorm (a - c) ≤ vecEuclideanNorm (a - b) + vecEuclideanNorm (b - c) := by
  rw [← sub_add_sub_cancel a b c]
  exact vecEuclideanNorm_add_le _ _

/-- The conductor estimate in Section 13, with explicit
e.rep.sob and the local t.harnack band (Section 4). The obstacle inclusions are p.fixed(b), Section 7. -/
theorem capacitary_decay_of_hierarchy (d : ℕ) (hd : 3 ≤ d) (Λ CH : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun _ _ S =>
    ∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ (z c x : Vec d) (R ℓ : ℝ), 0 < R → 0 < ℓ →
      let W := euclideanBall z (2 * R)
      let B := euclideanBall z (8 * R)
      let G := euclideanClosedBall c ℓ
      let D := vecEuclideanNorm (x - c)
      let V := euclideanBall x (0.8 * D)
      let T := euclideanBall x (0.2 * D)
      G ⊆ W → x ∈ W → 5 * ℓ ≤ D →
    ∀ Ω ⊆ W, euclideanBall c (1.14 * ℓ) \ G ⊆ Ω →
      (∀ β ∈ H, (closedEBall β.center (2.10 * β.radius) ∩
        (euclideanBall c (1.14 * ℓ) \ G)).Nonempty → 2.10 * β.radius ≤ 0.0001 * ℓ) →
      (∀ β ∈ H, (eBall β.center (3 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.0001 * D) →
    ∀ K : Set (Vec d), MeasurableSet K → ballUnion 2.10 H ⊆ K → K ⊆ ballUnion 2.6 H →
      (∀ w : H1Function (univ : Set (Vec d)),
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Kᶜ)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Kᶜ)).toReal) →
    ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ → IsBoundedCoercive a B κ M →
      (∀ᵐ x ∂volumeOn B, x ∉ ballUnion 2.10 H → ∀ ξ : Vec d,
        (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
        vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ) →
      (∀ h : H1Function V, IsWeakDivergenceFormHarmonicOn a V h →
        (∀ᵐ y ∂volumeOn V, 0 < h y) →
        ∃ lo hi, hi - lo ≤ CH ∧ ∀ᵐ y ∂volumeOn T, Real.log (h y) ∈ Icc lo hi) →
    ∃ p : H10Function B,
      (∀ᵐ y ∂volumeOn G, p y = 1) ∧
      (∀ v : H10Function B, (∀ᵐ y ∂volumeOn G, v y = 0) →
        ∫ y in B, vecDot (matVecMul (a y) (p.grad y)) (v.grad y) = 0) ∧
      (∀ᵐ y ∂volumeOn B, p y ∈ Icc (0 : ℝ) 1) ∧
      essSup p.toFun (volumeOn T) ≤ C * (ℓ / D) ^ (d - 2) := by
  obtain ⟨C, hC, hdecay⟩ := exists_conductor_potential_decay d hd Λ CH
  refine ⟨C, hC, forHierarchyScales_combine (exists_conductor_quotient_ramp hd)
    (hierarchy_half_volume hd) ?_⟩
  intro _ _ S hramp hhalf n H hH z c x R ℓ hR hℓ W B G D V T hGW hxW hℓD Ω hΩW hcol hsmall hfar
    K hK hK₁ hK₂ hSob a κ M hκ ha hsharp hHarnack
  have hD : 0 < D := (mul_pos (by norm_num : (0 : ℝ) < 5) hℓ).trans_le hℓD
  have h2R : 0 < 2 * R := mul_pos two_pos hR
  have h8R : 0 < 8 * R := mul_pos (by norm_num) hR
  have hcG : c ∈ G := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hℓ.le).mpr (by
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; exact hℓ.le)
  have hcW := (mem_euclideanBall_iff_vecEuclideanNorm_lt h2R).mp (hGW hcG)
  have hxW' := (mem_euclideanBall_iff_vecEuclideanNorm_lt h2R).mp hxW
  have hDR : D ≤ 4 * R := by
    have ht := euclidean_triangle x z c
    rw [vecEuclideanNorm_sub_comm z c] at ht
    linarith only [ht, hcW, hxW']
  have hWB : W ⊆ B := euclideanBall_mono h2R.le (by linarith only [hR])
  have hGB := hGW.trans hWB
  have hTV : T ⊆ V := euclideanBall_mono (mul_nonneg (by norm_num) hD.le) (by linarith only [hD])
  have hVB : V ⊆ B \ G := by
    intro y hy
    have hyx := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) hD)).mp hy
    refine ⟨(mem_euclideanBall_iff_vecEuclideanNorm_lt h8R).mpr ?_, ?_⟩
    · have ht := euclidean_triangle y x z
      linarith only [ht, hyx, hxW', hDR, hR]
    · intro hyG
      have hyc := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hℓ.le).mp hyG
      have ht := euclidean_triangle x y c
      rw [vecEuclideanNorm_sub_comm x y] at ht
      linarith only [ht, hyx, hyc, hℓD]
  have hvol : volume T / 2 ≤ volume (T \ ballUnion 2.6 H) := by
    have hRad : 1 ≤ cRad d := by
      unfold cRad
      have h : (0 : ℝ) ≤ 12 ^ d := by positivity
      linarith only [h]
    have hAttach : 1 ≤ cAttach d := hRad.trans ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
      (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
    have hθ : (2.6 : ℝ) ≤ 6 * cRad d * cAttach d := by
      have hl := mul_le_mul hRad hAttach (by norm_num) (zero_le_one.trans hRad)
      linarith only [hl]
    have hp : 0 < 0.2 * D := mul_pos (by norm_num) hD
    change volume (euclideanBall x (0.2 * D)) / 2 ≤
      volume (euclideanBall x (0.2 * D) \ ballUnion 2.6 H)
    rw [← round_eBall x hp]
    apply hhalf n H hH x (0.2 * D) (mul_pos (by norm_num) hD) 2.6 (by norm_num) hθ
    intro β hβ hmeet
    obtain ⟨y, hy, hyx⟩ := hmeet
    have hβpos := (hH.1.1 β hβ).1
    have hyT : y ∈ T := by
      change y ∈ euclideanBall x (0.2 * D)
      rwa [← round_eBall x hp]
    have hV : y ∈ V := hTV hyT
    have hsmallβ := hfar β hβ ⟨y, (show vecEuclideanNorm (y - β.center) < 2.6 * β.radius from hy).trans
      (by linarith only [hβpos]), hV⟩
    linarith only [hsmallβ, hD]
  let E := B \ K
  have hB : IsOpen B := isOpen_euclideanBall _ _
  have hE : MeasurableSet E := hB.measurableSet.diff hK
  have hEsub : E ⊆ B := sdiff_subset
  have hBbb : Bornology.IsBounded B := Metric.isBounded_ball.subset (euclideanBall_subset_supBall h8R)
  have hEell : ∀ᵐ x ∂volumeOn E, ∀ v : Vec d,
      (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (a x) v) := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hEsub) hsharp, ae_restrict_mem hE] with x hx hxE v
    exact (hx (fun h => hxE.2 (hK₁ h)) v).1
  have hcolpos : 0 < 1.14 * ℓ := mul_pos (by norm_num) hℓ
  obtain ⟨ξ, hLip, hs, hOne, hGrad, hOld⟩ := hramp n H hH c ℓ hℓ (by
    simpa only [round_eBall c hcolpos, round_closedEBall c hℓ.le] using hsmall)
  rw [round_eBall c hcolpos] at hs
  rw [round_closedEBall c hℓ.le] at hOne
  have hξB : tsupport ξ ⊆ B := by
    intro y hy
    by_cases hyG : y ∈ G
    · exact hGB hyG
    · exact hWB (hΩW (hcol ⟨hs hy, hyG⟩))
  have hξύ : ∀ᵐ y ∂volumeOn B, classicalGradient ξ y ≠ 0 → ∀ v : Vec d,
      (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (a y) v) ∧
      vecEuclideanNorm (matVecMul (a y) v) ≤ 2 * vecEuclideanNorm v := by
    filter_upwards [hsharp] with y hy hgrad
    apply hy
    intro hb
    obtain ⟨β, hβ, hm⟩ := mem_iUnion₂.mp hb
    exact hgrad (hOld β hβ y hm)
  have hvol' : volume T / 2 ≤ volume (T ∩ E) := hvol.trans (measure_mono fun y hy =>
    ⟨hy.1, hVB (hTV hy.1) |>.1, fun hk => hy.2 (hK₂ hk)⟩)
  apply hdecay B E hB hBbb hE hEsub a κ M hκ ha hEell ?_ c x ℓ D hℓ hℓD hGB hVB hvol'
    hHarnack ξ hLip hs hξB hOne hGrad hξύ
  intro w
  apply exterior_sobolev_for_zero_extension hd hB hK hE (subset_rfl : E ⊆ B \ K)
    (subset_rfl : E ⊆ E) hSob w
  simp [E, volumeOn]

end IsotropicDrift.Foundations.UnitCore
