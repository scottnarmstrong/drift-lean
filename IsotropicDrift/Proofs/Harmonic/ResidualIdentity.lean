/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Proofs.Harmonic.Tests
public import IsotropicDrift.Foundations.Flattening.Sobolev
import IsotropicDrift.Proofs.Harmonic.FlatTest
import IsotropicDrift.Proofs.Harmonic.Pairing
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.PoincareForms.ZeroTrace

/-! # The residual identity for a Laplacian test -/

public section

open PDE Filter Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Flattening Foundations.NeumannForms Foundations.HarnackCore

variable {d : ℕ}

private theorem smooth_test_grad_eq_zero {x : Vec d} {r : ℝ} (φ : testSpace x r)
    {y : Vec d} (hy : y ∉ euclideanBall x r) : classicalGradient φ.1 y = 0 := by
  ext i
  rw [classicalGradient_apply, fderiv_of_notMem_tsupport ℝ fun ht => hy (φ.2.2 ht)]
  rfl

private theorem eq_dot_zero_right (v : Vec d) : vecDot v 0 = 0 := by
  simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private theorem dot_sub_left (v w z : Vec d) : vecDot (v - w) z = vecDot v z - vecDot w z := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem dot_sub_right (v w z : Vec d) : vecDot v (w - z) = vecDot v w - vecDot v z := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem ae_zero_off_ball {U : Set (Vec d)} (hU : IsOpen U) {x : Vec d} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (u : H1Function U)
    (hu : ∀ y ∉ eBall x r, u y = 0) :
    ∀ᵐ y ∂volumeOn U, y ∉ eBall x R → u.grad y = 0 := by
  let V := (closure (eBall x r))ᶜ
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hZ := Foundations.PoincareForms.grad_ae_eq_zero_of_eqOn_zero (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (hV.inter hU) inter_subset_right u.toW1pFunction fun y hy =>
      hu y fun he => hy.1 (subset_closure he)
  have he : (volumeOn U).restrict V = volumeOn (V ∩ U) := by
    rw [volumeOn, Measure.restrict_restrict hV.measurableSet]
  have hZr : ∀ᵐ y ∂(volumeOn U).restrict V, u.grad y = 0 := by
    rw [he]
    exact hZ
  have hZ' := (ae_restrict_iff' (μ := volumeOn U) hV.measurableSet).mp hZr
  exact hZ'.mono fun y hy hy' => hy fun hy'' => hy' (eBall_closure_subset x hr hrR hy'')

/-- The Laplacian pairing splits into the exterior contrast pairing and
two pairings supported on the sampling balls. This is Section 8. -/
theorem harmonic_laplacian_residual_identity
    (hd : 0 < d) {ι : Type*} [Fintype ι] (x : Vec d) {s : ℝ} (hs : 0 < s)
    {K : Set (Vec d)} (hK : IsClosed K)
    (hΩ : IsOpen (eBall x (1.6 * s))) (A : SamplingFamily d ι (eBall x (1.6 * s)) 4.5)
    (hcore : K ∩ eBall x (1.58 * s) ⊆ A.coreUnion)
    (hdiam : ∀ i, A.radius i ≤ 0.0015 * s)
    (φ : testSpace x (155 / 100 * s))
    (hsub : euclideanBall x (155 / 100 * s) ⊆ eBall x (1.6 * s))
    (H : H1Function (eBall x (1.6 * s))) (p J Jall : Vec d → Vec d)
    (hp : GradMemL2On (eBall x (1.6 * s)) p)
    (hJ : GradMemL2On (eBall x (1.6 * s)) J)
    (hpH : H.grad =ᵐ[volumeOn (eBall x (1.6 * s) \ K)] p)
    (hJe : EqOn J Jall Kᶜ)
    (hweak : ∀ ψ : H10Function (eBall x (1.6 * s)),
      ∫ y in eBall x (1.6 * s), vecDot (Jall y) (ψ.grad y) = 0) :
    let v := (H10Function.ofContDiff hΩ φ.2.1.smooth φ.2.1.compact (φ.2.2.trans hsub)).toH1Function
    let D := classicalGradient φ.1
    let F := (A.flatH1 hΩ v).grad
    let V := ⋃ i, A.ball i
    (∫ y in euclideanBall x (155 / 100 * s), H y * lap φ.1 y) =
      -(∫ y in eBall x (1.6 * s), vecDot (p y - J y) (D y)) -
        (∫ y in V, vecDot (J y) (D y - F y)) -
        (∫ y in V, vecDot (H.grad y - p y) (D y)) := by
  let Ω := eBall x (1.6 * s)
  let Q := euclideanBall x (155 / 100 * s)
  let V := ⋃ i, A.ball i
  let v := (H10Function.ofContDiff hΩ φ.2.1.smooth φ.2.1.compact (φ.2.2.trans hsub)).toH1Function
  let D := classicalGradient φ.1
  let F := (A.flatH1 hΩ v).grad
  have he : (155 / 100 : ℝ) = 1.55 := by norm_num
  have hQ : Q = eBall x (1.55 * s) := by
    rw [show Q = euclideanBall x (155 / 100 * s) from rfl, he,
      eBall_eq_euclideanBall x (by positivity)]
  have hvzero : ∀ y ∉ eBall x (1.55 * s), v y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hQ ▸ φ.2.2 h)
  obtain ⟨ψ, hΩ', hψ, hψzero⟩ := A.exists_flatH10_on_ball (r := 1.55 * s) (R := 1.56 * s)
    rfl (by positivity) (by linarith only [hs]) (by linarith only [hs])
    (fun i => by linarith only [hdiam i, hs]) v hvzero
  have hψF : ψ.grad = F := congrArg H1Function.grad hψ
  have hFcore := A.ae_flatH1_grad_eq_zero_on_coreUnion hd hΩ v
  have hFout := ae_zero_off_ball hΩ (by positivity : 0 < 1.56 * s)
    (by linarith only [hs] : 1.56 * s < 1.58 * s) ψ.toH1Function hψzero
  have hFzero : ∀ᵐ y ∂volumeOn Ω, y ∈ K → F y = 0 := by
    filter_upwards [hFcore, hFout] with y h1 h2 hy
    by_cases h : y ∈ eBall x (1.58 * s)
    · exact h1 (hcore ⟨hy, h⟩)
    · simpa only [hψF] using h2 h
  have hw : (∫ y in Ω, vecDot (J y) (F y)) = 0 := by
    rw [← hweak ψ]
    refine integral_congr_ae (hFzero.mono fun y hy => ?_)
    rw [hψF]
    change vecDot (J y) (F y) = vecDot (Jall y) (F y)
    by_cases hz : y ∈ K
    · rw [hy hz, eq_dot_zero_right, eq_dot_zero_right]
    · rw [hJe hz]
  have hD : GradMemL2On Ω D := v.gradMemL2
  have hF : GradMemL2On Ω F := (A.flatH1 hΩ v).gradMemL2
  have hV : MeasurableSet V := MeasurableSet.iUnion fun _ => measurableSet_euclideanBall _ _
  have hVΩ : V ⊆ Ω := iUnion_subset fun i => A.ball_subset i
  have hQ' : MeasurableSet Q := measurableSet_euclideanBall _ _
  have hQeq : (∫ y in Q, H y * lap φ.1 y) = -∫ y in Ω, vecDot (H.grad y) (D y) := by
    have hh := integral_fill_mul_laplacian (H.restrict (isOpen_euclideanBall _ _) hsub) φ
    simp only [H1Function.restrict_apply, H1Function.restrict_grad] at hh
    calc
      _ = -∫ y in Q, vecDot (H.grad y) (D y) := hh
      _ = _ := ?_
    congr 1
    symm
    exact harmonic_integral_restrict_of_zero hQ' hsub (Eventually.of_forall fun y hy => by
      rw [show D y = 0 from smooth_test_grad_eq_zero φ hy, eq_dot_zero_right])
  have hDFeq : (∫ y in Ω, vecDot (J y) (D y - F y)) =
      ∫ y in V, vecDot (J y) (D y - F y) :=
    harmonic_integral_restrict_of_zero hV hVΩ (Eventually.of_forall fun y hy => by
      change vecDot (J y) (v.grad y - (A.flatH1 hΩ v).grad y) = 0
      rw [A.flatH1_grad_eq_of_notMem_union hΩ v hy, sub_self, eq_dot_zero_right])
  have hHp : ∀ᵐ y ∂volumeOn Ω, y ∉ K → H.grad y = p y := by
    apply (ae_restrict_iff' (μ := volumeOn Ω) hK.measurableSet.compl).mp
    rwa [volumeOn, Measure.restrict_restrict hK.measurableSet.compl, inter_comm, ← Set.sdiff_eq]
  have hHDeq : (∫ y in Ω, vecDot (H.grad y - p y) (D y)) =
      ∫ y in V, vecDot (H.grad y - p y) (D y) := by
    apply harmonic_integral_restrict_of_zero hV hVΩ
    filter_upwards [hHp] with y hy hyV
    by_cases h : y ∈ K
    · have hnot : y ∉ Q := fun hyQ => hyV (show y ∈ V from by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcore ⟨h, eBall_mono_radius x
          (by linarith only [hs]) (hQ ▸ hyQ)⟩)
        exact mem_iUnion.mpr ⟨i, A.core_subset i hi⟩)
      rw [show D y = 0 from smooth_test_grad_eq_zero φ hnot, eq_dot_zero_right]
    · simp only [hy h, sub_self, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  dsimp only
  change _ = -(∫ y in Ω, vecDot (p y - J y) (D y)) -
    (∫ y in V, vecDot (J y) (D y - F y)) - (∫ y in V, vecDot (H.grad y - p y) (D y))
  rw [hQeq, ← hDFeq, ← hHDeq]
  simp_rw [dot_sub_left, dot_sub_right]
  rw [integral_sub (integrableOn_vecDot_of_memVectorL2On hp hD)
    (integrableOn_vecDot_of_memVectorL2On hJ hD),
    integral_sub (integrableOn_vecDot_of_memVectorL2On hJ hD)
      (integrableOn_vecDot_of_memVectorL2On hJ hF),
    integral_sub (integrableOn_vecDot_of_memVectorL2On H.gradMemL2 hD)
      (integrableOn_vecDot_of_memVectorL2On hp hD), hw]
  ring

end IsotropicDrift.Construction

end
