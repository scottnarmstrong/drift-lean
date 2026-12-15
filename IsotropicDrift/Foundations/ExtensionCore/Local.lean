/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Global
public import IsotropicDrift.Foundations.ExtensionCore.Locality
import IsotropicDrift.Foundations.ExtensionCore.LocalData
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Local Sobolev extension on the padded observation ball

Section 8. A cutoff leaves every averaging ball
of the target unchanged. Both weak Sobolev regularity and the
higher-gradient estimate hold for data on the padded ball alone.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open PDE Set MeasureTheory Construction Extension Filter
open scoped ENNReal Topology

/-- Part (ii) of the extension estimate on (B_R(z)) with observation
radius (1.05R). The value exponent and gradient exponent may differ
as in the (H^1) clause of part (i). -/
theorem extension_local {d : ℕ} (hd : 3 ≤ d) {θ P p q : ℝ}
    (hθ : 0 < θ) (hP : 0 ≤ P) (hp : 3 / 2 < p) (hq : 3 / 2 < q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {Bs : Set (Label d)}, (obstacleSet Bs)ᶜ.Nonempty →
        volume (frontier (obstacleSet Bs)) = 0 →
        (∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
          (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal) →
        (∀ (z : Vec d) (r : ℝ), 0 < r →
          ∀ v : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
            (⨅ a : ℝ, eLpNorm (fun y => v y - a) (3 / 2)
              (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
                ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) v.grad) →
        (∀ x ∈ interior (obstacleSet Bs), ∃ β ∈ Bs, x ∈ closure (eBall β.center β.radius)) →
        (∀ β ∈ Bs, ∀ x ∈ closure (eBall β.center β.radius),
          exteriorDepth (obstacleSet Bs)ᶜ x ≤ 2.1 * β.radius) →
        ∀ (z : Vec d) (R : ℝ), 0 < R →
          (∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall z R).Nonempty →
            β.radius ≤ etaExt d * R) →
          ∀ u : W1pFunction (eBall z (1.05 * R) \ obstacleSet Bs) (ENNReal.ofReal p),
            GradMemLpOn (eBall z (1.05 * R) \ obstacleSet Bs) (ENNReal.ofReal q) u.grad →
            ∃ w : W1pFunction (eBall z R) (ENNReal.ofReal p),
              w.toFun = extend Bs u ∧ w.grad = piecewiseGradient Bs u u.grad ∧
              EqOn w.toFun u.toFun (eBall z R \ obstacleSet Bs) ∧
              EqOn w.grad u.grad (eBall z R \ obstacleSet Bs) ∧
              GradMemLpOn (eBall z R) (ENNReal.ofReal q) w.grad ∧
              vecLpNorm (ENNReal.ofReal q) (eBall z R) w.grad ≤
                C * vecLpNorm (ENNReal.ofReal q) (eBall z (1.05 * R) \ obstacleSet Bs) u.grad ∧
              eLpNorm w (ENNReal.ofReal p) (volumeOn (eBall z R)) ≤
                C * eLpNorm u (ENNReal.ofReal p) (volumeOn (eBall z (1.05 * R) \ obstacleSet Bs)) := by
  classical
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith only [hp])
  obtain ⟨C, hC, hN⟩ := extend_piecewise_norms hd hθ hP hp hq
  obtain ⟨_, _, hN'⟩ := extend_piecewise_norms hd hθ hP hp hp
  refine ⟨C, hC, ?_⟩
  intro Bs hne hwall hdens hclear hcover hdepth z R hR hsmall
  let K := obstacleSet Bs
  let E := Kᶜ
  let U := euclideanBall z R
  let V := euclideanBall z (1.05 * R)
  let H := euclideanClosedBall z (1.01 * R)
  let O := U ∩ interior K
  have hU : IsOpen U := isOpen_euclideanBall _ _
  have hV : IsOpen V := isOpen_euclideanBall _ _
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hUV : U ⊆ V := euclideanBall_mono hR.le (by linarith only [hR])
  have hUH : U ⊆ H := (euclideanBall_mono hR.le (by linarith only [hR])).trans
    (euclideanBall_subset_euclideanClosedBall _ _)
  have hHV : H ⊆ V := euclideanClosedBall_subset_euclideanBall (by positivity) (by linarith only [hR])
  have hH : IsCompact H := isCompact_euclideanClosedBall _ (by positivity)
  have hUeq : eBall z R = U := GoodLambda.eBall_eq_roundBall z hR
  have hVeq : eBall z (1.05 * R) = V := GoodLambda.eBall_eq_roundBall z (by positivity)
  have hobs (x : Vec d) (hx : x ∈ O) :
      euclideanBall x (3 * cZero d * exteriorDepth E x) ⊆ H := by
    apply (padded_ball_subset hd hne hcover hdepth hR hsmall (x := x) ?_).trans
      (euclideanBall_subset_euclideanClosedBall _ _)
    rw [hUeq]
    exact hx
  have hobsV (x : Vec d) (hx : x ∈ O) :
      euclideanBall x (3 * cZero d * exteriorDepth E x) ⊆ V := (hobs x hx).trans hHV
  rw [hUeq, hVeq]
  intro u hu
  obtain ⟨v, hv, hvg⟩ := exists_cutoff_exterior_data hE hV hH hHV hp₁ u
  let F := extend Bs u
  let F' := extend Bs v
  let G := piecewiseGradient Bs u u.grad
  let G' := piecewiseGradient Bs v v.grad
  have hFE : EqOn F F' (U ∩ E) := fun x hx =>
    (extend_eq Bs u hx.2).trans ((hv ⟨hUH hx.1, hx.2⟩).symm.trans (extend_eq Bs v hx.2).symm)
  have hFO : EqOn F F' O := by
    intro x hx
    have hxc : x ∉ closure E := by simpa only [E, closure_compl, notMem_compl_iff] using hx.2
    have ht := exteriorDepth_pos hne hxc
    have hA := four_thirds_le_cZero hd
    have hsub : euclideanBall x (3 * exteriorDepth E x) ⊆ H :=
      (euclideanBall_mono (by positivity : 0 ≤ 3 * exteriorDepth E x)
        (mul_le_mul_of_nonneg_right (by linarith only [hA] : 3 ≤ 3 * cZero d) ht.le)).trans (hobs x hx)
    exact exteriorFill_eq_of_ae_eq_on_ball hne hxc cutoff_eq_zero
      (ae_restrict_of_forall_mem ((isOpen_euclideanBall _ _).inter hE).measurableSet
        (fun y hy => (hv ⟨hsub hy.1, hy.2⟩).symm))
  have hGE : EqOn G G' (U ∩ E) := by
    intro x hx
    have hi : x ∉ interior K := fun hi => hx.2 (interior_subset hi)
    change piecewiseGradient Bs u u.grad x = piecewiseGradient Bs v v.grad x
    rw [piecewiseGradient, piecewiseGradient, ite_eq_right hi, ite_eq_right hi]
    exact (hvg ⟨hUH hx.1, hx.2⟩).symm
  have hGO : EqOn G G' O := by
    intro x hx
    have hOpen : IsOpen O := hU.inter isOpen_interior
    have hF := (hFO.eventuallyEq_of_mem (hOpen.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
    change piecewiseGradient Bs u u.grad x = piecewiseGradient Bs v v.grad x
    rw [piecewiseGradient, piecewiseGradient, ite_eq_left hx.2, ite_eq_left hx.2]
    funext i
    exact congrArg (fun L => L (basisVec i)) hF
  have hFae : F =ᵐ[volumeOn U] F' := by
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hwall)] with x hx hxf
    by_cases he : x ∈ E
    · exact hFE ⟨hx, he⟩
    · apply hFO
      refine ⟨hx, ?_⟩
      by_contra hi
      exact hxf ⟨subset_closure (notMem_compl_iff.mp he), hi⟩
  have hGae : G =ᵐ[volumeOn U] G' := by
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hwall)] with x hx hxf
    by_cases he : x ∈ E
    · exact hGE ⟨hx, he⟩
    · apply hGO
      refine ⟨hx, ?_⟩
      by_contra hi
      exact hxf ⟨subset_closure (notMem_compl_iff.mp he), hi⟩
  have hweak' : HasWeakGradientOn U F' G' :=
    (extend_hasWeakGradient hd hθ hP hp hne hwall hdens hclear v).restrict hU (subset_univ U)
  have hweak : HasWeakGradientOn U F G := by
    intro i f hf hfc hft
    have hvf := integral_congr_ae (hFae.mono fun x hx => congrArg (· * fderiv ℝ f x (basisVec i)) hx)
    have hgf := integral_congr_ae (hGae.mono fun x hx => congrArg (fun e : Vec d => e i * f x) hx)
    change (∫ x, F x * fderiv ℝ f x (basisVec i) ∂volumeOn U) = -∫ x, G x i * f x ∂volumeOn U
    rw [hvf, hgf]
    exact hweak' i f hf hfc hft
  obtain ⟨hFm, hGm, hFbound, hGbound⟩ := hN hU hV hUV hne hwall hdens hclear hobsV u hu
  obtain ⟨_, hGm', _, _⟩ := hN' hU hV hUV hne hwall hdens hclear hobsV u u.gradMemLp
  refine ⟨⟨F, G, hFm, hGm', hweak⟩, rfl, rfl, fun _ hx => extend_eq Bs u hx.2,
    ?_, hGm, hGbound, hFbound⟩
  intro x hx
  change piecewiseGradient Bs u u.grad x = u.grad x
  rw [piecewiseGradient, ite_eq_right (fun hi => hx.2 (interior_subset hi))]

end IsotropicDrift.Foundations.ExtensionCore

end
