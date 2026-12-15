/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Foundations.ExtensionCore.Kernel
import IsotropicDrift.Foundations.ExtensionCore.Core
import IsotropicDrift.Proofs.Extension.Analytic
import IsotropicDrift.Proofs.Extension.Borel
import IsotropicDrift.Proofs.FixedObstacle.Decision

/-!
# The kit specification for the cutoff extension

Read the estimates of the extension core with one uniform constant.
The fixed-obstacle geometry and the clearing Poincaré inequality enter
as the inputs to the core.
-/

public section

open MeasureTheory hiding extend
open PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.ExtensionCore Foundations.Extension

variable {d : ℕ}

/-- The Sobolev and Borel clauses of the kit follow from the core inputs.
The bound can be enlarged to the common kit constant. -/
theorem extend_spec_of_core_inputs (hd : 3 ≤ d) {θ P : ℝ} (hθ : 0 < θ) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : KitConstants d), C ≤ κ.C → ∀ p : ConstructionParams d,
      (κ.Standing p →
        ∀ n Bs, IsFixedObstacleBalls p n Bs → (obstacleSet Bs)ᶜ.Nonempty) →
      (κ.Standing p →
        ∀ n Bs, IsFixedObstacleBalls p n Bs →
          ∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0,
            θ * (volume (euclideanBall z r)).toReal ≤
              (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal) →
      (κ.Standing p →
        ∀ n Bs, IsFixedObstacleBalls p n Bs →
          ∀ β ∈ Bs, ∀ x ∈ closure (eBall β.center β.radius),
            exteriorDepth (obstacleSet Bs)ᶜ x ≤ 2.1 * β.radius) →
      (κ.Standing p →
        ∀ n Bs, IsFixedObstacleBalls p n Bs →
          ∀ (z : Vec d) (r : ℝ), 0 < r →
          ∀ v : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
            (⨅ a : ℝ, eLpNorm (fun y => v y - a) (3 / 2)
              (volume.restrict (eBall z r \ obstacleSet Bs))) ≤ ENNReal.ofReal (P * r) *
                vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) v.grad) →
      (κ.Standing p →
        ∀ n Bs, IsFixedObstacleBalls p n Bs → ∀ x ∈ interior (obstacleSet Bs),
          ∃ β ∈ Bs, x ∈ closure (eBall β.center β.radius)) →
      (κ.Standing p →
        ∀ n Bs, IsFixedObstacleBalls p n Bs → volume (frontier (obstacleSet Bs)) = 0) →
      ExtSpec κ p extend := by
  obtain ⟨C, hC, hcore⟩ := extension_core hd hθ hP
  refine ⟨C, hC, ?_⟩
  intro κ hκ p hne hden hdepth hclear hcover hwall hp n Bs hBs
  have hn := hne hp n Bs hBs
  have hw := hwall hp n Bs hBs
  have h (n' : ℕ) (Bs' : Set (Label d)) (hBs' : IsFixedObstacleBalls p n' Bs') :=
    hcore (hne hp n' Bs' hBs') (hden hp n' Bs' hBs') (hdepth hp n' Bs' hBs')
      (hclear hp n' Bs' hBs') (hcover hp n' Bs' hBs') (hwall hp n' Bs' hBs')
  obtain ⟨hext, hconst, hlin, _, hglobal, hmixed, hlocal⟩ := h n Bs hBs
  have hmono (a : ℝ≥0∞) : ENNReal.ofReal C * a ≤ ENNReal.ofReal κ.C * a :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal hκ) a
  refine ⟨fun u x hx => hext u hx, fun a => EventuallyEq.of_eq (hconst a), ?_,
    fun _ _ _ _ huv => extend_ae_eq_of_exterior_ae_eq hn hw huv, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq u v a
    exact EventuallyEq.of_eq (hlin q hq u v a)
  · intro O hO z q hq u
    exact EventuallyEq.of_eq (extend_actScalar Bs u hO z)
  · intro q hq u
    obtain ⟨w, hw', _, _, hD, hL⟩ := hglobal q hq u
    refine ⟨w.grad, ?_, w.gradMemLp, hw' ▸ w.hasWeakGradient,
      hD.trans (hmono _), (hw' ▸ hL).trans (hmono _)⟩
    rw [← hw', ← Measure.restrict_univ (μ := volume)]
    exact w.memLp
  · intro q hq hq₂ u hu
    obtain ⟨w, hw', hD⟩ := hmixed q hq hq₂ u hu
    exact extension_mixed_memLp hu w hw' (hD.trans (hmono _))
  · intro z R hR hsmall
    obtain ⟨hdep, hnorm, _⟩ := hlocal z R hR hsmall
    refine ⟨fun _ _ u v huv => hdep u v huv, ?_⟩
    intro q hq u
    let V := eBall z (1.05 * R) \ obstacleSet Bs
    have hV : IsOpen V := (isOpen_eBall z _).sdiff isClosed_closure
    let v := u.restrict hV (sdiff_subset_compl _ _)
    obtain ⟨w, hw', _, _, _, _⟩ := hglobal q hq u
    obtain ⟨w', hv', _, _, hD, hL⟩ := hnorm q hq v
    exact extension_local_readout hd hq u w hw' w' hv' (hD.trans (hmono _)) (hL.trans (hmono _))
  · intro n'
    apply extend_borel_in_sobolev_data hd (hne hp n') (hwall hp n')
    intro Bs' hBs' q hq u
    obtain ⟨w, hw', _, _, _, _⟩ := (h n' Bs' hBs').2.2.2.2.1 q hq u
    rw [← hw', ← Measure.restrict_univ (μ := volume)]
    exact w.memLp

end IsotropicDrift.Construction

end
