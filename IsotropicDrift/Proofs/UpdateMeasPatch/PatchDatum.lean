/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
public import IsotropicDrift.Proofs.UpdateMeasPatch.PatchE
public import IsotropicDrift.Foundations.PatchA.Datum
import IsotropicDrift.Foundations.PatchA.Cutoffs

/-!
# The data of `l.patch` depend on `d_F` only through its cut-off to the equation ball

The cutoff gradients vanish off the annuli, which lie in `B_{1.65} ⊆ B_{1.8}`, and the mask
`Π_D χ` vanishes off `B_{1.65}`.  Hence the data `f_j`, the current `J` and the error `𝓔F`
are unchanged if `∇d_F` is replaced by `1_{B_{1.8}} ∇d_F`; this is what makes them measurable
random fields (`Main`).
-/

public section

open MeasureTheory Set
open IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA PDE

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F Dv ξ DdF Dχ : Vec d → Vec d}
  {v dF : Vec d → ℝ} {Dω : Hole d → Vec d → Vec d} {j : Hole d}

/-- The cutoff gradients of `I₀` vanish off the equation ball. -/
theorem gradient_zero_off_eqBall (G : PatchGeom κ p n H tr D)
    (hj : j ∈ insert D (patchI p H D)) {x : Vec d}
    (hx : x ∉ eBall D.rootCenter (1.8 * D.rootRadius)) :
    classicalGradient (holeCutoff p H j) x = 0 :=
  G.gradient_off_clearA (G.mem_of_mem_insert hj)
    (fun h => hx (G.ball165_subset (G.clearA_subset hj h)))

/-- `f_j = κ_j ∇ζ_j · 𝐜ᵗ (1_{B_{1.8}} ∇d_F)` almost everywhere. -/
theorem patchf_ae_nice (X : PatchCtx κ p kit n H tr D c) (hdata : PatchData D c F v Dv ξ)
    (W : PatchWitness p H D c F dF DdF Dχ Dω) (hj : j ∈ insert D (patchI p H D)) :
    patchf p H D Dχ Dω (patchY c D F Dv ξ DdF) j =ᵐ[volume] fun x =>
      patchKappa p H D j * vecDot (classicalGradient (holeCutoff p H j) x)
        (matTVec (c x) ((eBall D.rootCenter (1.8 * D.rootRadius)).indicator DdF x)) := by
  filter_upwards [X.geom.patchf_ae_dF hdata W hj] with x hx
  rw [hx]
  by_cases hxB : x ∈ eBall D.rootCenter (1.8 * D.rootRadius)
  · rw [indicator_of_mem hxB]
  · rw [gradient_zero_off_eqBall X.geom hj hxB]
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]

/-- The current `J` with `∇d_F` replaced by its cut-off. -/
theorem patchJ_eq_nice (G : PatchGeom κ p n H tr D) (a : Hole d → Vec d → Vec d) (x : Vec d) :
    patchJ p H D (patchY c D F Dv ξ DdF) a x =
      (patchPi p H D x * holeCutoff p H D x) •
        (matTVec (c x) ((eBall D.rootCenter (1.8 * D.rootRadius)).indicator DdF x + Dv x) +
          vecIndicator D.carrier F x + ξ x) - ∑ᶠ D' ∈ insert D (patchI p H D), a D' x := by
  unfold patchJ
  congr 1
  by_cases hxB : x ∈ eBall D.rootCenter (1.8 * D.rootRadius)
  · rw [indicator_of_mem hxB, patchY]
  · rw [G.mask_eq_zero_off (fun h => hxB (G.ball165_subset h)), zero_smul, zero_smul]

end IsotropicDrift.Proofs.UpdateMeasPatch

end
