/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.Current
import IsotropicDrift.Foundations.PatchA.ErrorCongr
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# Uniqueness of the compact correction at the level of one context

For the same datum `(F, v, ξ)`, two compact corrections `(w, P, 𝓔F)` of `l.patch`(a)
(Section 11) agree almost everywhere: `d_F` is unique (Lax–Milgram), hence the
data `f_j`, the lifts `a_j`, the means `d̄_i` and the current `J`, and the sweep respects almost
everywhere classes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F Dv ξ : Vec d → Vec d}
  {v : Vec d → ℝ}

/-- The cutoffs of `I₀` vanish off `B_{1.65}`. -/
private theorem cutoff_zero_off (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ insert D (patchI p H D)) {x : Vec d}
    (hx : x ∉ eBall D.rootCenter (1.65 * D.rootRadius)) : holeCutoff p H j x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (G.tsupport_subset hj h)

/-- Two compact corrections of the same datum agree almost everywhere. -/
theorem PatchCtx.patchOut_ae_unique (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) {out out' : PatchOut d}
    (h : IsPatchOut p kit n H tr D c F v Dv ξ out)
    (h' : IsPatchOut p kit n H tr D c F v Dv ξ out') :
    out.w =ᵐ[volume] out'.w ∧ out.P =ᵐ[volume] out'.P ∧ out.E =ᵐ[volume] out'.E := by
  have G := X.geom
  refine ⟨?_, ?_, (X.error_ae_congr h h').symm⟩
  all_goals
    obtain ⟨_, dF, DdF, Dχ, Dω, W, hw, hP, hE⟩ := (isPatchOut_iff ..).mp h
    obtain ⟨_, dF', DdF', Dχ', Dω', W', hw', hP', hE'⟩ := (isPatchOut_iff ..).mp h'
    let B := eBall D.rootCenter (1.8 * D.rootRadius)
    have := isFiniteMeasure_eBall D.rootCenter (1.8 * D.rootRadius)
    obtain ⟨μ, M, hμ, hc⟩ := X.coeff
    have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 2 ≤ 2 * d by have := G.standing.1; omega)
    have hF : MemVectorL2On B (vecIndicator D.carrier F) := fun i =>
      ((G.memLp_vecIndicator hdata.1 i).mono_measure Measure.restrict_le_self).mono_exponent hq
    obtain ⟨huq, hgq⟩ := PatchCore.patch_dirichlet_unique G.standing.1 (eBall_isOpen _ _)
      (isBounded_eBall _ _) hμ hc hF W'.1 W.1
    have huq' := (ae_restrict_iff' (eBall_isOpen D.rootCenter
      (1.8 * D.rootRadius)).measurableSet).mp huq
    have hgq' := (ae_restrict_iff' (eBall_isOpen D.rootCenter
      (1.8 * D.rootRadius)).measurableSet).mp hgq
    have hsubB (j : Hole d) (hj : j ∈ insert D (patchI p H D)) :
        clearA j.rootCenter j.rootRadius ⊆ B :=
      (G.clearA_subset hj).trans G.ball165_subset
    have hmean (j : Hole d) (hj : j ∈ insert D (patchI p H D)) :
        patchMean p H dF' j = patchMean p H dF j := by
      refine average_congr (ae_restrict_of_ae_restrict_of_subset ?_ huq)
      exact sdiff_subset.trans (hsubB j hj)
    have hoff {x : Vec d} (hx : x ∉ B) : holeCutoff p H D x = 0 :=
      cutoff_zero_off G (mem_insert D _) fun h => hx (G.ball165_subset h)
  · filter_upwards [hw, hw', huq'] with x hx hx' hxu
    rw [hx, hx']
    unfold patchW
    have hs : ∑ᶠ D' ∈ patchI p H D, holeCutoff p H D D'.rootCenter *
          patchOmega p H D D' x * patchMean p H dF' D' =
        ∑ᶠ D' ∈ patchI p H D, holeCutoff p H D D'.rootCenter *
          patchOmega p H D D' x * patchMean p H dF D' := by
      simp only [finsum_mem_eq_finite_toFinset_sum _ G.finite]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hmean i (mem_insert_of_mem D (G.finite.mem_toFinset.mp hi))]
    rw [hs]
    by_cases hxB : x ∈ B
    · rw [hxu hxB]
    · rw [hoff hxB]
      simp only [mul_zero, zero_mul]
  · have ha : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ G.finite_insert.toFinset,
        patcha p kit H (patchf p H D Dχ' Dω' (patchY c D F Dv ξ DdF')) j x =
          patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j x := by
      refine (Finset.eventually_all _).mpr fun j hj => ?_
      have hj0 := G.finite_insert.mem_toFinset.mp hj
      have hL := X.lift G.standing n (holeBalls p H) G.fixed j.rootCenter j.rootRadius
        (holeGen p H j) (G.clear j (G.mem_of_mem_insert hj0))
      refine hL.2.2.1 _ _ (X.clearDomain hdata W' hj0) (X.clearDomain hdata W hj0)
        (ae_restrict_of_ae ?_)
      filter_upwards [G.patchf_ae_dF hdata W' hj0, G.patchf_ae_dF hdata W hj0, hgq']
        with x h1 h2 h3
      rw [h1, h2]
      by_cases hx : x ∈ B
      · rw [h3 hx]
      · rw [G.gradient_off_clearA (G.mem_of_mem_insert hj0) (fun h => hx (hsubB j hj0 h))]
        simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    have hJ : ∀ᵐ x ∂(volume : Measure (Vec d)),
        patchJ p H D (patchY c D F Dv ξ DdF)
          (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF))) x =
        patchJ p H D (patchY c D F Dv ξ DdF')
          (patcha p kit H (patchf p H D Dχ' Dω' (patchY c D F Dv ξ DdF'))) x := by
      filter_upwards [ha, hgq'] with x hx hxg
      rw [G.patchJ_eq, G.patchJ_eq, Finset.sum_congr rfl hx]
      by_cases hxB : x ∈ B
      · rw [patchY, patchY, hxg hxB]
      · rw [hoff hxB]
        simp only [mul_zero, zero_smul]
    have hsweep := (X.sweep G.standing n).1 _ _ G.pairs D.rootCenter (1.65 * D.rootRadius)
      SweepDomain.outward (patchVA p n H tr D)
    have hin := X.sweepInput hdata W
    have hdet := (hsweep.2.2.1 _ _ G.pairs rfl rfl _
      (patchJ p H D (patchY c D F Dv ξ DdF')
        (patcha p kit H (patchf p H D Dχ' Dω' (patchY c D F Dv ξ DdF')))) hin
      (ae_restrict_of_ae hJ)).2
    have hT := (ae_restrict_iff' (eBall_isOpen D.rootCenter
      (1.65 * D.rootRadius)).measurableSet).mp hdet
    filter_upwards [hP, hP', hT] with x hx hx' hxT
    rw [hx, hx']
    by_cases hxB : x ∈ eBall D.rootCenter (1.65 * D.rootRadius)
    · simp only [indicator_of_mem hxB]
      exact hxT hxB
    · simp only [indicator_of_notMem hxB]

end IsotropicDrift.Foundations.PatchA
