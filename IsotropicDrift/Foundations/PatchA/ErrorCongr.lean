/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.Current
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The error of the compact correction depends on `F` only

On the supports of the data `f_j` the current is `Y = 𝐜ᵗ∇d_F`, so `𝓔F` of `e.patch.err` does not
see `v` and `ξ` (Section 11).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F Dv Dv' ξ ξ' : Vec d → Vec d}
  {v v' : Vec d → ℝ}

private theorem matTVec_zero (A : Mat d) : matTVec A 0 = 0 :=
  Matrix.mulVec_zero _

/-- Two compact corrections with the same `F` have the same error almost everywhere. -/
theorem PatchCtx.error_ae_congr (X : PatchCtx κ p kit n H tr D c)
    {out out' : PatchOut d}
    (h : IsPatchOut p kit n H tr D c F v Dv ξ out)
    (h' : IsPatchOut p kit n H tr D c F v' Dv' ξ' out') : out'.E =ᵐ[volume] out.E := by
  have G := X.geom
  obtain ⟨hdata, dF, DdF, Dχ, Dω, W, _, _, hE⟩ := (isPatchOut_iff ..).mp h
  obtain ⟨hdata', dF', DdF', Dχ', Dω', W', _, _, hE'⟩ := (isPatchOut_iff ..).mp h'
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
  have ha : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ G.finite_insert.toFinset,
      patcha p kit H (patchf p H D Dχ' Dω' (patchY c D F Dv' ξ' DdF')) j x =
        patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j x := by
    refine (Finset.eventually_all _).mpr fun j hj => ?_
    have hj0 := G.finite_insert.mem_toFinset.mp hj
    have hL := X.lift G.standing n (holeBalls p H) G.fixed j.rootCenter j.rootRadius
      (holeGen p H j) (G.clear j (G.mem_of_mem_insert hj0))
    refine hL.2.2.1 _ _ (X.clearDomain hdata' W' hj0) (X.clearDomain hdata W hj0)
      (ae_restrict_of_ae ?_)
    filter_upwards [G.patchf_ae_dF hdata' W' hj0, G.patchf_ae_dF hdata W hj0, hgq']
      with x h1 h2 h3
    rw [h1, h2]
    by_cases hx : x ∈ B
    · rw [h3 hx]
    · rw [G.gradient_off_clearA (G.mem_of_mem_insert hj0) (fun h => hx (hsubB j hj0 h))]
      simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hgrad : ∀ᵐ x ∂(volume : Measure (Vec d)),
      Dχ x = classicalGradient (holeCutoff p H D) x ∧
        Dχ' x = classicalGradient (holeCutoff p H D) x :=
    (G.ae_eq_classicalGradient G.mem W.2.1 W.2.2.1).and
      (G.ae_eq_classicalGradient G.mem W'.2.1 W'.2.2.1)
  have homega : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i ∈ G.finite.toFinset,
      Dω i x = patchCoef p H D i • classicalGradient (holeCutoff p H i) x ∧
        Dω' i x = patchCoef p H D i • classicalGradient (holeCutoff p H i) x := by
    refine (Finset.eventually_all _).mpr fun i hi => ?_
    have hi' := G.finite.mem_toFinset.mp hi
    exact (G.ae_eq_omegaGradient hi' (W.2.2.2 i hi').1 (W.2.2.2 i hi').2).and
      (G.ae_eq_omegaGradient hi' (W'.2.2.2 i hi').1 (W'.2.2.2 i hi').2)
  filter_upwards [hE, hE', ha, hgrad, homega, huq'] with x hx hx' hxa hxg hxo hxu
  rw [hx, hx']
  unfold patchE
  simp only [finsum_mem_eq_finite_toFinset_sum _ G.finite,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_insert]
  have h1 : dF' x • matTVec (c x) (Dχ' x) = dF x • matTVec (c x) (Dχ x) := by
    rw [hxg.1, hxg.2]
    by_cases hxB : x ∈ B
    · rw [hxu hxB]
    · rw [G.gradient_off_clearA G.mem (fun h => hxB (hsubB D (mem_insert D _) h)),
        matTVec_zero, smul_zero, smul_zero]
  have h2 : ∑ i ∈ G.finite.toFinset, (holeCutoff p H D i.rootCenter *
        (dF' x - patchMean p H dF' i)) • matTVec (c x) (Dω' i x) =
      ∑ i ∈ G.finite.toFinset, (holeCutoff p H D i.rootCenter *
        (dF x - patchMean p H dF i)) • matTVec (c x) (Dω i x) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := G.finite.mem_toFinset.mp hi
    have hi0 : i ∈ insert D (patchI p H D) := mem_insert_of_mem D hi'
    rw [(hxo i hi).1, (hxo i hi).2, hmean i hi0]
    by_cases hxB : x ∈ B
    · rw [hxu hxB]
    · rw [G.gradient_off_clearA hi'.1 (fun h => hxB (hsubB i hi0 h)), smul_zero,
        matTVec_zero, smul_zero, smul_zero]
  rw [h1, h2, Finset.sum_congr rfl hxa]

end IsotropicDrift.Foundations.PatchA
