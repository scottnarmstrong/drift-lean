/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.Current
import IsotropicDrift.Foundations.PatchB.Basics
import IsotropicDrift.Foundations.PatchB.Linear
import IsotropicDrift.Foundations.PatchCore.ParamsBridge
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The compact correction respects a.e. classes of the data (Section 11)

If the data `(F, v, Dv, ξ)` and `(F', v', Dv', ξ')` agree almost everywhere (`F` on `D`), the
compact corrections `(w, P, 𝓔F)` agree almost everywhere. Adapted from `PatchCtx.patchOut_ae_unique`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Proofs.PatchBForall

open Construction PDE Foundations.PatchA Foundations.PatchB Foundations.PatchCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F F' Dv Dv' ξ ξ' : Vec d → Vec d}
  {v v' : Vec d → ℝ}

private theorem matTVec_zero (A : Mat d) : matTVec A 0 = 0 :=
  Matrix.mulVec_zero _

/-- Corrections of data equal almost everywhere agree almost everywhere. -/
theorem patchOut_ae_congr (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (hdata' : PatchData D c F' v' Dv' ξ')
    (hF : F =ᵐ[volume.restrict D.carrier] F') (hv : v =ᵐ[volume] v')
    (hDv : Dv =ᵐ[volume] Dv') (hξ : ξ =ᵐ[volume] ξ') {out out' : PatchOut d}
    (h : IsPatchOut p kit n H tr D c F v Dv ξ out)
    (h' : IsPatchOut p kit n H tr D c F' v' Dv' ξ' out') :
    out.w =ᵐ[volume] out'.w ∧ out.P =ᵐ[volume] out'.P ∧ out.E =ᵐ[volume] out'.E := by
  have G := X.geom
  have hDm : MeasurableSet D.carrier := G.isOpen_hole D G.mem |>.measurableSet
  have hFv : ∀ᵐ x ∂(volume : Measure (Vec d)), vecIndicator D.carrier F x =
      vecIndicator D.carrier F' x := by
    simpa using vecIndicator_ae_congr hDm hF Set.univ
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), v x = v' x ∧ Dv x = Dv' x ∧ ξ x = ξ' x ∧
      vecIndicator D.carrier F x = vecIndicator D.carrier F' x := by
    filter_upwards [hv, hDv, hξ, hFv] with x h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_⟩
  all_goals
    obtain ⟨_, dF, DdF, Dχ, Dω, W, hw, hP, hE⟩ := (isPatchOut_iff ..).mp h
    obtain ⟨_, dF', DdF', Dχ', Dω', W', hw', hP', hE'⟩ := (isPatchOut_iff ..).mp h'
    let B := eBall D.rootCenter (1.8 * D.rootRadius)
    have := isFiniteMeasure_eBall D.rootCenter (1.8 * D.rootRadius)
    obtain ⟨μ, M, hμ, hc⟩ := X.coeff
    have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 2 ≤ 2 * d by have := G.standing.1; omega)
    have hFm : MemVectorL2On B (vecIndicator D.carrier F) := fun i =>
      ((G.memLp_vecIndicator hdata.1 i).mono_measure Measure.restrict_le_self).mono_exponent hq
    have hflux : ∀ᵐ x ∂volume.restrict B, vecIndicator D.carrier F' x =
        vecIndicator D.carrier F x :=
      (vecIndicator_ae_congr hDm hF B).mono fun x hx => hx.symm
    have W'1 := isDirichletSolution_congr_flux W'.1 hflux
    obtain ⟨huq, hgq⟩ := patch_dirichlet_unique G.standing.1 (eBall_isOpen _ _)
      (isBounded_eBall _ _) hμ hc hFm W'1 W.1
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
      image_eq_zero_of_notMem_tsupport fun h => hx (G.ball165_subset (G.tsupport_subset
        (mem_insert D _) h))
  · filter_upwards [hw, hw', huq', hall] with x hx hx' hxu hxa
    rw [hx, hx']
    unfold patchW
    have hs : ∑ᶠ D' ∈ patchI p H D, holeCutoff p H D D'.rootCenter *
          patchOmega p H D D' x * patchMean p H dF' D' =
        ∑ᶠ D' ∈ patchI p H D, holeCutoff p H D D'.rootCenter *
          patchOmega p H D D' x * patchMean p H dF D' := by
      simp only [finsum_mem_eq_finite_toFinset_sum _ G.finite]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hmean i (mem_insert_of_mem D (G.finite.mem_toFinset.mp hi))]
    rw [hs, hxa.1]
    by_cases hxB : x ∈ B
    · rw [hxu hxB]
    · rw [hoff hxB]
      simp only [mul_zero, zero_mul]
  · have ha : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ G.finite_insert.toFinset,
        patcha p kit H (patchf p H D Dχ' Dω' (patchY c D F' Dv' ξ' DdF')) j x =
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
    have hJ : ∀ᵐ x ∂(volume : Measure (Vec d)),
        patchJ p H D (patchY c D F Dv ξ DdF)
          (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF))) x =
        patchJ p H D (patchY c D F' Dv' ξ' DdF')
          (patcha p kit H (patchf p H D Dχ' Dω' (patchY c D F' Dv' ξ' DdF'))) x := by
      filter_upwards [ha, hgq', hall] with x hx hxg hxa
      rw [G.patchJ_eq, G.patchJ_eq, Finset.sum_congr rfl hx]
      by_cases hxB : x ∈ B
      · rw [patchY, patchY, hxg hxB, hxa.2.1, hxa.2.2.1, hxa.2.2.2]
      · rw [hoff hxB]
        simp only [mul_zero, zero_smul]
    have hsweep := (X.sweep G.standing n).1 _ _ G.pairs D.rootCenter (1.65 * D.rootRadius)
      SweepDomain.outward (patchVA p n H tr D)
    have hin := X.sweepInput hdata W
    have hdet := (hsweep.2.2.1 _ _ G.pairs rfl rfl _
      (patchJ p H D (patchY c D F' Dv' ξ' DdF')
        (patcha p kit H (patchf p H D Dχ' Dω' (patchY c D F' Dv' ξ' DdF')))) hin
      (ae_restrict_of_ae hJ)).2
    have hT := (ae_restrict_iff' (eBall_isOpen D.rootCenter
      (1.65 * D.rootRadius)).measurableSet).mp hdet
    filter_upwards [hP, hP', hT] with x hx hx' hxT
    rw [hx, hx']
    by_cases hxB : x ∈ eBall D.rootCenter (1.65 * D.rootRadius)
    · simp only [indicator_of_mem hxB]
      exact hxT hxB
    · simp only [indicator_of_notMem hxB]
  · refine (?_ : out'.E =ᵐ[volume] out.E).symm
    have ha : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ G.finite_insert.toFinset,
        patcha p kit H (patchf p H D Dχ' Dω' (patchY c D F' Dv' ξ' DdF')) j x =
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

/-- **The compact correction depends on the data only through their a.e. classes**
(Section 11; the coefficient `c` is the same function). -/
theorem patch_out_congr (hd : 3 ≤ d) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      ∀ (F F' : Vec d → Vec d) (v v' : Vec d → ℝ) (Dv Dv' ξ ξ' : Vec d → Vec d),
        PatchData D c F v Dv ξ → PatchData D c F' v' Dv' ξ' →
        F =ᵐ[volume.restrict D.carrier] F' → v =ᵐ[volume] v' → Dv =ᵐ[volume] Dv' →
        ξ =ᵐ[volume] ξ' →
        ∀ out out' : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out →
          IsPatchOut p kit n H tr D c F' v' Dv' ξ' out' →
          out.w =ᵐ[volume] out'.w ∧ out.P =ᵐ[volume] out'.P ∧ out.E =ᵐ[volume] out'.E := by
  refine patch_forParamsK fun κ => ⟨1, 0, le_rfl, _, Foundations.PatchA.patch_ctx hd κ, ?_⟩
  intro K α S E η Lam kit hP _ hkit n H hH D tr hD htr a ρ Dρ h Dh hp c F F' v v' Dv Dv' ξ ξ'
    hdata hdata' hF hv hDv hξ out out' h1 h2
  have X := hP E η Lam 1 le_rfl n H hH D hD tr htr kit hkit a ρ Dρ h Dh hp
  exact patchOut_ae_congr X hdata hdata' hF hv hDv hξ h1 h2

end IsotropicDrift.Proofs.PatchBForall

end
