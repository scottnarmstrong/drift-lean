/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.HoleCutoffs
public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Proofs.UpdateLocality.DirichletCongr
import IsotropicDrift.Proofs.PatchBForall.OutCongr
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Foundations.PatchA.Current
import IsotropicDrift.Foundations.PatchB.Basics
import IsotropicDrift.Foundations.PatchB.Linear

/-!
# Locality of the compact correction `l.patch` (Section 11, formulas e.patch, e.patch.err)

The correction `(w, P, 𝓔F)` at a hole `D` is determined by the data `F` on `D`, `(v, ∇v, ξ)`,
the labels near `D`, the coefficient on `B_{1.8 r_D}(x_D)`, and, for `P` only, the balls of the
two enlargements meeting `B_{1.65 r_D}(x_D)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations.PatchA Foundations.PatchB IsotropicDrift.Proofs.PatchBForall

variable {d : ℕ}

private theorem subLoc_matTVec_zero (A : Mat d) : matTVec A 0 = 0 :=
  Matrix.mulVec_zero _

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n tr : ℕ} {H H' : Set (Label d)} {D : Hole d}
  {c c' : Vec d → Mat d}

include F

/-- **Locality of the compact correction.** Two corrections at `D`, for hierarchies which agree
within `130 r_n` of `x_D`, coefficients which agree on `B_{1.8}` and data which agree, have the
same scalar `w` and error `𝓔F` almost everywhere; the matrix fields `P` agree almost everywhere
if also the balls of the two enlargements meeting `B_{1.65}` agree. -/
theorem patchOut_local (X : PatchCtx κ p kit n H tr D c)
    (hH : IsAdmissibleHierarchy p.S n H) (hH' : IsAdmissibleHierarchy p.S n H')
    (htr : tr = 0 ∨ tr = 2) (hlab : SubLocLabels H H' D.rootCenter (130 * p.S.r n))
    (hc : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ eBall D.rootCenter (1.8 * D.rootRadius) →
      c x = c' x)
    {G₀ G₁ Dv Dv' ξ ξ' : Vec d → Vec d} {v v' : Vec d → ℝ}
    (hG : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ D.carrier → G₀ x = G₁ x)
    (hv : v =ᵐ[volume] v') (hDv : Dv =ᵐ[volume] Dv') (hξ : ξ =ᵐ[volume] ξ')
    {out out' : PatchOut d} (h : IsPatchOut p kit n H tr D c G₀ v Dv ξ out)
    (h' : IsPatchOut p kit n H' tr D c' G₁ v' Dv' ξ' out') :
    out.w =ᵐ[volume] out'.w ∧ out.E =ᵐ[volume] out'.E ∧
      ((∀ j : Fin 8, (j.val = (tr + 1) % 8 ∨ j.val = (tr + 2) % 8) →
        labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius)) (dilatedBalls p n H j) =
          labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius)) (dilatedBalls p n H' j)) →
        out.P =ᵐ[volume] out'.P) := by
  have G := X.geom
  have hr := F.r_pos n
  have hDH : D ∈ holes p H := G.mem
  have hR := G.radius_pos D G.mem
  have hRr := F.hole_radius_le hH hDH
  obtain ⟨hDH', hI, hcut, hPi, hOm⟩ := F.patchCutoffs_eq hH hH' hDH hlab
  have G' := F.patchGeom n H' hH' D hDH' tr htr
  have hDm : MeasurableSet D.carrier := (G.isOpen_hole D G.mem).measurableSet
  have hcutD := (hcut D (mem_insert D _)).1
  obtain ⟨hdata, -⟩ := (isPatchOut_iff ..).mp h
  obtain ⟨-, dF, DdF, Dχ, Dω, W', hw', hP', hE'⟩ := (isPatchOut_iff ..).mp h'
  set B := eBall D.rootCenter (1.8 * D.rootRadius) with hBdef
  have hBm : MeasurableSet B := (eBall_isOpen _ _).measurableSet
  -- the flux
  have hFind : ∀ᵐ x ∂(volume : Measure (Vec d)),
      vecIndicator D.carrier G₀ x = vecIndicator D.carrier G₁ x := by
    filter_upwards [hG] with x hx
    unfold vecIndicator
    by_cases h : x ∈ D.carrier
    · rw [ite_eq_left h, ite_eq_left h, hx h]
    · rw [ite_eq_right h, ite_eq_right h]
  -- the witness of the second correction is a witness for the first data
  have hsol : IsDirichletSolution B (fun x => (c x).transpose) (vecIndicator D.carrier G₀)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF := by
    refine (isDirichletSolution_congr (A' := fun x => (c' x).transpose)
      (F' := vecIndicator D.carrier G₁) ?_ (ae_restrict_of_ae hFind)
      (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl)).2 W'.1
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hBm] with x hx hxB
    rw [hx hxB]
  have W : PatchWitness p H D c G₀ dF DdF Dχ Dω := by
    refine ⟨hsol, W'.2.1, ?_, fun E hE => ?_⟩
    · rw [hcutD]
      exact W'.2.2.1
    · have hE' : E ∈ patchI p H' D := hI ▸ hE
      refine ⟨(W'.2.2.2 E hE').1, ?_⟩
      rw [hOm E (mem_insert_of_mem D hE)]
      exact (W'.2.2.2 E hE').2
  set Y := patchY c D G₀ Dv ξ DdF with hY
  set Y' := patchY c' D G₁ Dv' ξ' DdF with hY'
  set a := patcha p kit H (patchf p H D Dχ Dω Y) with ha
  set a' := patcha p kit H' (patchf p H' D Dχ Dω Y') with ha'
  -- the correction with the witness of the second one
  set out'' : PatchOut d := ⟨patchW p H D v dF,
    (eBall D.rootCenter (1.65 * D.rootRadius)).indicator
      (patchTheta p kit n H tr D (patchJ p H D Y a)), patchE p H D c dF Dχ Dω a⟩ with hout''
  have h'' : IsPatchOut p kit n H tr D c G₀ v Dv ξ out'' :=
    (isPatchOut_iff p kit n H tr D c G₀ v Dv ξ _).mpr
      ⟨hdata, dF, DdF, Dχ, Dω, W, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl,
        Filter.EventuallyEq.rfl⟩
  obtain ⟨u1, u2, u3⟩ := patchOut_ae_congr X hdata hdata Filter.EventuallyEq.rfl
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl h h''
  -- the cutoff gradients vanish off `B_{1.8}`
  have hsubB (j : Hole d) (hj : j ∈ insert D (patchI p H D)) :
      clearA j.rootCenter j.rootRadius ⊆ B :=
    (G.clearA_subset hj).trans G.ball165_subset
  have hYae : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ B → Y x = Y' x := by
    filter_upwards [hc, hDv, hξ, hFind] with x h1 h2 h3 h4 hxB
    simp only [hY, hY', patchY, h1 hxB, h2, h3, h4]
  have hDχ0 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ B → Dχ x = 0 := by
    filter_upwards [G.ae_eq_classicalGradient G.mem W.2.1 W.2.2.1] with x hx hxB
    rw [hx]
    exact G.gradient_off_clearA G.mem fun h => hxB (hsubB D (mem_insert D _) h)
  have hDω0 : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ patchI p H D, x ∉ B → Dω j x = 0 := by
    refine (ae_ball_iff G.finite.countable).mpr fun j hj => ?_
    filter_upwards [G.ae_eq_omegaGradient hj (W.2.2.2 j hj).1 (W.2.2.2 j hj).2] with x hx hxB
    rw [hx, G.gradient_off_clearA hj.1 fun h => hxB (hsubB j (mem_insert_of_mem D hj) h),
      smul_zero]
  -- the data of the lifts
  have hf (j : Hole d) (hj : j ∈ insert D (patchI p H D)) : ∀ᵐ x ∂(volume : Measure (Vec d)),
      patchf p H D Dχ Dω Y j x = patchf p H' D Dχ Dω Y' j x := by
    filter_upwards [hYae, hDχ0, hDω0] with x h1 h2 h3
    unfold patchf
    split_ifs with hjD
    · by_cases hxB : x ∈ B
      · rw [h1 hxB]
      · rw [h2 hxB]
        simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    · have hjI : j ∈ patchI p H D := by
        rcases hj with h | h
        · exact absurd h hjD
        · exact h
      rw [hcutD]
      by_cases hxB : x ∈ B
      · rw [h1 hxB]
      · rw [h3 j hjI hxB]
        simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  -- the obstacles on the annuli
  have hK (j : Hole d) (hj : j ∈ insert D (patchI p H D)) :
      clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H') =
        clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H) := by
    obtain ⟨hjH, hjnear⟩ := F.insert_patchI_near hH hDH hj
    have hjr := F.hole_radius_le hH hjH
    ext x
    refine and_congr_right fun hx => not_congr ?_
    have hx1 : vecEuclideanNorm (x - j.rootCenter) < 1.60 * j.rootRadius := hx.2
    have h1 := norm_sub_triangle x j.rootCenter D.rootCenter
    have hl : SubLocLabels H H' x (10 * p.S.r n) :=
      hlab.shift (by linarith only [h1, hx1, hjr, hjnear, hr])
    exact (F.mem_obstacle_holeBalls_iff hH hH' hDH hDH' hl).symm
  -- the lifts
  have haae (j : Hole d) (hj : j ∈ insert D (patchI p H D)) : a j =ᵐ[volume] a' j := by
    obtain ⟨hjH, hjnear⟩ := F.insert_patchI_near hH hDH hj
    have hjI' : j ∈ insert D (patchI p H' D) := hI ▸ hj
    have hjH' : j ∈ holes p H' := G'.mem_of_mem_insert hjI'
    have hgen : holeGen p H j = holeGen p H' j := (hcut j hj).2
    have hL := X.lift G.standing n (holeBalls p H) G.fixed j.rootCenter j.rootRadius
      (holeGen p H j) (G.clear j hjH)
    have hL' := X.lift G.standing n (holeBalls p H') G'.fixed j.rootCenter j.rootRadius
      (holeGen p H j) (hgen ▸ G'.clear j hjH')
    dsimp only at hL hL'
    have hdom := X.clearDomain hdata W hj
    have hmeet := F.labelsMeeting_holeBalls_eq hH hH' hjH
      (hlab.shift (y := j.rootCenter) (M' := 4 * p.S.r n) (by linarith only [hjnear, hr]))
    have h1 := hL.2.2.2.2.1 (holeBalls p H') G'.fixed hmeet _ hdom
    have hdom1 : ClearDomain (obstacleSet (holeBalls p H')) j.rootCenter j.rootRadius
        (fun x => -(patchf p H D Dχ Dω Y j x)) := by
      unfold ClearDomain at hdom ⊢
      rw [hK j hj]
      exact hdom
    have hae : (fun x => -(patchf p H D Dχ Dω Y j x)) =ᵐ[volume]
        fun x => -(patchf p H' D Dχ Dω Y' j x) := by
      filter_upwards [hf j hj] with x hx
      rw [hx]
    have hdom2 : ClearDomain (obstacleSet (holeBalls p H')) j.rootCenter j.rootRadius
        (fun x => -(patchf p H' D Dχ Dω Y' j x)) :=
      ⟨hdom1.1.ae_eq (ae_restrict_of_ae hae),
        (integral_congr_ae (ae_restrict_of_ae hae)).symm.trans hdom1.2⟩
    have h2 := hL'.2.2.1 _ _ hdom1 hdom2 (ae_restrict_of_ae hae)
    refine h1.trans (h2.trans ?_)
    rw [ha']
    unfold patcha
    rw [← hgen]
  have haall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ insert D (patchI p H D),
      a j x = a' j x :=
    (ae_ball_iff (G.finite.insert D).countable).mpr haae
  have hmean (j : Hole d) (hj : j ∈ insert D (patchI p H D)) :
      patchMean p H dF j = patchMean p H' dF j := by
    unfold patchMean
    rw [hK j hj]
  have hsum (x : Vec d) (hx : ∀ j ∈ insert D (patchI p H D), a j x = a' j x) :
      ∑ᶠ j ∈ insert D (patchI p H D), a j x =
        ∑ᶠ j ∈ insert D (patchI p H' D), a' j x := by
    rw [← hI]
    exact finsum_mem_congr rfl hx
  -- the scalar
  have hw : patchW p H D v dF =ᵐ[volume] patchW p H' D v' dF := by
    filter_upwards [hv] with x hx
    unfold patchW
    rw [hx, hPi, hcutD, ← hI]
    refine congrArg _ (finsum_mem_congr rfl fun j hj => ?_)
    rw [hOm j (mem_insert_of_mem D hj), hmean j (mem_insert_of_mem D hj)]
  -- the error
  have hE : patchE p H D c dF Dχ Dω a =ᵐ[volume] patchE p H' D c' dF Dχ Dω a' := by
    filter_upwards [hc, hDχ0, hDω0, haall] with x h1 h2 h3 h4
    unfold patchE
    rw [hsum x h4]
    have e1 : dF x • matTVec (c x) (Dχ x) = dF x • matTVec (c' x) (Dχ x) := by
      by_cases hxB : x ∈ B
      · rw [h1 hxB]
      · rw [h2 hxB, subLoc_matTVec_zero, subLoc_matTVec_zero]
    rw [e1, ← hI, hcutD]
    refine congrArg (fun t => dF x • matTVec (c' x) (Dχ x) - t +
      ∑ᶠ j ∈ insert D (patchI p H D), a' j x) (finsum_mem_congr rfl fun j hj => ?_)
    rw [hmean j (mem_insert_of_mem D hj)]
    by_cases hxB : x ∈ B
    · rw [h1 hxB]
    · rw [h3 j hj hxB, subLoc_matTVec_zero, subLoc_matTVec_zero]
  refine ⟨u1.trans (hw.trans hw'.symm), u3.trans (hE.trans hE'.symm), fun hW => ?_⟩
  have hoff {x : Vec d} (hx : x ∉ B) : holeCutoff p H D x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (G.ball165_subset (G.tsupport_subset
      (mem_insert D _) h))
  have hJ : patchJ p H D Y a =ᵐ[volume] patchJ p H' D Y' a' := by
    filter_upwards [hYae, haall] with x h1 h2
    unfold patchJ
    rw [hsum x h2, ← hPi, ← hcutD]
    by_cases hxB : x ∈ B
    · rw [h1 hxB]
    · rw [hoff hxB]
      simp only [mul_zero, zero_smul]
  have hrel (j : Fin 8) (hj : j.val = (tr + 1) % 8 ∨ j.val = (tr + 2) % 8) :
      sweepRelevantBalls D.rootCenter (1.65 * D.rootRadius) SweepDomain.outward
          (dilatedBalls p n H j) =
        sweepRelevantBalls D.rootCenter (1.65 * D.rootRadius) SweepDomain.outward
          (dilatedBalls p n H' j) := hW j hj
  have hVA : patchVA p n H tr D = patchVA p n H' tr D := by
    refine subLoc_patchVA_eq (E := eBall D.rootCenter (1.65 * D.rootRadius)) (fun x hx => ?_)
      (hW ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩ (Or.inr rfl))
    have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius :=
      G.subset_ball D G.mem hx
    change vecEuclideanNorm (x - D.rootCenter) < 1.65 * D.rootRadius
    linarith only [h1, hR]
  have hsweep := (X.sweep G.standing n).1 _ _ G.pairs D.rootCenter (1.65 * D.rootRadius)
    SweepDomain.outward (patchVA p n H tr D)
  have hin := X.sweepInput hdata W
  have hdet := (hsweep.2.2.1 _ _ G'.pairs
    (hrel ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩ (Or.inl rfl))
    (hrel ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩ (Or.inr rfl)) _
    (patchJ p H' D Y' a') hin (ae_restrict_of_ae hJ)).2
  have hT := (ae_restrict_iff' (eBall_isOpen D.rootCenter
    (1.65 * D.rootRadius)).measurableSet).mp hdet
  refine u2.trans (Filter.EventuallyEq.trans ?_ hP'.symm)
  filter_upwards [hT] with x hx
  change (eBall D.rootCenter (1.65 * D.rootRadius)).indicator
      (patchTheta p kit n H tr D (patchJ p H D Y a)) x =
    (eBall D.rootCenter (1.65 * D.rootRadius)).indicator
      (patchTheta p kit n H' tr D (patchJ p H' D Y' a')) x
  by_cases hxB : x ∈ eBall D.rootCenter (1.65 * D.rootRadius)
  · simp only [indicator_of_mem hxB]
    unfold patchTheta
    rw [← hVA]
    exact hx hxB
  · simp only [indicator_of_notMem hxB]

end SubLocScales

end IsotropicDrift.Construction

end
