/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Flux
import IsotropicDrift.Foundations.PatchCore.CutoffCurrent
import IsotropicDrift.Foundations.PatchCore.CutoffGradient
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The data `f_j` of the annular lifts

The data `f_0 = ∇χ·Y`, `f_i = -χ(x_i) ∇ω_i·Y` have mean zero, lie in `L^{2d}`, vanish on the
obstacle and only see `d_F` (Section 11).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE PDE.Ch4Infra PatchCore RoughDrift

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F Dv ξ DdF Dχ : Vec d → Vec d}
  {v dF : Vec d → ℝ} {Dω : Hole d → Vec d → Vec d} {j : Hole d}

open scoped Classical in
/-- The scalar factor of `f_j`: `1` for `j = D` and `-χ(x_j) b_j` for a neighbor. -/
noncomputable def patchKappa (p : ConstructionParams d) (H : Set (Label d)) (D j : Hole d) : ℝ :=
  if j = D then 1 else -(holeCutoff p H D j.rootCenter * patchCoef p H D j)

/-- The factor at the distinguished hole is one. -/
theorem patchKappa_self : patchKappa p H D D = 1 := ite_eq_left rfl

/-- The factor at a neighbor. -/
theorem patchKappa_of_mem (hj : j ∈ patchI p H D) :
    patchKappa p H D j = -(holeCutoff p H D j.rootCenter * patchCoef p H D j) :=
  ite_eq_right hj.2.1

/-- `f_j = κ_j ∇χ_j · Y` almost everywhere. -/
theorem PatchGeom.patchf_ae (G : PatchGeom κ p n H tr D)
    (W : PatchWitness p H D c F dF DdF Dχ Dω) (Y : Vec d → Vec d)
    (hj : j ∈ insert D (patchI p H D)) :
    patchf p H D Dχ Dω Y j =ᵐ[volume] fun x =>
      patchKappa p H D j * vecDot (classicalGradient (holeCutoff p H j) x) (Y x) := by
  rcases mem_insert_iff.mp hj with h | h
  · subst h
    filter_upwards [G.ae_eq_classicalGradient G.mem W.2.1 W.2.2.1] with x hx
    rw [patchf, ite_eq_left rfl, hx, patchKappa_self, one_mul]
  · filter_upwards [G.ae_eq_omegaGradient h (W.2.2.2 j h).1 (W.2.2.2 j h).2] with x hx
    have hs : vecDot (patchCoef p H D j • classicalGradient (holeCutoff p H j) x) (Y x) =
        patchCoef p H D j * vecDot (classicalGradient (holeCutoff p H j) x) (Y x) := by
      simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    rw [patchf, ite_eq_right h.2.1, hx, hs, patchKappa_of_mem h]
    ring

/-- On the supports of the cutoff gradients the current is `𝐜ᵗ∇d_F`: the data `v`, `ξ`, `1_D F`
live in `D`, where the gradients vanish. -/
theorem PatchGeom.ae_gradient_patchY (G : PatchGeom κ p n H tr D)
    (hdata : PatchData D c F v Dv ξ) (hj : j ∈ holes p H) (DdF : Vec d → Vec d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      vecDot (classicalGradient (holeCutoff p H j) x) (patchY c D F Dv ξ DdF x) =
        vecDot (classicalGradient (holeCutoff p H j) x) (matTVec (c x) (DdF x)) := by
  obtain ⟨S, _, hSD, hS⟩ := hdata.2.2.2.2.2.1
  filter_upwards [hS] with x hx
  by_cases hxD : x ∈ D.carrier
  · rw [G.gradient_on_hole hj G.mem hxD]
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · have h := hx fun h => hxD (hSD h)
    rw [patchY, h.2.1, h.2.2, vecIndicator, ite_eq_right hxD, add_zero, add_zero, add_zero]

/-- `f_j = κ_j ∇χ_j · 𝐜ᵗ∇d_F` almost everywhere: it depends on `F` only. -/
theorem PatchGeom.patchf_ae_dF (G : PatchGeom κ p n H tr D)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω)
    (hj : j ∈ insert D (patchI p H D)) :
    patchf p H D Dχ Dω (patchY c D F Dv ξ DdF) j =ᵐ[volume] fun x =>
      patchKappa p H D j *
        vecDot (classicalGradient (holeCutoff p H j) x) (matTVec (c x) (DdF x)) := by
  filter_upwards [G.patchf_ae W (patchY c D F Dv ξ DdF) hj,
    G.ae_gradient_patchY hdata (G.mem_of_mem_insert hj) DdF] with x h1 h2
  rw [h1, h2]

/-- `f_j` vanishes off the perforated annulus `A_j ∖ K`. -/
theorem PatchGeom.patchf_ae_zero (G : PatchGeom κ p n H tr D)
    (W : PatchWitness p H D c F dF DdF Dχ Dω) (Y : Vec d → Vec d)
    (hj : j ∈ insert D (patchI p H D)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H) →
        patchf p H D Dχ Dω Y j x = 0 := by
  have hj' := G.mem_of_mem_insert hj
  filter_upwards [G.patchf_ae W Y hj, G.ae_gradient_on_obstacle hj'] with x h1 h2 hx
  have h0 : classicalGradient (holeCutoff p H j) x = 0 := by
    by_cases hA : x ∈ clearA j.rootCenter j.rootRadius
    · by_cases hK : x ∈ obstacleSet (holeBalls p H)
      · exact h2 hK
      · exact (hx ⟨hA, hK⟩).elim
    · exact G.gradient_off_clearA hj' hA
  rw [h1, h0]
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]

/-- `f_j ∈ L^{2d}(ℝ^d)`. -/
theorem PatchCtx.memLp_patchf (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω)
    (hj : j ∈ insert D (patchI p H D)) :
    MemLp (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF) j) (2 * d : ℕ) volume := by
  have G := X.geom
  have hj' := G.mem_of_mem_insert hj
  have hreg := (X.regular F hdata.1 dF DdF W.1).1
  have hY := X.memLp_patchY hdata hreg
  let B := eBall D.rootCenter (1.65 * D.rootRadius)
  have hgrad := (holeCutoff_hasWeakGradientOn (p := p) (H := H) (G.radius_pos j hj')).2.1
  have hsum : MemLp (fun x => vecDot (classicalGradient (holeCutoff p H j) x)
      (patchY c D F Dv ξ DdF x)) (2 * d : ℕ) (volume.restrict B) := by
    unfold vecDot
    refine memLp_finsetSum _ fun i _ => ?_
    exact ((hgrad i).mono_measure
      (Measure.restrict_mono (subset_univ _) le_rfl)).fun_mul (hY i)
  have h : MemLp (B.indicator fun x => patchKappa p H D j *
      vecDot (classicalGradient (holeCutoff p H j) x) (patchY c D F Dv ξ DdF x))
      (2 * d : ℕ) volume :=
    (memLp_indicator_iff_restrict (eBall_isOpen _ _).measurableSet).mpr
      (hsum.const_mul _)
  refine h.ae_eq ?_
  filter_upwards [G.patchf_ae W (patchY c D F Dv ξ DdF) hj] with x hx
  rw [hx]
  by_cases hxB : x ∈ B
  · rw [indicator_of_mem hxB]
  · rw [indicator_of_notMem hxB, G.gradient_off_clearA hj'
      (fun h => hxB (G.clearA_subset hj h))]
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]

/-- The datum `f_j` has mean zero on `A_j ∖ K` (Section 11). -/
theorem PatchCtx.integral_patchf_eq_zero (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω)
    (hj : j ∈ insert D (patchI p H D)) :
    ∫ x in clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H),
      patchf p H D Dχ Dω (patchY c D F Dv ξ DdF) j x = 0 := by
  have G := X.geom
  have hj' := G.mem_of_mem_insert hj
  have hAo : IsOpen (clearA j.rootCenter j.rootRadius) := by
    have hc : Continuous (fun y : Vec d => vecEuclideanNorm (y - j.rootCenter)) :=
      continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hA : MeasurableSet
      (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)) :=
    hAo.measurableSet.diff (isClosed_closure.measurableSet)
  have hAB : clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H) ⊆
      eBall D.rootCenter (1.8 * D.rootRadius) :=
    sdiff_subset.trans ((G.clearA_subset hj).trans G.ball165_subset)
  have hgrad : ∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)),
      x ∉ clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H) →
        classicalGradient (holeCutoff p H j) x = 0 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [G.ae_gradient_on_obstacle hj'] with x h2 hx
    by_cases hxA : x ∈ clearA j.rootCenter j.rootRadius
    · by_cases hK : x ∈ obstacleSet (holeBalls p H)
      · exact h2 hK
      · exact (hx ⟨hxA, hK⟩).elim
    · exact G.gradient_off_clearA hj' hxA
  have h := integral_cutoff_datum_eq_zero (χ := holeCutoff p H j)
    (Y := patchY c D F Dv ξ DdF) (eBall_isOpen D.rootCenter (1.8 * D.rootRadius))
    (G.eucLip hj') (G.lip_nonneg hj') (G.hasCompactSupport_cutoff hj')
    ((G.tsupport_subset hj).trans G.ball165_subset)
    (X.integral_patchY_eq_zero hdata W.1) hA hAB hgrad
  rw [integral_congr_ae (ae_restrict_of_ae
    (G.patchf_ae W (patchY c D F Dv ξ DdF) hj)), integral_const_mul, h, mul_zero]

/-- The input `-f_j` lies in the domain of the annular lift. -/
theorem PatchCtx.clearDomain (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω)
    (hj : j ∈ insert D (patchI p H D)) :
    ClearDomain (obstacleSet (holeBalls p H)) j.rootCenter j.rootRadius
      (fun x => -(patchf p H D Dχ Dω (patchY c D F Dv ξ DdF) j x)) := by
  refine ⟨((X.memLp_patchf hdata W hj).mono_measure Measure.restrict_le_self).neg, ?_⟩
  rw [integral_neg, X.integral_patchf_eq_zero hdata W hj, neg_zero]

end IsotropicDrift.Foundations.PatchA
