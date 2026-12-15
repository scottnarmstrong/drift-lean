/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.Current
import IsotropicDrift.Foundations.PatchA.Gradient
import IsotropicDrift.Foundations.PatchCore.ErrorIdentity
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import IsotropicDrift.Proofs.Holes.ComponentTopology
import PDEFoundation.Sobolev.H1.LevelSets
import PDEFoundation.Sobolev.Ch4.Truncation

/-!
# The identity of `l.patch`(a)

`𝐜ᵗ∇w - ∇·P = -1_D F - ξ + 𝓔F`, with the regularity, boundary values and support statements of
Section 11, obtained from the formulas `e.patch` and `e.patch.err` (Section 11).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F Dv ξ : Vec d → Vec d}
  {v : Vec d → ℝ}

/-- A weak gradient vanishes almost everywhere where the function vanishes. -/
private theorem ae_weakGradient_eq_zero {q : ℝ≥0∞} (hq : 2 ≤ q) {f : Vec d → ℝ}
    {G : Vec d → Vec d} (hf : MemLp f q volume) (hG : VecMemLp q univ G)
    (hw : HasWeakGradientOn univ f G) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), f x = 0 → G x = 0 := by
  have hball (k : ℕ) : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ Metric.ball (0 : Vec d) (k + 1) → f x = 0 → G x = 0 := by
    have hU := Ch4Infra.isOpenBoundedConvexDomain_ball (0 : Vec d) ((k : ℝ) + 1)
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec d) ((k : ℝ) + 1))) :=
      isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
    let u : H1Function (Metric.ball (0 : Vec d) ((k : ℝ) + 1)) :=
      { toFun := f
        grad := G
        memL2 := (hf.mono_measure Measure.restrict_le_self).mono_exponent hq
        gradMemL2 := fun i =>
          ((hG i).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)).mono_exponent hq
        hasWeakGradient := HasWeakGradientOn.restrict Metric.isOpen_ball (subset_univ _) hw }
    have h := u.grad_ae_zero_on_level_set hU 0
    exact (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp h
  filter_upwards [ae_all_iff.mpr hball] with x hx
  obtain ⟨k, hk⟩ := exists_nat_gt (dist x 0)
  exact hx k (Metric.mem_ball.mpr (hk.trans (lt_add_one _)))

/-- The conclusions of `l.patch`(a) preceding the estimates (Section 11): `d_F`, the
scalar `w`, the potential `P` and the identity, for every compact correction of the datum. -/
theorem PatchCtx.identity (X : PatchCtx κ p kit n H tr D c) {out : PatchOut d}
    (hout : IsPatchOut p kit n H tr D c F v Dv ξ out)
    (hscalar : ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (c x).transpose) (vecIndicator D.carrier F)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
        (out.w =ᵐ[volume.restrict D.carrier] fun x => v x + dF x) ∧
        (∀ D' ∈ holes p H, D' ≠ D → ∃ b : ℝ,
          out.w =ᵐ[volume.restrict D'.carrier] fun _ => b) ∧
        (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → out.w x = 0)) :
    ∃ (dF : Vec d → ℝ) (DdF Dw : Vec d → Vec d)
      (P₀ : Vec d → Mat d) (DP : Fin d → Fin d → Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (c x).transpose) (vecIndicator D.carrier F)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
        IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) dF DdF ∧
        (out.w =ᵐ[volume.restrict D.carrier] fun x => v x + dF x) ∧
        (∀ D' ∈ holes p H, D' ≠ D → ∃ c' : ℝ,
          out.w =ᵐ[volume.restrict D'.carrier] fun _ => c') ∧
        (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → out.w x = 0) ∧
        out.P =ᵐ[volume] P₀ ∧
        IsW10pMat (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) P₀ DP ∧
        (∀ᵐ x ∂volume, IsSkew (out.P x)) ∧
        IsW1pMat (2 * d : ℕ) univ out.P DP ∧
        MemLp out.w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) univ Dw ∧
        HasWeakGradientOn univ out.w Dw ∧
        (∀ᵐ x ∂volume, matTVec (c x) (Dw x) - colDiv DP x =
          -(vecIndicator D.carrier F x) - ξ x + out.E x) ∧
        (∀ᵐ x ∂volume, (x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
            ⋃ D' ∈ holes p H, D'.carrier) ∨ out.E x = 0) := by
  have G := X.geom
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by have := G.standing.1; omega)
  obtain ⟨hdata, dF, DdF, Dχ, Dω, W, hw, hP, hE⟩ := (isPatchOut_iff ..).mp hout
  let a := patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF))
  let J := patchJ p H D (patchY c D F Dv ξ DdF) a
  have hsweep := (X.sweep G.standing n).1 _ _ G.pairs D.rootCenter (1.65 * D.rootRadius)
    SweepDomain.outward (patchVA p n H tr D)
  have hconcl := hsweep.1 J (X.sweepInput hdata W)
  obtain ⟨_, DP, _, _, _, hskew, hdiv, hzero, _⟩ := hconcl
  let P₀ := patchTheta p kit n H tr D J
  have h10 : IsW10pMat (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) P₀ DP :=
    hzero rfl
  have hind : (eBall D.rootCenter (1.65 * D.rootRadius)).indicator P₀ = P₀ := by
    funext x
    by_cases hx : x ∈ eBall D.rootCenter (1.65 * D.rootRadius)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      ext i j
      exact ((h10 i j).2.1 x hx).symm
  have hPP : out.P =ᵐ[volume] P₀ := by
    change out.P =ᵐ[volume] (eBall D.rootCenter (1.65 * D.rootRadius)).indicator P₀ at hP
    rwa [hind] at hP
  have hentry : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i j, out.P x i j = P₀ x i j := by
    filter_upwards [hPP] with x hx i j
    rw [hx]
  have hdivAll : ∀ᵐ x ∂(volume : Measure (Vec d)), colDiv DP x = J x := by
    have hz : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i j, P₀ x i j = 0 → DP i j x = 0 :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
        ae_weakGradient_eq_zero hq (h10 i j).2.2.1 (h10 i j).2.2.2.1 (h10 i j).2.2.2.2
    filter_upwards [hz, X.patchJ_ae_zero_off hdata W,
      (ae_restrict_iff' (eBall_isOpen D.rootCenter
        (1.65 * D.rootRadius)).measurableSet).mp hdiv] with x hx hJ0 hin
    by_cases hxB : x ∈ eBall D.rootCenter (1.65 * D.rootRadius)
    · exact hin hxB
    · refine Eq.trans ?_ (hJ0 hxB).symm
      funext j
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hx i j ((h10 i j).2.1 x hxB), Pi.zero_apply]
  have hreg := (X.regular F hdata.1 dF DdF W.1).1
  have hwae : patchW p H D v dF =ᵐ[volume] out.w := hw.symm
  have hgrad : HasWeakGradientOn univ out.w (patchDw p H D dF Dv DdF Dχ Dω) :=
    SobolevAdapt.hasWeakGradientOn_congr_ae (X.hasWeakGradientOn_patchW hdata W)
      (by rw [volumeOn, Measure.restrict_univ]; exact hwae) Filter.EventuallyEq.rfl
  obtain ⟨dF', DdF', hsol', hwD, hwother, hwoff⟩ := hscalar
  have hdFeq : dF' =ᵐ[volume.restrict D.carrier] dF := by
    have := isFiniteMeasure_eBall D.rootCenter (1.8 * D.rootRadius)
    obtain ⟨μ, M, hμ, hc⟩ := X.coeff
    have hF : MemVectorL2On (eBall D.rootCenter (1.8 * D.rootRadius))
        (vecIndicator D.carrier F) := fun i =>
      ((G.memLp_vecIndicator hdata.1 i).mono_measure Measure.restrict_le_self).mono_exponent hq
    refine ae_restrict_of_ae_restrict_of_subset ?_ (PatchCore.patch_dirichlet_unique
      G.standing.1 (eBall_isOpen _ _) (isBounded_eBall _ _) hμ hc hF hsol' W.1).1
    intro x hx
    have h : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius :=
      G.subset_ball D G.mem hx
    change vecEuclideanNorm (x - D.rootCenter) < 1.8 * D.rootRadius
    linarith only [h, G.radius_pos D G.mem]
  refine ⟨dF, DdF, patchDw p H D dF Dv DdF Dχ Dω, P₀, DP, W.1, hreg, ?_, hwother, hwoff, hPP,
    h10, ?_, ?_, (X.memLp_patchW hdata W).ae_eq hwae, X.memLp_patchDw hdata W, hgrad, ?_, ?_⟩
  · filter_upwards [hwD, hdFeq] with x hx hx'
    rw [hx, hx']
  · filter_upwards [hPP] with x hx
    rw [hx]
    by_cases hxB : x ∈ eBall D.rootCenter (1.65 * D.rootRadius)
    · exact hskew x hxB
    · have h0 : P₀ x = 0 := by
        ext i j
        exact (h10 i j).2.1 x hxB
      rw [h0, IsSkew, Matrix.transpose_zero, neg_zero]
  · refine ⟨fun i j => ?_, fun i j => ?_, fun i j => (h10 i j).2.2.2.1⟩
    · rw [Measure.restrict_univ]
      refine (h10 i j).2.2.1.ae_eq ?_
      filter_upwards [hentry] with x hx
      exact (hx i j).symm
    · refine SobolevAdapt.hasWeakGradientOn_congr_ae (h10 i j).2.2.2.2 ?_
        Filter.EventuallyEq.rfl
      rw [volumeOn, Measure.restrict_univ]
      filter_upwards [hentry] with x hx
      exact (hx i j).symm
  · obtain ⟨S, _, hSD, h0⟩ := hdata.2.2.2.2.2.1
    filter_upwards [hdivAll, hE, h0] with x hx hxE hx0
    rw [hx, hxE]
    have hdat : patchPi p H D x * holeCutoff p H D x ≠ 1 →
        Dv x = 0 ∧ vecIndicator D.carrier F x = 0 ∧ ξ x = 0 := by
      intro hne
      have hxD : x ∉ D.carrier := fun h => hne (G.mask_eq_one h)
      have h := hx0 fun h => hxD (hSD h)
      exact ⟨h.2.1, ite_eq_right hxD, h.2.2⟩
    have h := PatchCore.patch_error_identity G.finite.toFinset G.finite_insert.toFinset (c x)
      (patchPi p H D x * holeCutoff p H D x) (dF x) (Dv x) (DdF x) (Dχ x)
      (vecIndicator D.carrier F x) (ξ x) (fun i => Dω i x) (fun j => a j x)
      (fun i => holeCutoff p H D i.rootCenter) (patchMean p H dF) hdat
    simp only [patchDw_apply, patchE, finsum_mem_eq_finite_toFinset_sum _ G.finite,
      finsum_mem_eq_finite_toFinset_sum _ G.finite_insert, J, G.patchJ_eq, patchY]
    exact h
  · have ha : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ G.finite_insert.toFinset,
        (x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → a j x = 0) ∧
          (x ∈ obstacleSet (holeBalls p H) → a j x = 0) := by
      refine (Finset.eventually_all _).mpr fun j hj => ?_
      have hj0 := G.finite_insert.mem_toFinset.mp hj
      exact (X.patcha_ae_zero_off hdata W hj0).and (X.patcha_props hdata W hj0).2.1
    have homega : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i ∈ G.finite.toFinset,
        Dω i x = patchCoef p H D i • classicalGradient (holeCutoff p H i) x := by
      refine (Finset.eventually_all _).mpr fun i hi => ?_
      have hi' := G.finite.mem_toFinset.mp hi
      exact G.ae_eq_omegaGradient hi' (W.2.2.2 i hi').1 (W.2.2.2 i hi').2
    filter_upwards [hE, ha, homega, G.ae_eq_classicalGradient G.mem W.2.1 W.2.2.1]
      with x hx hxa hxo hxχ
    by_cases hmem : x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
        ⋃ D' ∈ holes p H, D'.carrier
    · exact Or.inl hmem
    refine Or.inr ?_
    have hcase : x ∉ eBall D.rootCenter (1.65 * D.rootRadius) ∨
        ∃ D' ∈ holes p H, x ∈ D'.carrier := by
      by_cases hxB : x ∈ eBall D.rootCenter (1.65 * D.rootRadius)
      · refine Or.inr ?_
        have h : x ∈ ⋃ D' ∈ holes p H, D'.carrier := by
          by_contra h
          exact hmem ⟨hxB, h⟩
        simpa only [mem_iUnion, exists_prop] using h
      · exact Or.inl hxB
    have hg (j : Hole d) (hj : j ∈ insert D (patchI p H D)) :
        classicalGradient (holeCutoff p H j) x = 0 := by
      rcases hcase with h | ⟨D', hD', hxD'⟩
      · exact G.gradient_off_clearA (G.mem_of_mem_insert hj)
          fun h' => h (G.clearA_subset hj h')
      · exact G.gradient_on_hole (G.mem_of_mem_insert hj) hD' hxD'
    have haz (j : Hole d) (hj : j ∈ G.finite_insert.toFinset) : a j x = 0 := by
      rcases hcase with h | ⟨D', hD', hxD'⟩
      · exact (hxa j hj).1 h
      · exact (hxa j hj).2 (G.hole_subset_obstacle hD' hxD')
    have hm : matTVec (c x) 0 = 0 := Matrix.mulVec_zero _
    rw [hx]
    unfold patchE
    rw [finsum_mem_eq_finite_toFinset_sum _ G.finite,
      finsum_mem_eq_finite_toFinset_sum _ G.finite_insert, hxχ, hg D (mem_insert D _), hm,
      smul_zero, zero_sub]
    have h1 : ∑ i ∈ G.finite.toFinset, (holeCutoff p H D i.rootCenter *
        (dF x - patchMean p H dF i)) • matTVec (c x) (Dω i x) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hxo i hi, hg i (mem_insert_of_mem D (G.finite.mem_toFinset.mp hi)), smul_zero, hm,
        smul_zero]
    rw [h1, neg_zero, zero_add]
    exact Finset.sum_eq_zero haz

end IsotropicDrift.Foundations.PatchA
