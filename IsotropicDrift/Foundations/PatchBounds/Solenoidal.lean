/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchBounds.Terms
import IsotropicDrift.Foundations.PatchCore.CompletedCurrent
import IsotropicDrift.Foundations.PatchCore.CutoffCurrent
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Foundations.PatchCore.Masks
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The current `J` of the compact correction

The facts of Section 11 about `J = Π_D χ Y - Σ_j a_j` needed to apply the sweep:
`J ∈ L^{2d}(ℝ^d)` is solenoidal, has support in `B_{1.65}` and vanishes on the other holes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore

variable {d : ℕ} {p : ConstructionParams d} {C₀ : ℝ} {n tr : ℕ} {H : Set (Label d)}
  {D j : Hole d} {a : Vec d → Mat d} {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d}
  {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}
  {F : Vec d → Vec d} {v : Vec d → ℝ} {Dv ξ : Vec d → Vec d}
  {dF : Vec d → ℝ} {DdF : Vec d → Vec d}

/-- The weight `Π_D χ` lies in `[0, 1]`. -/
theorem patch_weight_nonneg_le_one (g : PatchGeometry p n H D) (x : Vec d) :
    0 ≤ (∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) * holeCutoff p H D x ∧
      (∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) * holeCutoff p H D x ≤ 1 := by
  have h1 : ∀ j : Hole d, 0 ≤ 1 - holeCutoff p H j x ∧ 1 - holeCutoff p H j x ≤ 1 := by
    intro j
    have := holeCutoff_nonneg_le_one (p := p) (H := H) (D := j) x
    exact ⟨sub_nonneg.mpr this.2, by linarith only [this.1]⟩
  have hD := holeCutoff_nonneg_le_one (p := p) (H := H) (D := D) x
  rw [finprod_mem_eq_finite_toFinset_prod _ g.finite]
  have h0 : 0 ≤ ∏ j ∈ g.finite.toFinset, (1 - holeCutoff p H j x) :=
    Finset.prod_nonneg fun j _ => (h1 j).1
  have h2 : ∏ j ∈ g.finite.toFinset, (1 - holeCutoff p H j x) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (h1 j).1) fun j _ => (h1 j).2
  exact ⟨mul_nonneg h0 hD.1, (mul_le_mul h2 hD.2 hD.1 zero_le_one).trans_eq (one_mul 1)⟩

/-- `Π_D χ` vanishes off `B_{1.65}`. -/
theorem patch_weight_eq_zero (g : PatchGeometry p n H D) {x : Vec d}
    (hx : x ∉ eBall D.rootCenter (1.65 * D.rootRadius)) :
    (∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) * holeCutoff p H D x = 0 := by
  have hR := g.radius_pos D (g.hole D (mem_insert D _))
  have h0 : holeCutoff p H D x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hs => hx ?_
    exact eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR.le)
      (g.support D (mem_insert D _) hs)
  rw [h0, mul_zero]

/-- `cᵗ∇d_F + cᵗ∇v + 1_D F + ξ ∈ L^{2d}(B_{1.65})`. -/
theorem patch_current_memLp (g : PatchGeometry p n H D)
    (hp : PatchHyp p C₀ n H tr D a ρ Dρ h Dh) (hdata : PatchData D (gaugedCoeff a ρ h) F v Dv ξ)
    (hDdF : VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) DdF) :
    VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
      (patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF) := by
  classical
  let W := eBall D.rootCenter (1.65 * D.rootRadius)
  let c := gaugedCoeff a ρ h
  have hWB : W ⊆ eBall D.rootCenter (1.8 * D.rootRadius) := patch_ball_sub_equation g
  have hDm : MeasurableSet D.carrier := by
    have hD := g.hole D (mem_insert D _)
    have hu : IsOpen (ballsUnion (obstacleBalls 2.50 (holeList H))) :=
      isOpen_iUnion fun Q => isOpen_iUnion fun _ =>
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const
    obtain ⟨x, _, he⟩ := hD.1
    rw [← he]
    exact hu.connectedComponentIn.measurableSet
  have hDv : VecMemLp (2 * d : ℕ) W Dv := fun i =>
    (hdata.2.2.2.1 i).mono_measure (Measure.restrict_mono_set _ (subset_univ _))
  have hξ : VecMemLp (2 * d : ℕ) W ξ := fun i =>
    (hdata.2.2.2.2.1 i).mono_measure (Measure.restrict_mono_set _ (subset_univ _))
  have hF : VecMemLp (2 * d : ℕ) W (vecIndicator D.carrier F) := by
    intro i
    have hI : MemLp (D.carrier.indicator (fun x => F x i)) (2 * d : ℕ) volume :=
      (memLp_indicator_iff_restrict hDm).mpr (hdata.1 i)
    refine (hI.mono_measure Measure.restrict_le_self).ae_eq (ae_of_all _ fun x => ?_)
    change D.carrier.indicator (fun y => F y i) x = vecIndicator D.carrier F x i
    by_cases hx : x ∈ D.carrier
    · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
    · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]
  obtain ⟨_, M, _, hA⟩ := patch_coeff_transpose_boundedCoercive hp
  -- the product `cᵗ(∇d_F + ∇v)`
  have hsum : VecMemLp (2 * d : ℕ) W (fun x => DdF x + Dv x) := fun i =>
    (hDdF i).add (hDv i)
  have hcm : AEStronglyMeasurable c (volume.restrict W) :=
    (aestronglyMeasurable_patch_coeff hp).mono_measure (Measure.restrict_mono_set _ hWB)
  have hmul : VecMemLp (2 * d : ℕ) W (fun x => matTVec (c x) (DdF x + Dv x)) := by
    intro i
    have hm : AEStronglyMeasurable (fun x => matTVec (c x) (DdF x + Dv x) i)
        (volume.restrict W) := by
      refine AEMeasurable.aestronglyMeasurable ?_
      change AEMeasurable (fun x => ∑ k, c x k i * (DdF x + Dv x) k) (volume.restrict W)
      exact Finset.aemeasurable_fun_sum _ fun k _ =>
        ((continuous_id.matrix_elem k i).comp_aestronglyMeasurable hcm).aemeasurable.mul
          (hsum k).aestronglyMeasurable.aemeasurable
    have hs : MemLp (fun x => ∑ k, ‖(DdF x + Dv x) k‖) (2 * d : ℕ) (volume.restrict W) :=
      memLp_finsetSum _ fun k _ => (hsum k).norm
    refine MemLp.of_le_mul (c := max M 0) hs hm ?_
    have hAW := ae_restrict_of_ae_restrict_of_subset hWB hA.bound
    filter_upwards [hAW] with x hx
    have h1 : ‖matTVec (c x) (DdF x + Dv x) i‖ ≤
        vecEuclideanNorm (matTVec (c x) (DdF x + Dv x)) :=
      (norm_le_pi_norm _ i).trans (norm_le_vecEuclideanNorm _)
    have h2 : vecEuclideanNorm (matTVec (c x) (DdF x + Dv x)) ≤
        max M 0 * vecEuclideanNorm (DdF x + Dv x) :=
      (hx _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _))
    refine (h1.trans h2).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    simpa only [Real.norm_eq_abs] using vecEuclideanNorm_le_sum_abs (DdF x + Dv x)
  intro i
  exact ((hmul i).add (hF i)).add (hξ i)

/-- The weight `Π_D χ` is continuous. -/
theorem patch_weight_continuous (g : PatchGeometry p n H D) :
    Continuous (fun x => (∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) *
      holeCutoff p H D x) := by
  have hwc : ∀ j ∈ insert D (patchNeighbors p H D), Continuous (holeCutoff p H j) := by
    intro j hj
    have hR := g.radius_pos j (g.hole j hj)
    refine (LipschitzWith.of_dist_le_mul
      (K := Real.toNNReal (7 / j.rootRadius * Real.sqrt d)) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    refine (abs_holeCutoff_sub_le hR x y).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (vecEuclideanNorm_le_sqrt_natCast_mul_norm (x - y))
      (div_nonneg (by norm_num) hR.le)
  simp only [finprod_mem_eq_finite_toFinset_prod _ g.finite]
  exact (continuous_finsetProd _ fun j hj => continuous_const.sub
    (hwc j (mem_insert_of_mem _ (g.finite.mem_toFinset.mp hj)))).mul (hwc D (mem_insert D _))

/-- `Π_D χ Y` is measurable on `ℝ^d`. -/
theorem patch_weighted_current_measurable (g : PatchGeometry p n H D)
    (hp : PatchHyp p C₀ n H tr D a ρ Dρ h Dh) (hdata : PatchData D (gaugedCoeff a ρ h) F v Dv ξ)
    (hDdF : VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) DdF) :
    AEStronglyMeasurable (fun x =>
      ((∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) * holeCutoff p H D x) •
        patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF x) volume := by
  let W := eBall D.rootCenter (1.65 * D.rootRadius)
  let Y := patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF
  have hWm : MeasurableSet W := (eBall_isOpen _ _).measurableSet
  have hYm : AEStronglyMeasurable Y (volume.restrict W) :=
    (aemeasurable_pi_iff.mpr fun i =>
      (patch_current_memLp g hp hdata hDdF i).aestronglyMeasurable.aemeasurable
      ).aestronglyMeasurable
  have hind : AEStronglyMeasurable (W.indicator Y) volume :=
    (aestronglyMeasurable_indicator_iff hWm).mpr hYm
  have he : (fun x => ((∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) *
        holeCutoff p H D x) • Y x) =
      fun x => ((∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) *
        holeCutoff p H D x) • W.indicator Y x := by
    funext x
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
    · rw [patch_weight_eq_zero g hx, zero_smul, zero_smul]
  change AEStronglyMeasurable (fun x => ((∏ᶠ j ∈ patchNeighbors p H D,
    (1 - holeCutoff p H j x)) * holeCutoff p H D x) • Y x) volume
  rw [he]
  exact (patch_weight_continuous g).aestronglyMeasurable.smul hind

/-- `Π_D χ Y ∈ L^q(ℝ^d)` for `q ≤ 2d`. -/
theorem patch_weighted_current_memLp (g : PatchGeometry p n H D)
    (hp : PatchHyp p C₀ n H tr D a ρ Dρ h Dh) (hdata : PatchData D (gaugedCoeff a ρ h) F v Dv ξ)
    (hDdF : VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) DdF)
    {q : ℝ≥0∞} (hq : q ≤ (2 * d : ℕ)) :
    MemLp (fun x =>
      ((∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) * holeCutoff p H D x) •
        patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF x) q volume := by
  let W := eBall D.rootCenter (1.65 * D.rootRadius)
  let Y := patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF
  have hWm : MeasurableSet W := (eBall_isOpen _ _).measurableSet
  have : IsFiniteMeasure (volume.restrict W) := patch_isFiniteMeasure_ball _ _
  have hYW : MemLp (fun x => Y x) q (volume.restrict W) :=
    MemLp.of_eval fun i => (patch_current_memLp g hp hdata hDdF i).mono_exponent hq
  have hind : MemLp (W.indicator Y) q volume := (memLp_indicator_iff_restrict hWm).mpr hYW
  refine MemLp.of_le hind (patch_weighted_current_measurable g hp hdata hDdF)
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ W
  · have h := patch_weight_nonneg_le_one g x
    rw [indicator_of_mem hx, norm_smul, Real.norm_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  · rw [patch_weight_eq_zero g hx, zero_smul, norm_zero]
    exact norm_nonneg _

private theorem patch_weakDivergence_congr {J J' : Vec d → Vec d} {f f' : Vec d → ℝ}
    (h : IsWeakDivergence J f) (hJ : J =ᵐ[volume] J') (hf : f =ᵐ[volume] f') :
    IsWeakDivergence J' f' := by
  have hloc : ∀ {E : Type} [NormedAddCommGroup E] {u u' : Vec d → E},
      LocallyIntegrable u volume → u =ᵐ[volume] u' → LocallyIntegrable u' volume :=
    fun hu he x => (hu x).congr (Filter.EventuallyEq.filter_mono he le_rfl)
  refine ⟨hloc h.1 hJ, hloc h.2.1 hf, fun φ hφ hc => ?_⟩
  have h1 : (∫ x, f' x * φ x) = ∫ x, f x * φ x :=
    integral_congr_ae (hf.mono fun x hx => by simp only [hx])
  have h2 : (∫ x, vecDot (J' x) (fun i => fderiv ℝ φ x (basisVec i))) =
      ∫ x, vecDot (J x) (fun i => fderiv ℝ φ x (basisVec i)) :=
    integral_congr_ae (hJ.mono fun x hx => by simp only [hx])
  rw [h1, h2]
  exact h.2.2 φ hφ hc

private theorem patch_integrable_test {u : Vec d → ℝ} (hu : LocallyIntegrable u volume)
    {φ : Vec d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => u x * φ x) volume := by
  have h := hu.integrable_smul_left_of_hasCompactSupport hφ hc
  exact h.congr (ae_of_all _ fun x => by simp only [smul_eq_mul, mul_comm])

/-- A weak divergence identity is stable under finite linear combinations. -/
private theorem patch_weakDivergence_sum {ι : Type*} (s : Finset ι) (k : ι → ℝ)
    (J : ι → Vec d → Vec d) (f : ι → Vec d → ℝ)
    (h : ∀ i ∈ s, IsWeakDivergence (J i) (f i)) :
    IsWeakDivergence (fun x => ∑ i ∈ s, k i • J i x) (fun x => ∑ i ∈ s, k i * f i x) := by
  have hJ : LocallyIntegrable (fun x => ∑ i ∈ s, k i • J i x) volume :=
    locallyIntegrable_finsetSum s fun i hi => (h i hi).1.smul (k i)
  have hf : LocallyIntegrable (fun x => ∑ i ∈ s, k i * f i x) volume :=
    locallyIntegrable_finsetSum s fun i hi => (h i hi).2.1.smul (k i)
  refine ⟨hJ, hf, fun φ hφ hc => ?_⟩
  let G : Vec d → Vec d := fun x i => fderiv ℝ φ x (basisVec i)
  have hG : ∀ i, Continuous (fun x => G x i) := fun i =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hGc : ∀ i, HasCompactSupport (fun x => G x i) := fun i =>
    hc.fderiv_apply ℝ (basisVec i)
  have hJi : ∀ i ∈ s, Integrable (fun x => vecDot (J i x) (G x)) volume := by
    intro i hi
    refine integrable_finsetSum _ fun l _ => ?_
    refine patch_integrable_test (fun x => ?_) (hG l) (hGc l)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l
      ).integrableAtFilter_comp ((h i hi).1 x)
  have hfi : ∀ i ∈ s, Integrable (fun x => f i x * φ x) volume := fun i hi =>
    patch_integrable_test (h i hi).2.1 hφ.continuous hc
  have h1 : (∫ x, (∑ i ∈ s, k i * f i x) * φ x) = ∑ i ∈ s, k i * ∫ x, f i x * φ x := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum s fun i hi => (hfi i hi).const_mul (k i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have h2 : (∫ x, vecDot (∑ i ∈ s, k i • J i x) (G x)) =
      ∑ i ∈ s, k i * ∫ x, vecDot (J i x) (G x) := by
    have he : (fun x => vecDot (∑ i ∈ s, k i • J i x) (G x)) =
        fun x => ∑ i ∈ s, k i * vecDot (J i x) (G x) := by
      funext x
      simp only [vecDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [he, integral_finsetSum s fun i hi => (hJi i hi).const_mul (k i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  change (∫ x, (∑ i ∈ s, k i * f i x) * φ x) = -∫ x, vecDot (∑ i ∈ s, k i • J i x) (G x)
  rw [h1, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(h i hi).2.2 φ hφ hc, mul_neg]

/-- **`J` is solenoidal on `ℝ^d`** (Section 11), given the lifts `a_j` with
`∇·a_j = 1_{A_j ∖ K} f_j`. -/
theorem patch_current_divFree (hd : 3 ≤ d) (g : PatchGeometry p n H D)
    (hp : PatchHyp p C₀ n H tr D a ρ Dρ h Dh) (hdata : PatchData D (gaugedCoeff a ρ h) F v Dv ξ)
    (hsol : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF)
    (hDdF : VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) DdF)
    {Dχ : Vec d → Vec d} {Dω : Hole d → Vec d → Vec d}
    (hχm : VecMemLp ⊤ univ Dχ) (hχw : HasWeakGradientOn univ (holeCutoff p H D) Dχ)
    (hω : ∀ i ∈ patchNeighbors p H D, VecMemLp ⊤ univ (Dω i) ∧
      HasWeakGradientOn univ (fun x => holeCutoff p H i x *
        ∏ᶠ (j ∈ patchNeighbors p H D) (_ : holeGen p H i < holeGen p H j),
          (1 - holeCutoff p H j x)) (Dω i))
    (al : Hole d → Vec d → Vec d) (s : Finset (Hole d))
    (hs : ∀ j, j ∈ s ↔ j ∈ insert D (patchNeighbors p H D))
    (hal : ∀ j ∈ s, MemLp (al j) 2 volume)
    (hf : ∀ j ∈ s, MemLp (patchDatum p H D Dχ Dω
      (patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF) j) (2 * d : ℕ)
      (volume.restrict (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H))))
    (hdiv : ∀ j ∈ s, IsWeakDivergence (al j)
      ((clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)).indicator
        (patchDatum p H D Dχ Dω (patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF) j))) :
    IsDivFreeOn univ (fun x =>
      ((∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) * holeCutoff p H D x) •
          patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF x -
        ∑ j ∈ s, al j x) := by
  classical
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  let W := eBall D.rootCenter (1.65 * D.rootRadius)
  let Y := patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF
  let I := patchNeighbors p H D
  let w : Vec d → ℝ := fun x =>
    (∏ᶠ j ∈ I, (1 - holeCutoff p H j x)) * holeCutoff p H D x
  have hBo : IsOpen B := eBall_isOpen _ _
  have hWB : W ⊆ B := patch_ball_sub_equation g
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have : IsFiniteMeasure (volume.restrict B) := patch_isFiniteMeasure_ball _ _
  -- `Y ∈ L²(B)`
  have hY2 : MemVectorL2On B Y := by
    have hF := patch_indicator_memVectorL2 hd g hdata.1
    obtain ⟨_, M, _, hA⟩ := patch_coeff_transpose_boundedCoercive hp
    have hDdF2 : VecMemLp 2 B DdF := hsol.2.2.2.2.1
    have hDv : VecMemLp 2 B Dv := fun i =>
      ((hdata.2.2.2.1 i).mono_measure (Measure.restrict_mono_set _ (subset_univ B))
        ).mono_exponent hq
    have hξ : VecMemLp 2 B ξ := fun i =>
      ((hdata.2.2.2.2.1 i).mono_measure (Measure.restrict_mono_set _ (subset_univ B))
        ).mono_exponent hq
    have hsum : VecMemLp 2 B (fun x => DdF x + Dv x) := fun i => (hDdF2 i).add (hDv i)
    have hcm := aestronglyMeasurable_patch_coeff hp
    have hmul : VecMemLp 2 B (fun x => matTVec (gaugedCoeff a ρ h x) (DdF x + Dv x)) := by
      intro i
      have hm : AEStronglyMeasurable
          (fun x => matTVec (gaugedCoeff a ρ h x) (DdF x + Dv x) i) (volume.restrict B) := by
        refine AEMeasurable.aestronglyMeasurable ?_
        change AEMeasurable (fun x => ∑ k, gaugedCoeff a ρ h x k i * (DdF x + Dv x) k)
          (volume.restrict B)
        exact Finset.aemeasurable_fun_sum _ fun k _ =>
          ((continuous_id.matrix_elem k i).comp_aestronglyMeasurable hcm).aemeasurable.mul
            (hsum k).aestronglyMeasurable.aemeasurable
      have hs : MemLp (fun x => ∑ k, ‖(DdF x + Dv x) k‖) 2 (volume.restrict B) :=
        memLp_finsetSum _ fun k _ => (hsum k).norm
      refine MemLp.of_le_mul (c := max M 0) hs hm ?_
      filter_upwards [hA.bound] with x hx
      have h1 : ‖matTVec (gaugedCoeff a ρ h x) (DdF x + Dv x) i‖ ≤
          vecEuclideanNorm (matTVec (gaugedCoeff a ρ h x) (DdF x + Dv x)) :=
        (norm_le_pi_norm _ i).trans (norm_le_vecEuclideanNorm _)
      have h2 : vecEuclideanNorm (matTVec (gaugedCoeff a ρ h x) (DdF x + Dv x)) ≤
          max M 0 * vecEuclideanNorm (DdF x + Dv x) :=
        (hx _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _))
      refine (h1.trans h2).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      simpa only [Real.norm_eq_abs] using vecEuclideanNorm_le_sum_abs (DdF x + Dv x)
    intro i
    exact ((hmul i).add (hF i)).add (hξ i)
  have htest := patch_current_test hd g hp hdata hsol
  -- the cutoff currents
  let J : Hole d → Vec d → Vec d := fun j => B.indicator fun x => holeCutoff p H j x • Y x
  let G : Hole d → Vec d → ℝ := fun j => B.indicator fun x =>
    vecDot (classicalGradient (holeCutoff p H j) x) (Y x)
  have hcut : ∀ j ∈ s, IsWeakDivergence (J j) (G j) := by
    intro j hj
    have hj' := (hs j).mp hj
    have hR := g.radius_pos j (g.hole j hj')
    have hsub : tsupport (holeCutoff p H j) ⊆ B :=
      (g.support j hj').trans ((eBall_mono_radius _
        (mul_le_mul_of_nonneg_right (by norm_num) hR.le)).trans
          ((g.ball_sub j hj').trans hWB))
    have hcomp : HasCompactSupport (holeCutoff p H j) := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
        ((patch_isBounded_eBall j.rootCenter (1.39 * j.rootRadius)).subset (g.support j hj'))
    refine isWeakDivergence_cutoff_current hBo (χ := holeCutoff p H j)
      (L := 7 / j.rootRadius) (M := 1) (fun x y => abs_holeCutoff_sub_le hR x y)
      (div_nonneg (by norm_num) hR.le) (fun x => ?_) hcomp hsub hY2 htest
    have h := holeCutoff_nonneg_le_one (p := p) (H := H) (D := j) x
    rw [abs_of_nonneg h.1]
    exact h.2
  -- the coefficients of the linear combination
  let k : Hole d → ℝ := fun j =>
    if j = D then 1 else -(holeCutoff p H D j.rootCenter * patchFactor p H D j)
  have hsum := patch_weakDivergence_sum s k J G hcut
  have hDs : D ∈ s := (hs D).mpr (mem_insert D _)
  have herase : ∀ j ∈ s.erase D, j ∈ I := fun j hj =>
    (mem_insert_iff.mp ((hs j).mp (Finset.mem_of_mem_erase hj))).resolve_left
      (Finset.ne_of_mem_erase hj)
  have hIs : g.finite.toFinset = s.erase D := by
    ext j
    rw [Set.Finite.mem_toFinset, Finset.mem_erase, hs j]
    constructor
    · intro hj
      exact ⟨fun h => g.notMem (h ▸ hj), mem_insert_of_mem _ hj⟩
    · rintro ⟨hne, hj⟩
      exact (mem_insert_iff.mp hj).resolve_left hne
  have hmask : ∀ x, w x = ∑ j ∈ s, k j * holeCutoff p H j x := by
    intro x
    have hm := patch_masked_cutoff_eq_sub_sum g.finite D
      (fun i hi j hj hne heq => g.disjoint_support i hi j hj hne heq)
      (fun i hi => g.const_support i hi.1 D (g.gen_lt i hi)) x
    change w x = _ at hm
    rw [hm, ← Finset.add_sum_erase s _ hDs, finsum_mem_eq_finite_toFinset_sum _ g.finite, hIs]
    have hkD : k D = 1 := ite_eq_left rfl
    rw [hkD, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    have hkj : k j = -(holeCutoff p H D j.rootCenter * patchFactor p H D j) :=
      ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [hkj, neg_mul, mul_assoc]
    exact congrArg (fun t => -(holeCutoff p H D j.rootCenter * t))
      (patch_weight_eq g (herase j hj) x)
  have hJae : (fun x => ∑ j ∈ s, k j • J j x) =ᵐ[volume] fun x => w x • Y x := by
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ B
    · simp only [J, indicator_of_mem hx, smul_smul]
      rw [← Finset.sum_smul, ← hmask]
    · have h0 : w x = 0 := patch_weight_eq_zero g fun h => hx (hWB h)
      simp only [J, indicator_of_notMem hx, smul_zero, Finset.sum_const_zero, h0, zero_smul]
  -- the data
  let f : Hole d → Vec d → ℝ := fun j =>
    (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)).indicator
      (patchDatum p H D Dχ Dω Y j)
  have hfG : ∀ j ∈ s, (fun x => k j * G j x) =ᵐ[volume] f j := by
    intro j hj
    have hj' := (hs j).mp hj
    have hAB : clearA j.rootCenter j.rootRadius ⊆ B :=
      (patch_clearA_sub_clearAplus g hj').trans ((patch_clearAplus_sub g hj').trans hWB)
    have hdat : ∀ᵐ x ∂volume, patchDatum p H D Dχ Dω Y j x =
        k j * vecDot (classicalGradient (holeCutoff p H j) x) (Y x) := by
      by_cases hjD : j = D
      · filter_upwards [patch_chi_gradient_ae g hχm hχw] with x hx
        have hk : k j = 1 := ite_eq_left hjD
        rw [hk, one_mul, hjD]
        simp only [patchDatum, ite_true, hx]
      · have hjI : j ∈ I := (mem_insert_iff.mp hj').resolve_left hjD
        filter_upwards [patch_omega_gradient_ae g hjI (hω j hjI).1 (hω j hjI).2] with x hx
        have hk : k j = -(holeCutoff p H D j.rootCenter * patchFactor p H D j) :=
          ite_eq_right hjD
        have hv : vecDot (Dω j x) (Y x) = patchFactor p H D j *
            vecDot (classicalGradient (holeCutoff p H j) x) (Y x) := by
          rw [hx]
          simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
        simp only [patchDatum, ite_eq_right hjD, hk, hv, neg_mul, mul_assoc]
    filter_upwards [hdat, patch_ae_classicalGradient_support g hj'] with x hx hsupp
    by_cases hxE : x ∈ clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)
    · simp only [f, G, indicator_of_mem hxE, indicator_of_mem (hAB hxE.1), hx]
    · have h0 : classicalGradient (holeCutoff p H j) x = 0 := by
        by_contra h
        exact hxE (hsupp h)
      have hG0 : G j x = 0 := by
        simp only [G]
        refine indicator_apply_eq_zero.mpr fun _ => ?_
        simp only [h0, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      simp only [f, indicator_of_notMem hxE, hG0, mul_zero]
  have hfae : (fun x => ∑ j ∈ s, k j * G j x) =ᵐ[volume] fun x => ∑ j ∈ s, f j x := by
    have hall : ∀ᵐ x ∂volume, ∀ j ∈ s, k j * G j x = f j x :=
      (ae_ball_iff s.countable_toSet).mpr hfG
    filter_upwards [hall] with x hx
    exact Finset.sum_congr rfl hx
  have hdivY := patch_weakDivergence_congr hsum hJae hfae
  -- square integrability
  have hwY : MemLp (fun x => w x • Y x) 2 volume :=
    patch_weighted_current_memLp g hp hdata hDdF hq
  have hf2 : ∀ j ∈ s, MemLp (f j) 2 volume := by
    intro j hj
    have hj' := (hs j).mp hj
    let E := clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)
    have hEm : MeasurableSet E :=
      (patch_isOpen_annulus _ _ _).measurableSet.diff isClosed_closure.measurableSet
    have : IsFiniteMeasure (volume.restrict E) := by
      refine isFiniteMeasure_of_le (volume.restrict B) (Measure.restrict_mono_set _ ?_)
      exact sdiff_subset.trans ((patch_clearA_sub_clearAplus g hj').trans
        ((patch_clearAplus_sub g hj').trans hWB))
    exact (memLp_indicator_iff_restrict hEm).mpr ((hf j hj).mono_exponent hq)
  exact patch_completed_current_solenoidal s hwY hal hf2 hdivY hdiv

end IsotropicDrift.Foundations.PatchBounds
