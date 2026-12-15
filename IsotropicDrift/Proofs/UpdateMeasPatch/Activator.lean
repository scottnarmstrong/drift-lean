/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# An explicit divergence-free current which is nonzero on every component of a union of balls

For a finite family `F` of balls of positive radius let `h = ∑_{γ ∈ F} φ_γ`, where `φ_γ` is a
smooth bump supported in the ball `γ`, and let `Z = (∂₁h, -∂₀h, 0, …)`.  Then `Z` is continuous,
compactly supported, divergence free, vanishes off `⋃F`, and is not identically zero on the
component of `⋃F` of the centre of any ball of `F`.  It is used to express the sweep potential for
a prescribed active union through the canonical (Borel) active union of the data
(`p.sweep`, Section 8; used at Section 11).
-/

public section

open MeasureTheory Set IsotropicDrift.Construction PDE

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ}

/-- The bump `ψ(1 - 4|x - c|²/r²)`, supported in `B_{r/2}(c)`. -/
noncomputable def actBump (c : Vec d) (r : ℝ) (x : Vec d) : ℝ :=
  Real.smoothTransition (1 - 4 * (∑ i, (x i - c i) ^ 2) / r ^ 2)

/-- The planar curl `(∂₁h, -∂₀h)` in the coordinates `i₀, i₁`. -/
noncomputable def actCurl (i0 i1 : Fin d) (h : Vec d → ℝ) (x : Vec d) : Vec d := fun i =>
  (if i = i0 then fderiv ℝ h x (basisVec i1) else 0) -
    (if i = i1 then fderiv ℝ h x (basisVec i0) else 0)

/-- The sum of the bumps of a finite family of balls. -/
noncomputable def actPotential (F : Finset (Label d)) (x : Vec d) : ℝ :=
  ∑ γ ∈ F, actBump γ.center γ.radius x

theorem actBump_contDiff (c : Vec d) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (actBump c r) := by
  refine Real.smoothTransition.contDiff.comp ?_
  refine contDiff_const.sub ((contDiff_const.mul (ContDiff.sum fun i _ => ?_)).div_const _)
  exact ((contDiff_apply ℝ ℝ i).sub contDiff_const).pow 2

theorem actBump_nonneg (c : Vec d) (r : ℝ) (x : Vec d) : 0 ≤ actBump c r x :=
  Real.smoothTransition.nonneg _

theorem actBump_center (c : Vec d) (r : ℝ) : actBump c r c = 1 := by
  unfold actBump
  simp

/-- Where the bump is nonzero, `4 |x - c|² < r²`. -/
theorem actBump_sq_lt {c : Vec d} {r : ℝ} (hr : 0 < r) {x : Vec d} (hx : actBump c r x ≠ 0) :
    4 * (∑ i, (x i - c i) ^ 2) < r ^ 2 := by
  have h : 0 < 1 - 4 * (∑ i, (x i - c i) ^ 2) / r ^ 2 := by
    by_contra hc
    exact hx (Real.smoothTransition.zero_of_nonpos (not_lt.1 hc))
  have h2 : 4 * (∑ i, (x i - c i) ^ 2) / r ^ 2 < 1 := by linarith only [h]
  rwa [div_lt_one (pow_pos hr 2)] at h2

theorem actBump_support_subset_eBall {c : Vec d} {r : ℝ} (hr : 0 < r) {x : Vec d}
    (hx : actBump c r x ≠ 0) : x ∈ eBall c r := by
  have h := actBump_sq_lt hr hx
  change vecEuclideanNorm (x - c) < r
  have h2 : vecEuclideanNorm (x - c) ^ 2 < r ^ 2 := by
    rw [vecEuclideanNorm_sq]
    have h3 : vecNormSq (x - c) = ∑ i, (x i - c i) ^ 2 := by
      unfold vecNormSq vecDot
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, sq]
    rw [h3]
    have h0 : 0 ≤ ∑ i, (x i - c i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith only [h, h0]
  exact lt_of_pow_lt_pow_left₀ 2 hr.le h2

theorem actBump_hasCompactSupport (c : Vec d) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (actBump c r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r) fun x hx => ?_
  have h := actBump_sq_lt hr hx
  rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
  intro i
  rw [Real.dist_eq]
  have hi : (x i - c i) ^ 2 ≤ ∑ j, (x j - c j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j - c j)) (Finset.mem_univ i)
  have h2 : (x i - c i) ^ 2 ≤ r ^ 2 := by
    have h0 : 0 ≤ (x i - c i) ^ 2 := sq_nonneg _
    linarith only [h, hi, h0]
  exact abs_le_of_sq_le_sq h2 hr.le

/-- The closed support of the bump lies in the ball. -/
theorem actBump_tsupport_subset {c : Vec d} {r : ℝ} (hr : 0 < r) :
    tsupport (actBump c r) ⊆ eBall c r := by
  have hcl : IsClosed {x : Vec d | 4 * (∑ i, (x i - c i) ^ 2) ≤ r ^ 2} :=
    isClosed_le (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).pow 2)) continuous_const
  have hsub : tsupport (actBump c r) ⊆ {x : Vec d | 4 * (∑ i, (x i - c i) ^ 2) ≤ r ^ 2} :=
    closure_minimal (fun x hx => (actBump_sq_lt hr hx).le) hcl
  intro x hx
  have h : 4 * (∑ i, (x i - c i) ^ 2) ≤ r ^ 2 := hsub hx
  change vecEuclideanNorm (x - c) < r
  have h3 : vecNormSq (x - c) = ∑ i, (x i - c i) ^ 2 := by
    unfold vecNormSq vecDot
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, sq]
  have h2 : vecEuclideanNorm (x - c) ^ 2 < r ^ 2 := by
    rw [vecEuclideanNorm_sq, h3]
    have h0 : 0 ≤ ∑ i, (x i - c i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hr2 : 0 < r ^ 2 := pow_pos hr 2
    linarith only [h, h0, hr2]
  exact lt_of_pow_lt_pow_left₀ 2 hr.le h2

/-- The directional derivative of the bump. -/
theorem fderiv_actBump (c : Vec d) (r : ℝ) (x v : Vec d) :
    fderiv ℝ (actBump c r) x v =
      deriv Real.smoothTransition (1 - 4 * (∑ i, (x i - c i) ^ 2) / r ^ 2) *
        (-(4 * (∑ i, 2 * (x i - c i) * v i) / r ^ 2)) := by
  have hq : HasFDerivAt (fun y : Vec d => ∑ i, (y i - c i) ^ 2)
      (∑ i, (2 * (x i - c i)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h1 : HasFDerivAt (fun y : Vec d => y i - c i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.sub_const _
    have h2 := h1.pow 2
    simpa [pow_one, smul_smul, two_mul] using h2
  have hin := ((hq.const_mul 4).mul_const (r ^ 2)⁻¹).const_sub 1
  have hψ : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (1 - 4 * (∑ i, (x i - c i) ^ 2) / r ^ 2))
      (1 - 4 * (∑ i, (x i - c i) ^ 2) * (r ^ 2)⁻¹) := by
    rw [← div_eq_mul_inv]
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable
      one_ne_zero).differentiableAt.hasDerivAt
  have h := hψ.comp_hasFDerivAt x hin
  have heq : actBump c r = Real.smoothTransition ∘
      fun y : Vec d => 1 - 4 * (∑ i, (y i - c i) ^ 2) * (r ^ 2)⁻¹ := by
    funext y
    simp only [actBump, Function.comp_apply, div_eq_mul_inv]
  rw [heq, h.fderiv]
  simp only [smul_apply, neg_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- The directional derivative of the bump is jointly measurable in the ball and the point. -/
theorem measurable_fderiv_actBump {X : Type*} [MeasurableSpace X] {c : X → Vec d} {r : X → ℝ}
    {y : X → Vec d} (hc : Measurable c) (hr : Measurable r) (hy : Measurable y) (v : Vec d) :
    Measurable fun a => fderiv ℝ (actBump (c a) (r a)) (y a) v := by
  simp only [fderiv_actBump]
  have hsub : ∀ i : Fin d, Measurable fun a => y a i - c a i := fun i =>
    ((measurable_pi_apply i).comp hy).sub ((measurable_pi_apply i).comp hc)
  have h1 : Measurable fun a => ∑ i, (y a i - c a i) ^ 2 :=
    Finset.measurable_sum _ fun i _ => (hsub i).pow_const 2
  have h2 : Measurable fun a => ∑ i, 2 * (y a i - c a i) * v i :=
    Finset.measurable_sum _ fun i _ => ((hsub i).const_mul 2).mul_const _
  have hψ : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  exact (hψ.measurable.comp (measurable_const.sub ((h1.const_mul 4).div (hr.pow_const 2)))).mul
    (((h2.const_mul 4).div (hr.pow_const 2)).neg)

theorem measurable_actCurl_actBump {X : Type*} [MeasurableSpace X] {c : X → Vec d} {r : X → ℝ}
    {y : X → Vec d} (hc : Measurable c) (hr : Measurable r) (hy : Measurable y)
    (i0 i1 : Fin d) :
    Measurable fun a => actCurl i0 i1 (actBump (c a) (r a)) (y a) := by
  refine Measurable.of_eval fun i => ?_
  unfold actCurl
  refine Measurable.sub ?_ ?_
  · by_cases h : i = i0
    · simp only [h, ↓reduceIte]
      exact measurable_fderiv_actBump hc hr hy _
    · simp only [h, ↓reduceIte, measurable_const]
  · by_cases h : i = i1
    · simp only [h, ↓reduceIte]
      exact measurable_fderiv_actBump hc hr hy _
    · simp only [h, ↓reduceIte, measurable_const]

theorem actPotential_contDiff (F : Finset (Label d)) :
    ContDiff ℝ (⊤ : ℕ∞) (actPotential F) :=
  ContDiff.sum fun γ _ => actBump_contDiff γ.center γ.radius

theorem actPotential_hasCompactSupport {F : Finset (Label d)} (hF : ∀ γ ∈ F, 0 < γ.radius) :
    HasCompactSupport (actPotential F) := by
  classical
  revert hF
  induction F using Finset.induction_on with
  | empty =>
      intro _
      have h : actPotential (∅ : Finset (Label d)) = 0 := by
        funext x
        simp [actPotential]
      rw [h]
      exact HasCompactSupport.zero
  | insert γ F hγ ih =>
      intro hF
      have h : actPotential (insert γ F) = actBump γ.center γ.radius + actPotential F := by
        funext x
        simp [actPotential, Finset.sum_insert hγ]
      rw [h]
      exact (actBump_hasCompactSupport _ (hF γ (Finset.mem_insert_self _ _))).add
        (ih fun β hβ => hF β (Finset.mem_insert_of_mem hβ))

/-- The curl of the potential is the sum of the curls of the bumps. -/
theorem actCurl_actPotential (i0 i1 : Fin d) (F : Finset (Label d)) (x : Vec d) :
    actCurl i0 i1 (actPotential F) x =
      ∑ γ ∈ F, actCurl i0 i1 (actBump γ.center γ.radius) x := by
  have h : fderiv ℝ (actPotential F) x = ∑ γ ∈ F, fderiv ℝ (actBump γ.center γ.radius) x := by
    refine fderiv_fun_sum fun γ _ => ?_
    exact ((actBump_contDiff γ.center γ.radius).differentiable (by simp)).differentiableAt
  funext i
  simp only [actCurl, h, sum_apply, Finset.sum_apply,
    Finset.sum_sub_distrib]
  congr 1 <;> split_ifs <;> simp

theorem continuous_actCurl {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i0 i1 : Fin d) :
    Continuous (actCurl i0 i1 h) := by
  have hc : ∀ v : Vec d, Continuous fun x => fderiv ℝ h x v := fun v =>
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  refine continuous_pi fun i => ?_
  unfold actCurl
  refine Continuous.sub ?_ ?_
  · split_ifs
    exacts [hc _, continuous_const]
  · split_ifs
    exacts [hc _, continuous_const]

theorem hasCompactSupport_actCurl {h : Vec d → ℝ} (hs : HasCompactSupport h) (i0 i1 : Fin d) :
    HasCompactSupport (actCurl i0 i1 h) := by
  refine HasCompactSupport.of_support_subset_isCompact (hs.fderiv ℝ).isCompact fun x hx => ?_
  by_contra hc
  have h0 : fderiv ℝ h x = 0 := image_eq_zero_of_notMem_tsupport hc
  refine hx ?_
  funext i
  simp [actCurl, h0]

/-- Integration by parts twice: `∫ ∂_v h ∂_w φ = -∫ h ∂_v ∂_w φ`. -/
private theorem integral_fderiv_mul_fderiv {h φ : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hs : HasCompactSupport h) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v w : Vec d) :
    ∫ x, fderiv ℝ h x v * fderiv ℝ φ x w =
      -∫ x, h x * fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ φ y w) :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hh' : Continuous fun x => fderiv ℝ h x v :=
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg' : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ φ y w) x v :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hhs' : HasCompactSupport fun x => fderiv ℝ h x v := hs.fderiv_apply ℝ v
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := h)
    (g := fun y => fderiv ℝ φ y w) (v := v)
    ((hh'.mul hg.continuous).integrable_of_hasCompactSupport (hhs'.mul_right))
    ((hh.continuous.mul hg').integrable_of_hasCompactSupport (hs.mul_right))
    ((hh.continuous.mul hg.continuous).integrable_of_hasCompactSupport (hs.mul_right))
    (fun x _ => (hh.differentiable (by simp)).differentiableAt)
    (fun x _ => (hg.differentiable (by simp)).differentiableAt)
  rw [h1, neg_neg]

/-- The curl of a bump vanishes off its ball. -/
theorem actCurl_actBump_eq_zero {c : Vec d} {r : ℝ} (hr : 0 < r) (i0 i1 : Fin d) {x : Vec d}
    (hx : x ∉ eBall c r) : actCurl i0 i1 (actBump c r) x = 0 := by
  have h0 : fderiv ℝ (actBump c r) x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun h => hx (actBump_tsupport_subset hr h)
  funext i
  simp [actCurl, h0]

/-- **The curl of a smooth compactly supported function is divergence free.** -/
theorem isDivFreeOn_actCurl {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hs : HasCompactSupport h) (i0 i1 : Fin d) :
    IsDivFreeOn univ (actCurl i0 i1 h) := by
  refine ⟨((continuous_actCurl hh i0 i1).locallyIntegrable).locallyIntegrableOn univ,
    fun φ hφ _ _ => ?_⟩
  rw [Measure.restrict_univ]
  have hpt : ∀ x, vecDot (actCurl i0 i1 h x) (fun i => fderiv ℝ φ x (basisVec i)) =
      fderiv ℝ h x (basisVec i1) * fderiv ℝ φ x (basisVec i0) -
        fderiv ℝ h x (basisVec i0) * fderiv ℝ φ x (basisVec i1) := by
    intro x
    simp only [vecDot, actCurl, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hint : ∀ v w : Vec d,
      Integrable (fun x => fderiv ℝ h x v * fderiv ℝ φ x w) volume := fun v w =>
    (((hh.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport ((hs.fderiv_apply ℝ v).mul_right)
  simp only [hpt]
  rw [integral_sub (hint _ _) (hint _ _), integral_fderiv_mul_fderiv hh hs hφ,
    integral_fderiv_mul_fderiv hh hs hφ, sub_eq_zero]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hd1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)).differentiableAt
  have happ : ∀ w v : Vec d, fderiv ℝ (fun y => fderiv ℝ φ y w) x v =
      fderiv ℝ (fderiv ℝ φ) x v w := by
    intro w v
    rw [fderiv_clm_apply hd1 (differentiableAt_const w)]
    simp
  have hsym : IsSymmSndFDerivAt ℝ φ x :=
    hφ.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  change h x * fderiv ℝ (fun y => fderiv ℝ φ y (basisVec i0)) x (basisVec i1) =
    h x * fderiv ℝ (fun y => fderiv ℝ φ y (basisVec i1)) x (basisVec i0)
  rw [happ, happ, hsym]

/-- **The curl of the potential is nonzero somewhere on every component** of the union of the
balls which contains a centre. -/
theorem exists_actCurl_ne_zero {F : Finset (Label d)} (hF : ∀ γ ∈ F, 0 < γ.radius)
    {i0 i1 : Fin d} (hi : i0 ≠ i1) {γ0 : Label d} (hγ0 : γ0 ∈ F) :
    ∃ y ∈ connectedComponentIn (ballsSet (F : Set (Label d))) γ0.center,
      actCurl i0 i1 (actPotential F) y ≠ 0 := by
  set h := actPotential F with hh
  set e : Vec d := basisVec i0 with he
  set g : ℝ → ℝ := fun s => h (γ0.center + s • e) with hg
  have hgc : Continuous g := (actPotential_contDiff F).continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : 0 < g 0 := by
    have h1 : actBump γ0.center γ0.radius γ0.center ≤ h γ0.center :=
      Finset.single_le_sum (f := fun γ : Label d => actBump γ.center γ.radius γ0.center)
        (fun γ _ => actBump_nonneg _ _ _) hγ0
    rw [actBump_center] at h1
    simp only [hg, zero_smul, add_zero]
    exact zero_lt_one.trans_le h1
  have hzero : ∃ s : ℝ, 0 ≤ s ∧ g s = 0 := by
    obtain ⟨R, hR⟩ := (actPotential_hasCompactSupport hF).isCompact.isBounded.subset_closedBall
      γ0.center
    refine ⟨|R| + 1, by positivity, ?_⟩
    change h (γ0.center + (|R| + 1) • e) = 0
    refine image_eq_zero_of_notMem_tsupport fun hc => ?_
    have h1 := hR hc
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul] at h1
    have he1 : 1 ≤ ‖e‖ := by
      have h2 := norm_le_pi_norm e i0
      have h3 : e i0 = 1 := by simp [he, basisVec_apply]
      rwa [h3, norm_one] at h2
    have h4 : ‖(|R| + 1 : ℝ)‖ = |R| + 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h4] at h1
    have h5 : |R| + 1 ≤ (|R| + 1) * ‖e‖ := le_mul_of_one_le_right (by positivity) he1
    linarith only [h1, h5, le_abs_self R]
  set Z : Set ℝ := {s | 0 ≤ s ∧ g s = 0} with hZ
  have hZc : IsClosed Z := (isClosed_le continuous_const continuous_id).inter
    (isClosed_eq hgc continuous_const)
  have hZb : BddBelow Z := ⟨0, fun s hs => hs.1⟩
  have hs1 : sInf Z ∈ Z := hZc.csInf_mem hzero hZb
  set s1 := sInf Z with hs1d
  have hs1pos : 0 < s1 := by
    rcases hs1.1.lt_or_eq with h' | h'
    · exact h'
    · exact absurd hs1.2 (by rw [← h']; exact hg0.ne')
  have hpos : ∀ s, 0 ≤ s → s < s1 → γ0.center + s • e ∈ ballsSet (F : Set (Label d)) := by
    intro s hs0 hss
    have hne : g s ≠ 0 := fun h0 => (csInf_le hZb ⟨hs0, h0⟩).not_gt hss
    obtain ⟨γ, hγ, hγne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact mem_biUnion (x := γ) (Finset.mem_coe.2 hγ)
      (actBump_support_subset_eBall (hF γ hγ) hγne)
  have hderiv : ∀ s, HasDerivAt g (fderiv ℝ h (γ0.center + s • e) e) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => γ0.center + t • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add γ0.center
    exact (((actPotential_contDiff F).differentiable (by simp)).differentiableAt.hasFDerivAt
      ).comp_hasDerivAt s h1
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun s => fderiv ℝ h (γ0.center + s • e) e) hs1pos hgc.continuousOn
    (fun s _ => hderiv s)
  have hneg : fderiv ℝ h (γ0.center + s • e) e < 0 := by
    rw [hslope, hs1.2, sub_zero]
    exact div_neg_of_neg_of_pos (by linarith only [hg0]) hs1pos
  refine ⟨γ0.center + s • e, ?_, fun h0 => ?_⟩
  · have hpc : IsPreconnected ((fun t : ℝ => γ0.center + t • e) '' Icc 0 s) :=
      isPreconnected_Icc.image _
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    refine hpc.subset_connectedComponentIn ⟨0, left_mem_Icc.2 hs.1.le, by simp⟩ ?_
      ⟨s, right_mem_Icc.2 hs.1.le, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hpos t ht.1 (ht.2.trans_lt hs.2)
  · have h1 := congrFun h0 i1
    simp only [actCurl, hi.symm, ↓reduceIte, zero_sub, Pi.zero_apply, neg_eq_zero] at h1
    exact hneg.ne h1

end IsotropicDrift.Proofs.UpdateMeasPatch

end
