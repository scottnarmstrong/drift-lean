/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Proofs.Moments3.WeakEquation
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.UnitB.HarnackGeom
import IsotropicDrift.Foundations.LABlocks.OpNorm

/-!
# The data of the ratio estimate (Section 14)

The facts "its hypotheses hold" of the application of `t.harnack` to `v = ρ_b/ρ_h`: the base-scale
conditions, the radius bound for the labels of `ℋ_h`, `ε_h L_h ≤ T₀^{-3/2}`, the coefficient
`a_h = ρ_h a - h_h` (its quadratic form, the exterior bounds `|a_h| ≤ 2`, `s_{a_h} ≥ 1/2`, and
boundedness on balls), and the drift `D = e_h + ρ_h (b_b - b_h)` (membership in `L^{2d}` and the
norm bound).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The contrast allowance is at most `1/2`. -/
theorem momRatio_cEff_threshold :
    ForHierarchyScales d fun K _ _ => K.cEff ≤ 1 / 2 := by
  refine eventuallyDim_mono (fun K E h α _ _ => ?_)
    (eventuallyDim_of_cEff_cShell (d := d) (c := 1 / 2) (s := 0) (by norm_num))
  exact Eventually.of_forall fun m => Eventually.of_forall fun η S _ => h.1

/-- `r_i^{2.25τ} ≥ 10⁵` at a large base exponent. -/
theorem momRatio_label_threshold :
    ForHierarchyScales d fun K α S => ∀ i, (10 : ℝ) ^ 5 ≤ S.r i ^ (2.25 * K.tau α) := by
  refine forHierarchyScales_of_threshold 0 fun K _ α hα _ => ?_
  exact hierarchy_scale_threshold (K := K) hα (10 ^ 5) (by norm_num) (2.25 * K.tau α)
    (mul_pos (by norm_num) (mom_tau_pos K hα))

/-- The labels of an admissible hierarchy at stage `h` have radius at most `s/10³` for
`s ≥ r_h/100`. -/
theorem momRatio_label_radius {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} (hS : ∀ i, (10 : ℝ) ^ 5 ≤ S.r i ^ (2.25 * K.tau α))
    {h : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S h H) {s : ℝ}
    (hs : S.r h / 100 ≤ s) {β : Label d} (hβ : β ∈ H) : β.radius ≤ s / 10 ^ 3 := by
  have hrad := (hH.1.1 β hβ).1
  have hgen := (hH.1.1 β hβ).2.2
  have hup := (hH.2.2.1 β hβ).2
  have hc : (1 : ℝ) ≤ cRad d := by
    have : (0 : ℝ) ≤ 12 ^ d := by positivity
    unfold cRad
    linarith only [this]
  have hr := hierarchy_radius_pos S (β.generation - 1)
  have hpow : S.r (β.generation - 1) ^ (-(2.25 * K.tau α)) ≤ ((10 : ℝ) ^ 5)⁻¹ := by
    rw [Real.rpow_neg hr.le]
    exact inv_anti₀ (by norm_num) (hS _)
  have h1 : β.radius ≤ ((10 : ℝ) ^ 5)⁻¹ * S.r h := by
    refine (le_mul_of_one_le_left hrad.le hc).trans (hup.trans ?_)
    exact mul_le_mul hpow (hierarchy_radius_mono S hgen) (hierarchy_radius_pos S _).le
      (by norm_num)
  linarith only [h1, hs]

/-- `ε_h L_h ≤ r_h^{-3δ₁/2}` (Section 14, `CL_hε_h ≤ CT₀^{-3/2}`). -/
theorem momRatio_eps_mul_ratio_le {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (hd : 0 < d) (h : ℕ) :
    S.eps h * S.bigL h ≤ (S.r h ^ (K.delta1 α * (3 / 2)))⁻¹ := by
  have hα := S.one_lt_alpha
  have ht := mom_tau_pos K hα
  have hr := hierarchy_radius_pos S h
  have hr1 := hierarchy_radius_one_le S h
  have hδ : K.delta1 α * (3 / 2) ≤ K.tau α / 2 := by
    have h1 : K.delta1 α ≤ K.tau α / 3 := by
      refine div_le_div_of_nonneg_left ht.le (by norm_num) ?_
      have : 1 ≤ nSub d := by unfold nSub; omega
      have : (1 : ℝ) ≤ nSub d := by exact_mod_cast this
      linarith only [this]
    linarith only [h1]
  have heps : 0 ≤ S.eps h := div_nonneg (Real.rpow_nonneg hr.le _) (by norm_num)
  calc S.eps h * S.bigL h ≤ S.eps h * (3 * S.r h ^ (K.tau α / 2)) :=
        mul_le_mul_of_nonneg_left (mom_ratio_upper S hα h) heps
    _ = 3 / 10 ^ 4 * (S.r h ^ (-K.tau α) * S.r h ^ (K.tau α / 2)) := by
        unfold ScaleParameters.eps
        ring
    _ = 3 / 10 ^ 4 * S.r h ^ (-(K.tau α / 2)) := by
        rw [← Real.rpow_add hr]
        ring_nf
    _ ≤ 1 * S.r h ^ (-(K.tau α / 2)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hr.le _)
    _ ≤ (S.r h ^ (K.delta1 α * (3 / 2)))⁻¹ := by
        rw [one_mul, ← Real.rpow_neg hr.le]
        exact Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg hδ)

/-- A skew matrix has vanishing quadratic form. -/
theorem momRatio_skew_form {h : Mat d} (hh : h.transpose = -h) (ξ : Vec d) :
    vecDot ξ (matVecMul h ξ) = 0 := by
  have e : vecDot ξ (matVecMul h ξ) = -vecDot ξ (matVecMul h ξ) := by
    change dotProduct ξ (h.mulVec ξ) = -dotProduct ξ (h.mulVec ξ)
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hh,
      Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith only [e]

theorem momRatio_matVecMul_gauged (a : Vec d → Mat d) (ρ : Vec d → ℝ)
    (h : Vec d → Mat d) (x ξ : Vec d) :
    matVecMul (gaugedCoeff a ρ h x) ξ = ρ x • matVecMul (a x) ξ - matVecMul (h x) ξ := by
  change (ρ x • a x - h x).mulVec ξ = ρ x • (a x).mulVec ξ - (h x).mulVec ξ
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- `ρ ξ·aξ` is the quadratic form of `a_{ρ,h} = ρ a - h`. -/
theorem momRatio_gauged_form (a : Vec d → Mat d) (ρ : Vec d → ℝ)
    {h : Vec d → Mat d} {x : Vec d} (hh : (h x).transpose = -h x) (ξ : Vec d) :
    vecDot ξ (matVecMul (gaugedCoeff a ρ h x) ξ) =
      ρ x * vecDot ξ (matVecMul (a x) ξ) := by
  have h0 := momRatio_skew_form hh ξ
  rw [momRatio_matVecMul_gauged]
  change dotProduct ξ (ρ x • matVecMul (a x) ξ - matVecMul (h x) ξ) =
    ρ x * dotProduct ξ (matVecMul (a x) ξ)
  change dotProduct ξ (matVecMul (h x) ξ) = 0 at h0
  rw [dotProduct_sub, dotProduct_smul, h0, sub_zero, smul_eq_mul]

/-- **The exterior bounds of `a_h`** (Section 14, from (H3) and (A2)): `|a_h| ≤ 2` and
`s_{a_h} ≥ 1/2`. -/
theorem momRatio_exterior_bounds (hd : 0 < d) {a : Vec d → Mat d} {ρ : Vec d → ℝ}
    {h : Vec d → Mat d} {x : Vec d} {c : ℝ} (hc : c ≤ 1 / 2) (hρ : 0 ≤ ρ x)
    (hh : (h x).transpose = -h x)
    (ha : ∀ ξ : Vec d, vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
      vecEuclideanNorm (matVecMul (a x) ξ) ≤ 3 / 2 * vecEuclideanNorm ξ)
    (hcon : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul (h x) ξ) ≤
      (c / 2 - |ρ x - 1|) * vecEuclideanNorm ξ) :
    (∀ ξ : Vec d, vecEuclideanNorm (matVecMul (gaugedCoeff a ρ h x) ξ) ≤
        2 * vecEuclideanNorm ξ) ∧
      ∀ ξ : Vec d, 1 / 2 * vecNormSq ξ ≤
        vecDot ξ (matVecMul (gaugedCoeff a ρ h x) ξ) := by
  have ht : |ρ x - 1| ≤ c / 2 := by
    have h1 := hcon (basisVec ⟨0, hd⟩)
    rw [vecEuclideanNorm_basisVec, mul_one] at h1
    linarith only [(vecEuclideanNorm_nonneg _).trans h1]
  have hup := le_abs_self (ρ x - 1)
  have hlo := neg_le_abs (ρ x - 1)
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩
  · rw [momRatio_matVecMul_gauged, sub_eq_add_neg]
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    have h1 : vecEuclideanNorm (ρ x • matVecMul (a x) ξ) ≤
        ρ x * (3 / 2 * vecEuclideanNorm ξ) := by
      rw [vecEuclideanNorm_smul, abs_of_nonneg hρ]
      exact mul_le_mul_of_nonneg_left (ha ξ).2 hρ
    have h2 : vecEuclideanNorm (-matVecMul (h x) ξ) ≤
        (c / 2 - |ρ x - 1|) * vecEuclideanNorm ξ := by
      rw [← neg_one_smul ℝ, vecEuclideanNorm_smul, abs_neg, abs_one, one_mul]
      exact hcon ξ
    refine (add_le_add h1 h2).trans ?_
    have h3 : ρ x * (3 / 2) + (c / 2 - |ρ x - 1|) ≤ 2 := by
      linarith only [hup, ht, hc, abs_nonneg (ρ x - 1)]
    have h4 := mul_le_mul_of_nonneg_right h3 (vecEuclideanNorm_nonneg ξ)
    linarith only [h4]
  · rw [momRatio_gauged_form a ρ hh]
    have h1 : (1 / 2 : ℝ) ≤ ρ x := by linarith only [hlo, ht, hc]
    exact mul_le_mul h1 (ha ξ).1 (vecNormSq_nonneg ξ) hρ

/-- A continuous matrix field has bounded operator norm on a compact set. -/
theorem momRatio_bounded_matrix {h : Vec d → Mat d} (hh : Continuous h)
    {T : Set (Vec d)} (hT : IsCompact T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ T, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (h x) ξ) ≤ M * vecEuclideanNorm ξ := by
  have hc : Continuous fun x => ∑ i, ∑ j, |h x i j| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hh.matrix_elem i j).abs
  obtain ⟨V, hV⟩ := hT.bddAbove_image hc.continuousOn
  refine ⟨d * max V 0, mul_nonneg (Nat.cast_nonneg d) (le_max_right _ _), fun x hx => ?_⟩
  have hentry : ∀ i j, |h x i j| ≤ max V 0 := fun i j => by
    refine le_trans ?_ (le_trans (hV (mem_image_of_mem _ hx)) (le_max_left _ _))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => ∑ j, |h x i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => |h x i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  have hop := Foundations.opNormLE_of_abs_apply_le hentry
  rw [Fintype.card_fin, ← Foundations.matOpNormLE_iff] at hop
  exact hop

/-- `D = e_h + ρ_h (b_b - b_h)` lies in `L^{2d}(B_t(x₀))` componentwise, and so does `e_h`. -/
theorem momRatio_drift_memLp {a : Vec d → Mat d} {bh : Vec d → Vec d}
    {F : FieldPair d} {x₀ : Vec d} {t : ℝ} (ht : 0 < t)
    (ha : AEStronglyMeasurable a (volume.restrict (eBall x₀ t)))
    (hab : ∀ᵐ x ∂volume.restrict (eBall x₀ t), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x) ξ) ≤ 3 / 2 * vecEuclideanNorm ξ)
    (hbh : ∀ i, MemLp (fun x => bh x i) (2 * d : ℕ) (volume.restrict (eBall x₀ t)))
    (hρ : IsW1pLocWithGrad (2 * d : ℕ) F.rho F.drho)
    (hh : ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => F.h x i j) (F.dh i j))
    (hcont : Continuous F.rho) :
    (∀ i, MemLp (fun x => gaugedDrift a bh F.rho F.drho F.dh x i) (2 * d : ℕ)
      (volume.restrict (eBall x₀ t))) ∧
    MemLp F.rho ∞ (volume.restrict (eBall x₀ t)) := by
  have hUo : IsOpen (eBall x₀ t) := by
    rw [← harnack_euclideanBall_eq_eBall ht]
    exact isOpen_euclideanBall _ _
  have hsub : eBall x₀ t ⊆ euclideanClosedBall x₀ t := by
    rw [← harnack_euclideanBall_eq_eBall ht]
    exact euclideanBall_subset_euclideanClosedBall _ _
  have hK := isCompact_euclideanClosedBall x₀ ht.le
  obtain ⟨V, hV⟩ := hK.bddAbove_image hcont.norm.continuousOn
  have hρtop : MemLp F.rho ∞ (volume.restrict (eBall x₀ t)) :=
    memLp_top_of_bound hcont.aestronglyMeasurable V
      ((ae_restrict_mem hUo.measurableSet).mono fun x hx =>
        hV (mem_image_of_mem _ (hsub hx)))
  have hloc {f : Vec d → ℝ} (hf : MemLp f (2 * d : ℕ)
      (volume.restrict (euclideanClosedBall x₀ t))) :
      MemLp f (2 * d : ℕ) (volume.restrict (eBall x₀ t)) :=
    hf.mono_measure (Measure.restrict_mono_set volume hsub)
  have haent (i j : Fin d) : MemLp (fun x => a x i j) ∞ (volume.restrict (eBall x₀ t)) := by
    refine memLp_top_of_bound ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable ha)
      (3 / 2) (hab.mono fun x hx => ?_)
    have h1 := hx (basisVec j)
    rw [vecEuclideanNorm_basisVec, mul_one] at h1
    have h2 : matVecMul (a x) (basisVec j) i = a x i j := by
      change Matrix.mulVec (a x) (Pi.single j 1) i = a x i j
      rw [Matrix.mulVec_single_one]
      rfl
    rw [Real.norm_eq_abs, ← h2]
    exact (abs_apply_le_vecEuclideanNorm _ i).trans h1
  refine ⟨fun i => ?_, hρtop⟩
  have h1 : MemLp (fun x => ∑ j, a x j i * F.drho x j) (2 * d : ℕ)
      (volume.restrict (eBall x₀ t)) :=
    memLp_finsetSum _ fun j _ =>
      ((hloc (hρ.2.2 _ hK j)).fun_mul (r := ((2 * d : ℕ) : ℝ≥0∞)) (haent j i)).ae_eq
        (Eventually.of_forall fun x => mul_comm (F.drho x j) (a x j i))
  have h2 : MemLp (fun x => F.rho x * bh x i) (2 * d : ℕ) (volume.restrict (eBall x₀ t)) :=
    ((hbh i).fun_mul (r := ((2 * d : ℕ) : ℝ≥0∞)) hρtop).ae_eq
      (Eventually.of_forall fun x => mul_comm (bh x i) (F.rho x))
  have h3 : MemLp (fun x => ∑ j, F.dh j i x j) (2 * d : ℕ) (volume.restrict (eBall x₀ t)) :=
    memLp_finsetSum _ fun j _ => hloc ((hh j i).2.2 _ hK j)
  exact (h1.add h2).sub h3

theorem momRatio_memLp_norm {U : Set (Vec d)} {p : ℝ≥0∞} {f : Vec d → Vec d}
    (hf : ∀ i, MemLp (fun x => f x i) p (volume.restrict U)) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (f x)) (volume.restrict U) :=
  continuous_vecEuclideanNorm.comp_aestronglyMeasurable
    (AEMeasurable.of_eval fun i => (hf i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable

/-- A normalized norm of a vector field with `L^p` components is finite. -/
theorem momRatio_avgLpNorm_ne_top {U : Set (Vec d)} (hU : volume U ≠ 0) {p : ℝ≥0∞}
    {f : Vec d → Vec d}
    (hf : ∀ i, MemLp (fun x => f x i) p (volume.restrict U)) :
    avgLpNorm p U (fun x => vecEuclideanNorm (f x)) ≠ ∞ := by
  have hsum : MemLp (fun x => ∑ i, ‖f x i‖) p (volume.restrict U) :=
    memLp_finsetSum _ fun i _ => (hf i).norm
  have hn : MemLp (fun x => vecEuclideanNorm (f x)) p (volume.restrict U) := by
    refine hsum.mono (momRatio_memLp_norm hf) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    have h0 : 0 ≤ ∑ i, ‖f x i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    refine (sq_le_sq₀ (vecEuclideanNorm_nonneg _) h0).mp ?_
    rw [vecEuclideanNorm_sq]
    refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i => ‖f x i‖) fun i _ => norm_nonneg _)
    unfold vecNormSq vecDot
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, pow_two]
  exact (hn.smul_measure (ENNReal.inv_ne_top.mpr hU)).eLpNorm_lt_top.ne

/-- `‖D‖ ≤ ‖e_h‖ + T ‖b_b - b_h‖` where `0 ≤ ρ_h ≤ T`. -/
theorem momRatio_norm_drift_le {U : Set (Vec d)} (hUm : MeasurableSet U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {a : Vec d → Mat d} {bb bh : Vec d → Vec d} {F : FieldPair d}
    {T : ℝ} (hρ : ∀ x ∈ U, 0 ≤ F.rho x ∧ F.rho x ≤ T) (hT : 0 ≤ T)
    (hD : ∀ i, MemLp (fun x => momRatioDrift a bb bh F x i) p (volume.restrict U))
    (he : ∀ i, MemLp (fun x => gaugedDrift a bh F.rho F.drho F.dh x i) p (volume.restrict U))
    (hΔ : ∀ i, MemLp (fun x => (bb x - bh x) i) p (volume.restrict U)) :
    avgLpNorm p U (fun x => vecEuclideanNorm (momRatioDrift a bb bh F x)) ≤
      avgLpNorm p U (fun x => vecEuclideanNorm (gaugedDrift a bh F.rho F.drho F.dh x)) +
        ENNReal.ofReal T * avgLpNorm p U (fun x => vecEuclideanNorm (bb x - bh x)) := by
  have hDm := (momRatio_memLp_norm hD).smul_measure (volume U)⁻¹
  have hem := (momRatio_memLp_norm he).smul_measure (volume U)⁻¹
  have hΔm := (momRatio_memLp_norm hΔ).smul_measure (volume U)⁻¹
  unfold avgLpNorm
  have h1 : eLpNorm (fun x => vecEuclideanNorm (momRatioDrift a bb bh F x)) p
        ((volume U)⁻¹ • volume.restrict U) ≤
      eLpNorm ((fun x => vecEuclideanNorm (gaugedDrift a bh F.rho F.drho F.dh x)) +
        T • fun x => vecEuclideanNorm (bb x - bh x)) p
        ((volume U)⁻¹ • volume.restrict U) := by
    refine eLpNorm_mono_ae_real hDm ?_
    refine Measure.ae_smul_measure ((ae_restrict_mem hUm).mono fun x hx => ?_) _
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    change vecEuclideanNorm (gaugedDrift a bh F.rho F.drho F.dh x +
        F.rho x • (bb x - bh x)) ≤
      vecEuclideanNorm (gaugedDrift a bh F.rho F.drho F.dh x) +
        T * vecEuclideanNorm (bb x - bh x)
    refine (vecEuclideanNorm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [vecEuclideanNorm_smul, abs_of_nonneg (hρ x hx).1]
    exact mul_le_mul_of_nonneg_right (hρ x hx).2 (vecEuclideanNorm_nonneg _)
  refine h1.trans ((eLpNorm_add_le hp).trans (add_le_add le_rfl ?_))
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hT]

/-- The final arithmetic of (e.mom.ratio) (Section 14). -/
theorem momRatio_final_arith {CH A s N T E Q w Δ : ℝ} (hCH : 0 ≤ CH) (hA : 0 ≤ A)
    (hs : 0 ≤ s) (hN : 0 ≤ N) (hE : 1 ≤ E) (hw : w ≤ E) (hT : 0 ≤ T) (hTE : E * T ≤ Q)
    (hΔ : 0 ≤ Δ) (hsN : s * N ≤ A * E⁻¹ + T * (s * Δ)) :
    CH * (1 + s * N + w * (s * N)) ≤ CH * (2 + 2 * A) * (1 + Q * s * Δ) := by
  have hE0 : 0 < E := lt_of_lt_of_le one_pos hE
  have hsN0 : 0 ≤ s * N := mul_nonneg hs hN
  have h1 : s * N + w * (s * N) ≤ 2 * (E * (s * N)) := by
    have h2 : s * N ≤ E * (s * N) := le_mul_of_one_le_left hsN0 hE
    have h3 := mul_le_mul_of_nonneg_right hw hsN0
    linarith only [h2, h3]
  have h4 : E * (s * N) ≤ A + Q * s * Δ := by
    refine (mul_le_mul_of_nonneg_left hsN hE0.le).trans ?_
    have h5 : E * (A * E⁻¹ + T * (s * Δ)) = A + E * T * (s * Δ) := by
      field_simp
    have h6 := mul_le_mul_of_nonneg_right hTE (mul_nonneg hs hΔ)
    linarith only [h5, h6]
  have hQ : 0 ≤ Q * s * Δ :=
    mul_nonneg (mul_nonneg ((mul_nonneg hE0.le hT).trans hTE) hs) hΔ
  have h9 : 1 + s * N + w * (s * N) ≤ (2 + 2 * A) * (1 + Q * s * Δ) := by
    have h10 : 0 ≤ A * (Q * s * Δ) := mul_nonneg hA hQ
    linarith only [h1, h4, h10, hQ, hA]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h9 hCH

end IsotropicDrift.Construction

end
