/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.ClassicalGradient
public import PDEFoundation.Sobolev.H1.Algebra
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.Extension.LocalLipschitz

/-!
# Elementary tools for the initial competitor

Bounded Lipschitz functions on a set (closed under sums and products) and the `H¹` functions
they define on bounded open sets; the Euclidean norm of a vector average; the linear ramp.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal NNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

/-- A function which is bounded and Lipschitz on `s`. -/
structure CmpBLip (s : Set (Vec d)) (f : Vec d → ℝ) : Prop where
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, |f x| ≤ M
  lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * ‖x - y‖

namespace CmpBLip

variable {s : Set (Vec d)} {f g : Vec d → ℝ}

theorem const (s : Set (Vec d)) (c : ℝ) : CmpBLip s fun _ => c :=
  ⟨⟨|c|, abs_nonneg _, fun _ _ => le_rfl⟩, ⟨0, le_rfl, fun _ _ _ _ => by
    rw [sub_self, abs_zero, zero_mul]⟩⟩

theorem add (hf : CmpBLip s f) (hg : CmpBLip s g) : CmpBLip s fun x => f x + g x := by
  obtain ⟨M, hM, hfM⟩ := hf.bound
  obtain ⟨K, hK, hfK⟩ := hf.lip
  obtain ⟨M', hM', hgM⟩ := hg.bound
  obtain ⟨K', hK', hgK⟩ := hg.lip
  refine ⟨⟨M + M', add_nonneg hM hM', fun x hx => ?_⟩,
    ⟨K + K', add_nonneg hK hK', fun x hx y hy => ?_⟩⟩
  · exact (abs_add_le _ _).trans (add_le_add (hfM x hx) (hgM x hx))
  · rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hfK x hx y hy) (hgK x hx y hy))

theorem mul (hf : CmpBLip s f) (hg : CmpBLip s g) : CmpBLip s fun x => f x * g x := by
  obtain ⟨M, hM, hfM⟩ := hf.bound
  obtain ⟨K, hK, hfK⟩ := hf.lip
  obtain ⟨M', hM', hgM⟩ := hg.bound
  obtain ⟨K', hK', hgK⟩ := hg.lip
  refine ⟨⟨M * M', mul_nonneg hM hM', fun x hx => ?_⟩,
    ⟨M * K' + M' * K, by positivity, fun x hx y hy => ?_⟩⟩
  · rw [abs_mul]
    exact mul_le_mul (hfM x hx) (hgM x hx) (abs_nonneg _) hM
  · have h : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [h, add_mul, mul_assoc M, mul_assoc M']
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hfM x hx) (hgK x hx y hy) (abs_nonneg _) hM
    · rw [abs_mul]
      exact mul_le_mul (hgM y hy) (hfK x hx y hy) (abs_nonneg _) hM'

theorem sub (hf : CmpBLip s f) (hg : CmpBLip s g) : CmpBLip s fun x => f x - g x := by
  have h := hf.add ((const s (-1)).mul hg)
  have he : (fun x => f x - g x) = fun x => f x + -1 * g x := by
    funext x
    ring
  rwa [he]

theorem sum {ι : Type*} (t : Finset ι) {F : ι → Vec d → ℝ} (h : ∀ i ∈ t, CmpBLip s (F i)) :
    CmpBLip s fun x => ∑ i ∈ t, F i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const s 0
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mono {t : Set (Vec d)} (hf : CmpBLip s f) (h : t ⊆ s) : CmpBLip t f := by
  obtain ⟨M, hM, hfM⟩ := hf.bound
  obtain ⟨K, hK, hfK⟩ := hf.lip
  exact ⟨⟨M, hM, fun x hx => hfM x (h hx)⟩,
    ⟨K, hK, fun x hx y hy => hfK x (h hx) y (h hy)⟩⟩

end CmpBLip

/-- A bounded Euclidean-Lipschitz function is bounded Lipschitz. -/
theorem cmpBLip_of_eucLip {L M : ℝ} {f : Vec d → ℝ} (hf : EucLip L f) (hL : 0 ≤ L)
    (hM : ∀ x, |f x| ≤ M) (s : Set (Vec d)) : CmpBLip s f := by
  refine ⟨⟨M, (abs_nonneg _).trans (hM 0), fun x _ => hM x⟩,
    ⟨L * Real.sqrt d, by positivity, fun x _ y _ => ?_⟩⟩
  refine (hf x y).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (vecEuclideanNorm_le_sqrt_natCast_mul_norm _) hL

/-- Coordinates are bounded Lipschitz on bounded sets. -/
theorem cmpBLip_coord {s : Set (Vec d)} (hs : Bornology.IsBounded s) (j : Fin d) :
    CmpBLip s fun x => x j := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hs
  refine ⟨⟨max M 0, le_max_right _ _, fun x hx => ?_⟩,
    ⟨1, zero_le_one, fun x _ y _ => ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x j).trans ((hM x hx).trans (le_max_left _ _))
  · rw [one_mul, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (x - y) j

/-- `y ↦ q · (y - c)` is bounded Lipschitz on bounded sets. -/
theorem cmpBLip_dot {s : Set (Vec d)} (hs : Bornology.IsBounded s) (q c : Vec d) :
    CmpBLip s fun y => vecDot q (y - c) := by
  unfold vecDot
  exact CmpBLip.sum _ fun j _ =>
    (CmpBLip.const s (q j)).mul ((cmpBLip_coord hs j).sub (CmpBLip.const s (c j)))

/-- On the whole space a bounded Lipschitz function is Euclidean-Lipschitz. -/
theorem CmpBLip.exists_eucLip {f : Vec d → ℝ} (hf : CmpBLip univ f) :
    ∃ L : ℝ, 0 ≤ L ∧ EucLip L f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  obtain ⟨M, -, hfM⟩ := hf.bound
  obtain ⟨K, hK, hfK⟩ := hf.lip
  exact ⟨K, hK, EucLip.of_norm hK fun x y => hfK x (mem_univ _) y (mem_univ _), M,
    fun x => hfM x (mem_univ _)⟩

/-- The `H¹` function of a bounded Lipschitz function on a bounded open set, with its classical
gradient. -/
noncomputable def cmpH1 {s : Set (Vec d)} (hs : IsOpen s) (hb : Bornology.IsBounded s)
    {f : Vec d → ℝ} (hf : CmpBLip s f) : H1Function s := by
  have hfin : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hK : LipschitzOnWith (Real.toNNReal hf.lip.choose) f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hf.lip.choose_spec.1]
    exact hf.lip.choose_spec.2 x hx y hy
  refine
    { toFun := f
      grad := classicalGradient f
      memL2 := ?_
      gradMemL2 := fun i => ?_
      hasWeakGradient := Foundations.Extension.hasWeakGradientOn_of_lipschitzOnWith hs hK }
  · refine MemLp.of_bound (hK.continuousOn.aestronglyMeasurable hs.measurableSet)
      hf.bound.choose ?_
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact hf.bound.choose_spec.2 x hx
  · refine MemLp.of_bound (measurable_fderiv_apply_const ℝ f (basisVec i)).aestronglyMeasurable
      (Real.toNNReal hf.lip.choose * ‖(basisVec i : Vec d)‖) ?_
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact norm_fderiv_le_of_lipschitzOn ℝ (hs.mem_nhds hx) hK

@[simp] theorem cmpH1_toFun {s : Set (Vec d)} (hs : IsOpen s) (hb : Bornology.IsBounded s)
    {f : Vec d → ℝ} (hf : CmpBLip s f) : (cmpH1 hs hb hf).toFun = f := by
  unfold cmpH1
  rfl

@[simp] theorem cmpH1_grad {s : Set (Vec d)} (hs : IsOpen s) (hb : Bornology.IsBounded s)
    {f : Vec d → ℝ} (hf : CmpBLip s f) : (cmpH1 hs hb hf).grad = classicalGradient f := by
  unfold cmpH1
  rfl

/-- Values of a finite sum of `H¹` functions. -/
theorem cmp_H1_sum_toFun {ι : Type*} {s : Set (Vec d)} (t : Finset ι) (f : ι → H1Function s)
    (x : Vec d) : (∑ i ∈ t, f i).toFun x = ∑ i ∈ t, (f i).toFun x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun H1Function.zero_toFun x
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, H1Function.add_toFun, ih]

/-- Gradients of a finite sum of `H¹` functions. -/
theorem cmp_H1_sum_grad {ι : Type*} {s : Set (Vec d)} (t : Finset ι) (f : ι → H1Function s)
    (x : Vec d) : (∑ i ∈ t, f i).grad x = ∑ i ∈ t, (f i).grad x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun H1Function.zero_grad x
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, H1Function.add_grad, ih]

/-- `|v| ≤ M` follows from `v · v ≤ M |v|`. -/
private theorem cmp_norm_le_of_dot {v : Vec d} {M : ℝ} (hM : 0 ≤ M)
    (h : vecDot v v ≤ M * vecEuclideanNorm v) : vecEuclideanNorm v ≤ M := by
  have h2 : vecEuclideanNorm v * vecEuclideanNorm v ≤ M * vecEuclideanNorm v := by
    rw [← sq, vecEuclideanNorm_sq]
    exact h
  rcases (vecEuclideanNorm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]
    exact hM
  · exact le_of_mul_le_mul_right h2 h0

/-- The average of a vector field stays in every Euclidean ball containing its values. -/
theorem cmp_norm_average_sub_le {s : Set (Vec d)} (h0 : volume s ≠ 0)
    (ht : volume s ≠ ⊤) {F : Vec d → Vec d} (hF : IntegrableOn F s) {a : Vec d} {M : ℝ}
    (hM : ∀ y ∈ s, vecEuclideanNorm (F y - a) ≤ M) :
    vecEuclideanNorm ((⨍ y in s, F y) - a) ≤ M := by
  have hfin : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr ht
  have hne : NeZero (volume.restrict s) := ⟨by simpa [Measure.restrict_eq_zero] using h0⟩
  obtain ⟨y0, hy0⟩ := nonempty_of_measure_ne_zero h0
  have hM0 : 0 ≤ M := (vecEuclideanNorm_nonneg _).trans (hM y0 hy0)
  set v := (⨍ y in s, F y) - a with hv
  refine cmp_norm_le_of_dot hM0 ?_
  let L : Vec d →L[ℝ] ℝ := ∑ i, v i • ContinuousLinearMap.proj (R := ℝ) i
  have hL (w : Vec d) : L w = vecDot v w := by simp [L, vecDot]
  have hint : IntegrableOn (fun y => F y - a) s := hF.sub (integrableOn_const ht)
  have havg : (⨍ y in s, (F y - a)) = v := by
    have hr : (volume.real s) ≠ 0 := (ENNReal.toReal_pos h0 ht).ne'
    rw [hv, setAverage_eq, setAverage_eq, integral_sub hF (integrableOn_const ht),
      setIntegral_const, smul_sub, inv_smul_smul₀ hr]
  have h1 : L v = ⨍ y in s, L (F y - a) := by
    conv_lhs => rw [← havg]
    rw [setAverage_eq, setAverage_eq, map_smul, L.integral_comp_comm hint]
  rw [← hL, h1, setAverage_eq]
  have h2 : ‖∫ y in s, L (F y - a)‖ ≤ M * vecEuclideanNorm v * volume.real s := by
    refine norm_setIntegral_le_of_norm_le_const ht.lt_top fun y hy => ?_
    rw [Real.norm_eq_abs, hL, mul_comm M]
    exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hM y hy) (vecEuclideanNorm_nonneg _))
  have hr : 0 < volume.real s := ENNReal.toReal_pos h0 ht
  rw [smul_eq_mul, inv_mul_le_iff₀ hr, mul_comm (volume.real s)]
  exact (le_abs_self _).trans h2

/-- The ramp of the construction: values in `[0,1]`. -/
theorem cmp_ramp_mem (a b t : ℝ) : ramp a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cmp_ramp_eq_one {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : ramp a b t = 1 := by
  have h : 1 ≤ (b - t) / (b - a) := by
    rw [le_div_iff₀ (sub_pos.mpr hab), one_mul]
    linarith only [ht]
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

theorem cmp_ramp_eq_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : ramp a b t = 0 := by
  have h : (b - t) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [ht]) (sub_pos.mpr hab).le
  rw [ramp, min_eq_right (h.trans zero_le_one), max_eq_left h]

theorem cmp_abs_ramp_sub_le {a b : ℝ} (hab : a < b) (s t : ℝ) :
    |ramp a b s - ramp a b t| ≤ (b - a)⁻¹ * |s - t| := by
  have h1 : |ramp a b s - ramp a b t| ≤ |(b - s) / (b - a) - (b - t) / (b - a)| := by
    unfold ramp
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self, abs_zero]
      exact abs_nonneg _
    · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl)
      rw [sub_self, abs_zero]
      exact abs_nonneg _
  refine h1.trans_eq ?_
  rw [div_sub_div_same, abs_div, abs_of_pos (sub_pos.mpr hab), div_eq_inv_mul,
    abs_sub_comm s t]
  congr 2
  ring

end IsotropicDrift.UpdateCompetitor
