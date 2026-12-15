/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.LocalData
public import PDEFoundation.Sobolev.W1p.Basic
import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import PDEFoundation.Sobolev.Ch4.Local
import PDEFoundation.Sobolev.WeakDerivative.Linear
import PDEFoundation.Sobolev.WeakDerivative.Algebra

/-!
# Locally square-integrable weak gradients on `ℝ^d`

The calculus used for the residual identities of `p.update`, Step 1 (Section 11): sums,
locally finite sums, products with bounded cutoffs, and uniqueness of weak gradients.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- `u` and the components of `Du` are square integrable on compact sets and `Du` is a weak
gradient of `u` on `ℝ^d`. -/
@[expose] def UpdResH1 (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  MemLpLocOn univ 2 u ∧ (∀ i, MemLpLocOn univ 2 (fun x => Du x i)) ∧
    HasWeakGradientOn univ u Du

theorem updRes_memLpLocOn_of_memLp {p : ℝ≥0∞} {f : Vec d → ℝ} (hp : 2 ≤ p)
    (hf : MemLp f p volume) : MemLpLocOn univ 2 f := by
  intro K hK _
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact (hf.restrict K).mono_exponent hp

theorem updRes_locallyIntegrable_of_memLpLocOn {p : ℝ≥0∞} {f : Vec d → ℝ} (hp : 1 ≤ p)
    (hf : MemLpLocOn univ p f) : LocallyIntegrable f volume :=
  locallyIntegrableOn_univ.mp (hf.locallyIntegrableOn isOpen_univ hp)

namespace UpdResH1

variable {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d}

theorem locallyIntegrable (h : UpdResH1 u Du) : LocallyIntegrable u volume :=
  updRes_locallyIntegrable_of_memLpLocOn one_le_two h.1

theorem locallyIntegrable_grad (h : UpdResH1 u Du) (i : Fin d) :
    LocallyIntegrable (fun x => Du x i) volume :=
  updRes_locallyIntegrable_of_memLpLocOn one_le_two (h.2.1 i)

theorem weak (h : UpdResH1 u Du) : HasWeakGradientOn univ u Du := h.2.2

theorem zero : UpdResH1 (fun _ : Vec d => 0) (fun _ => 0) :=
  ⟨fun _ _ _ => MemLp.zero, fun _ _ _ _ => MemLp.zero, HasWeakGradientOn.zero⟩

theorem add (hu : UpdResH1 u Du) (hv : UpdResH1 v Dv) :
    UpdResH1 (fun x => u x + v x) (fun x => Du x + Dv x) := by
  refine ⟨fun K hK h => (hu.1 K hK h).add (hv.1 K hK h),
    fun i K hK h => (hu.2.1 i K hK h).add (hv.2.1 i K hK h), fun i => ?_⟩
  have hl {f : Vec d → ℝ} (hf : LocallyIntegrable f volume) :
      LocallyIntegrable f (volumeOn univ) := by
    rwa [volumeOn, Measure.restrict_univ]
  exact HasWeakPartialDerivOn.add (hu.weak i) (hv.weak i) (hl hu.locallyIntegrable)
    (hl hv.locallyIntegrable) (hl (hu.locallyIntegrable_grad i))
    (hl (hv.locallyIntegrable_grad i))

theorem const_mul (hu : UpdResH1 u Du) (c : ℝ) :
    UpdResH1 (fun x => c * u x) (fun x => c • Du x) :=
  ⟨fun K hK h => (hu.1 K hK h).const_mul c, fun i K hK h => (hu.2.1 i K hK h).const_mul c,
    fun i => (hu.weak i).smul c⟩

theorem sub (hu : UpdResH1 u Du) (hv : UpdResH1 v Dv) :
    UpdResH1 (fun x => u x - v x) (fun x => Du x - Dv x) := by
  simpa only [neg_one_mul, neg_one_smul, ← sub_eq_add_neg] using hu.add (hv.const_mul (-1))

theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ} {Df : ι → Vec d → Vec d}
    (h : ∀ i ∈ s, UpdResH1 (f i) (Df i)) :
    UpdResH1 (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, Df i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A sum which is locally finite up to null sets. -/
theorem finsum_mem {ι : Type*} {I : Set ι} {f : ι → Vec d → ℝ}
    {Df : ι → Vec d → Vec d} (h : ∀ i ∈ I, UpdResH1 (f i) (Df i))
    (hfin : ∀ K : Set (Vec d), IsCompact K → ∃ s : Finset ι, ↑s ⊆ I ∧
      ∀ᵐ x ∂volume, x ∈ K → ∀ i ∈ I, i ∉ s → f i x = 0 ∧ Df i x = 0) :
    UpdResH1 (fun x => ∑ᶠ i ∈ I, f i x) (fun x => ∑ᶠ i ∈ I, Df i x) := by
  have key : ∀ K : Set (Vec d), IsCompact K → ∃ s : Finset ι, ↑s ⊆ I ∧
      ∀ᵐ x ∂volume, x ∈ K → (∑ᶠ i ∈ I, f i x) = ∑ i ∈ s, f i x ∧
        (∑ᶠ i ∈ I, Df i x) = ∑ i ∈ s, Df i x := by
    intro K hK
    obtain ⟨s, hs, h0⟩ := hfin K hK
    refine ⟨s, hs, h0.mono fun x hx hxK => ⟨?_, ?_⟩⟩
    · refine finsum_mem_eq_sum_of_subset (fun i => f i x) ?_ hs
      rintro i ⟨hi, hne⟩
      by_contra hn
      exact hne (hx hxK i hi hn).1
    · refine finsum_mem_eq_sum_of_subset (fun i => Df i x) ?_ hs
      rintro i ⟨hi, hne⟩
      by_contra hn
      exact hne (hx hxK i hi hn).2
  have hsum (s : Finset ι) (hs : ↑s ⊆ I) := finset_sum s (fun i hi => h i (hs hi))
  refine ⟨fun K hK _ => ?_, fun j K hK _ => ?_, fun j φ hφ hc hsupp => ?_⟩
  · obtain ⟨s, hs, he⟩ := key K hK
    exact ((hsum s hs).1 K hK (subset_univ _)).ae_eq
      (((ae_restrict_iff' hK.measurableSet).mpr he).mono fun _ hx => hx.1.symm)
  · obtain ⟨s, hs, he⟩ := key K hK
    refine ((hsum s hs).2.1 j K hK (subset_univ _)).ae_eq
      (((ae_restrict_iff' hK.measurableSet).mpr he).mono fun x hx => ?_)
    change (∑ i ∈ s, Df i x) j = (∑ᶠ i ∈ I, Df i x) j
    rw [hx.2]
  · obtain ⟨s, hs, he⟩ := key (tsupport φ) hc.isCompact
    have h := (hsum s hs).weak j φ hφ hc hsupp
    simp only [Measure.restrict_univ] at h ⊢
    have h₁ : (∫ x, (∑ᶠ i ∈ I, f i x) * (fderiv ℝ φ x) (basisVec j)) =
        ∫ x, (∑ i ∈ s, f i x) * (fderiv ℝ φ x) (basisVec j) := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      by_cases hxφ : x ∈ tsupport φ
      · rw [(hx hxφ).1]
      · rw [fderiv_of_notMem_tsupport ℝ hxφ, zero_apply, mul_zero, mul_zero]
    have h₂ : (∫ x, (∑ᶠ i ∈ I, Df i x) j * φ x) = ∫ x, (∑ i ∈ s, Df i x) j * φ x := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      by_cases hxφ : x ∈ tsupport φ
      · rw [(hx hxφ).2]
      · rw [image_eq_zero_of_notMem_tsupport hxφ, mul_zero, mul_zero]
    rw [h₁, h₂]
    exact h

end UpdResH1

/-- Two locally integrable weak gradients of the same function agree a.e. -/
theorem updRes_grad_ae_eq {u : Vec d → ℝ} {Du Dv : Vec d → Vec d}
    (hu : HasWeakGradientOn univ u Du) (hv : HasWeakGradientOn univ u Dv)
    (hDu : ∀ i, LocallyIntegrable (fun x => Du x i) volume)
    (hDv : ∀ i, LocallyIntegrable (fun x => Dv x i) volume) : Du =ᵐ[volume] Dv := by
  have h (i : Fin d) : ∀ᵐ x ∂volume, Du x i = Dv x i := by
    have := HasWeakPartialDerivOn.ae_eq isOpen_univ
      (locallyIntegrableOn_univ.mpr (hDu i)) (locallyIntegrableOn_univ.mpr (hDv i)) (hu i) (hv i)
    rwa [volumeOn, Measure.restrict_univ] at this
  exact (ae_all_iff.mpr h).mono fun _ hx => funext hx

/-- The weak gradient of a function vanishing a.e. on an open set vanishes a.e. there. -/
theorem updRes_grad_ae_zero_on {U : Set (Vec d)} (hU : IsOpen U) {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (hu : HasWeakGradientOn univ u Du)
    (hDu : ∀ i, LocallyIntegrable (fun x => Du x i) volume)
    (h0 : ∀ᵐ x ∂volume, x ∈ U → u x = 0) : ∀ᵐ x ∂volume, x ∈ U → Du x = 0 := by
  have h (i : Fin d) : ∀ᵐ x ∂volume, x ∈ U → Du x i = 0 := by
    have hz : HasWeakGradientOn U u (fun _ => 0) :=
      SobolevAdapt.hasWeakGradientOn_congr_ae (U := U) HasWeakGradientOn.zero
        (((ae_restrict_iff' hU.measurableSet).mpr h0).mono fun _ hx => hx.symm)
        EventuallyEq.rfl
    have := HasWeakPartialDerivOn.ae_eq hU
      ((locallyIntegrableOn_univ.mpr (hDu i)).mono_set (subset_univ U))
      (locallyIntegrableOn_const (0 : ℝ))
      ((hu.restrict hU (subset_univ U)) i) (hz i)
    exact (ae_restrict_iff' hU.measurableSet).mp this
  filter_upwards [ae_all_iff.mpr h] with x hx hxU
  exact funext fun i => hx i hxU

/-- The weak gradient of a function which is constant on an open set vanishes a.e. there. -/
theorem updRes_grad_ae_zero_of_const_on {U : Set (Vec d)} (hU : IsOpen U) {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (hu : HasWeakGradientOn univ u Du)
    (hDu : ∀ i, LocallyIntegrable (fun x => Du x i) volume)
    {c : ℝ} (h0 : ∀ x ∈ U, u x = c) : ∀ᵐ x ∂volume, x ∈ U → Du x = 0 := by
  have h (i : Fin d) : ∀ᵐ x ∂volume, x ∈ U → Du x i = 0 := by
    have hc : HasWeakGradientOn U (fun _ : Vec d => c) (fun _ => 0) := by
      have h := HasWeakGradientOn.of_contDiff (U := U) (f := fun _ : Vec d => c) contDiff_const
      refine SobolevAdapt.hasWeakGradientOn_congr_ae h EventuallyEq.rfl
        (Eventually.of_forall fun x => ?_)
      funext j
      simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]
    have hz : HasWeakGradientOn U u (fun _ => 0) :=
      SobolevAdapt.hasWeakGradientOn_congr_ae hc
        (((ae_restrict_iff' hU.measurableSet).mpr
          (Eventually.of_forall h0)).mono fun _ hx => hx.symm) EventuallyEq.rfl
    have := HasWeakPartialDerivOn.ae_eq hU
      ((locallyIntegrableOn_univ.mpr (hDu i)).mono_set (subset_univ U))
      (locallyIntegrableOn_const (0 : ℝ))
      ((hu.restrict hU (subset_univ U)) i) (hz i)
    exact (ae_restrict_iff' hU.measurableSet).mp this
  filter_upwards [ae_all_iff.mpr h] with x hx hxU
  exact funext fun i => hx i hxU

/-- A function which is `W^{1,p}`, `p ≥ 2`, on every ball centred at the origin has a weak
gradient on `ℝ^d` with square-integrable components on compact sets. -/
theorem updRes_exists_h1_of_balls {p : ℝ≥0∞} (hp : 2 ≤ p) {u : Vec d → ℝ}
    (h : ∀ k : ℕ, MemW1p (euclideanBall (0 : Vec d) (k + 1)) p u) :
    ∃ Du : Vec d → Vec d, UpdResH1 u Du := by
  choose v hv using h
  let B (k : ℕ) := euclideanBall (0 : Vec d) (k + 1)
  have hBo (k : ℕ) : IsOpen (B k) := isOpen_euclideanBall _ _
  have hmem (k : ℕ) (x : Vec d) : x ∈ B k ↔ vecEuclideanNorm x < k + 1 := by
    have h := mem_euclideanBall_iff_vecEuclideanNorm_lt (d := d) (x₀ := 0) (x := x)
      (show (0 : ℝ) < k + 1 by positivity)
    rwa [sub_zero] at h
  have hmono {m k : ℕ} (hmk : m ≤ k) : B m ⊆ B k := fun x hx =>
    (hmem k x).mpr (((hmem m x).mp hx).trans_le (by
      have : (m : ℝ) ≤ k := by exact_mod_cast hmk
      linarith only [this]))
  have hfin (k : ℕ) : volume (B k) ≠ ⊤ := by
    refine ((measure_mono ?_).trans_lt
      (isCompact_closedBall (0 : Vec d) (k + 1)).measure_lt_top).ne
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_vecEuclideanNorm x).trans ((hmem k x).mp hx).le
  have hmemLp {k : ℕ} {f : Vec d → ℝ} (hf : MemLp f p (volumeOn (B k))) :
      MemLp f 2 (volumeOn (B k)) := by
    have : IsFiniteMeasure (volumeOn (B k)) := isFiniteMeasure_restrict.mpr (hfin k)
    exact hf.mono_exponent hp
  have hweak (k : ℕ) : HasWeakGradientOn (B k) u (v k).grad := by
    have := (v k).hasWeakGradient
    rwa [hv k] at this
  have hloc (k : ℕ) (i : Fin d) : LocallyIntegrableOn (fun x => (v k).grad x i) (B k) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hmemLp ((v k).gradMemLp i)).locallyIntegrable one_le_two)
  let N (x : Vec d) : ℕ := ⌊vecEuclideanNorm x⌋₊
  let G (x : Vec d) : Vec d := (v (N x)).grad x
  have hG (k : ℕ) : ∀ᵐ x ∂volume, x ∈ B k → G x = (v k).grad x := by
    have hm (m : ℕ) : ∀ᵐ x ∂volume, m ≤ k → x ∈ B m → (v m).grad x = (v k).grad x := by
      by_cases hmk : m ≤ k
      · have hi (i : Fin d) : ∀ᵐ x ∂volume, x ∈ B m → (v m).grad x i = (v k).grad x i :=
          (ae_restrict_iff' (hBo m).measurableSet).mp
            (HasWeakPartialDerivOn.ae_eq (hBo m) (hloc m i)
              ((hloc k i).mono_set (hmono hmk)) (hweak m i)
              (((hweak k).restrict (hBo m) (hmono hmk)) i))
        filter_upwards [ae_all_iff.mpr hi] with x hx _ hxm
        exact funext fun i => hx i hxm
      · exact Eventually.of_forall fun _ h => absurd h hmk
    filter_upwards [ae_all_iff.mpr hm] with x hx hxk
    have hlt := (hmem k x).mp hxk
    have hN : N x ≤ k := by
      refine Nat.le_of_lt_succ ((Nat.floor_lt (vecEuclideanNorm_nonneg x)).mpr ?_)
      rwa [Nat.cast_succ]
    exact hx (N x) hN ((hmem (N x) x).mpr (Nat.lt_floor_add_one _))
  have hcover (K : Set (Vec d)) (hK : IsCompact K) : ∃ k : ℕ, K ⊆ B k := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (continuous_vecEuclideanNorm (d := d)).continuousOn
    obtain ⟨k, hk⟩ := exists_nat_ge C
    refine ⟨k, fun x hx => (hmem k x).mpr ?_⟩
    have := hC x hx
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg x)] at this
    linarith only [this, hk]
  have hval : MemLpLocOn univ 2 u := by
    intro K hK _
    obtain ⟨k, hk⟩ := hcover K hK
    have h := (v k).memLp
    rw [hv k] at h
    exact (hmemLp h).mono_measure (Measure.restrict_mono_set _ hk)
  have hgrad (i : Fin d) : MemLpLocOn univ 2 (fun x => G x i) := by
    intro K hK _
    obtain ⟨k, hk⟩ := hcover K hK
    refine ((hmemLp ((v k).gradMemLp i)).mono_measure
      (Measure.restrict_mono_set _ hk)).ae_eq ?_
    refine (ae_restrict_iff' hK.measurableSet).mpr ((hG k).mono fun x hx hxK => ?_)
    exact (congrFun (hx (hk hxK)) i).symm
  refine ⟨G, hval, hgrad, ?_⟩
  refine Ch4Infra.hasWeakGradientOn_of_local_ball isOpen_univ
    ((updRes_locallyIntegrable_of_memLpLocOn one_le_two hval).locallyIntegrableOn _)
    (fun i => (updRes_locallyIntegrable_of_memLpLocOn one_le_two
      (hgrad i)).locallyIntegrableOn _) ?_
  intro x _
  obtain ⟨k, hk⟩ := hcover (Metric.closedBall x 1) (isCompact_closedBall x 1)
  have hsub : Metric.ball x 1 ⊆ B k := Metric.ball_subset_closedBall.trans hk
  refine ⟨1, one_pos, subset_univ _, ?_⟩
  refine SobolevAdapt.hasWeakGradientOn_congr_ae
    ((hweak k).restrict Metric.isOpen_ball hsub) EventuallyEq.rfl ?_
  refine (ae_restrict_iff' measurableSet_ball).mpr ((hG k).mono fun y hy hyb => ?_)
  rw [hy (hsub hyb)]

/-- The product rule for two locally square-integrable pairs. The gradient of the product is
locally integrable. -/
theorem UpdResH1.mul {a u : Vec d → ℝ} {Da Du : Vec d → Vec d} (ha : UpdResH1 a Da)
    (hu : UpdResH1 u Du) :
    HasWeakGradientOn univ (fun x => a x * u x) (fun x => a x • Du x + u x • Da x) ∧
      ∀ i, LocallyIntegrable (fun x => (a x • Du x + u x • Da x) i) volume := by
  have hprod {f g : Vec d → ℝ} (hf : MemLpLocOn univ 2 f) (hg : MemLpLocOn univ 2 g) :
      LocallyIntegrable (fun x => f x * g x) volume := by
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    exact memLp_one_iff_integrable.mp
      ((hf K hK (subset_univ _)).fun_mul (hg K hK (subset_univ _)))
  have hg (i : Fin d) : LocallyIntegrable (fun x => (a x • Du x + u x • Da x) i) volume :=
    (hprod ha.1 (hu.2.1 i)).add (hprod hu.1 (ha.2.1 i))
  refine ⟨?_, hg⟩
  refine Ch4Infra.hasWeakGradientOn_of_local_ball isOpen_univ
    ((hprod ha.1 hu.1).locallyIntegrableOn _) (fun i => (hg i).locallyIntegrableOn _) ?_
  intro x _
  refine ⟨1, one_pos, subset_univ _, ?_⟩
  have hres {f : Vec d → ℝ} (hf : MemLpLocOn univ 2 f) :
      MemLp f 2 (volumeOn (Metric.ball x 1)) :=
    (hf _ (isCompact_closedBall x 1) (subset_univ _)).mono_measure
      (Measure.restrict_mono_set _ Metric.ball_subset_closedBall)
  let A : H1Function (Metric.ball x 1) := ⟨a, Da, hres ha.1, fun i => hres (ha.2.1 i),
    ha.weak.restrict Metric.isOpen_ball (subset_univ _)⟩
  let U : H1Function (Metric.ball x 1) := ⟨u, Du, hres hu.1, fun i => hres (hu.2.1 i),
    hu.weak.restrict Metric.isOpen_ball (subset_univ _)⟩
  exact SobolevAdapt.hasWeakGradientOn_mul Metric.isOpen_ball A U

/-- The product of a bounded cutoff with bounded weak gradient, vanishing off a closed set
`C ⊆ U`, with a function which is `H¹` on the open set `U`. -/
theorem updRes_cutoff_mul {C U : Set (Vec d)} (hC : IsClosed C) (hU : IsOpen U)
    (hCU : C ⊆ U) {a : Vec d → ℝ} {Da : Vec d → Vec d}
    (ha : MemLp a ⊤ volume) (hDa : ∀ i, MemLp (fun x => Da x i) ⊤ volume)
    (hwa : HasWeakGradientOn univ a Da) (ha0 : ∀ x ∉ C, a x = 0)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : MemLp u 2 (volume.restrict U))
    (hDu : ∀ i, MemLp (fun x => Du x i) 2 (volume.restrict U))
    (hwu : HasWeakGradientOn U u Du) :
    (MemLp (fun x => a x * u x) 2 volume ∧
        ∀ i, MemLp (fun x => (a x • Du x + u x • Da x) i) 2 volume) ∧
      UpdResH1 (fun x => a x * u x) (fun x => a x • Du x + u x • Da x) := by
  have hDa0 : ∀ᵐ x ∂volume, x ∉ C → Da x = 0 :=
    updRes_grad_ae_zero_on hC.isOpen_compl hwa
      (fun i => (hDa i).locallyIntegrable le_top)
      (Eventually.of_forall fun x hx => ha0 x hx)
  have hext {f b : Vec d → ℝ} (hb : MemLp b ⊤ volume) (hf : MemLp f 2 (volume.restrict U))
      (hb0 : ∀ᵐ x ∂volume, x ∉ U → b x = 0) : MemLp (fun x => b x * f x) 2 volume := by
    have h : MemLp (U.indicator fun x => b x * f x) 2 volume :=
      (memLp_indicator_iff_restrict hU.measurableSet).mpr ((hb.restrict U).fun_mul hf)
    refine h.ae_eq (hb0.mono fun x hx => ?_)
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
    · rw [indicator_of_notMem hxU]
      change 0 = b x * f x
      rw [hx hxU, zero_mul]
  have haU : ∀ᵐ x ∂volume, x ∉ U → a x = 0 :=
    Eventually.of_forall fun x hx => ha0 x fun h => hx (hCU h)
  have hval : MemLp (fun x => a x * u x) 2 volume := hext ha hu haU
  have hgrad (i : Fin d) : MemLp (fun x => (a x • Du x + u x • Da x) i) 2 volume := by
    have h₁ : MemLp (fun x => a x * Du x i) 2 volume := hext ha (hDu i) haU
    have h₂ : MemLp (fun x => Da x i * u x) 2 volume := by
      refine hext (hDa i) hu (hDa0.mono fun x hx hxU => ?_)
      rw [hx fun h => hxU (hCU h), Pi.zero_apply]
    refine (h₁.add h₂).ae_eq (Eventually.of_forall fun x => ?_)
    change a x * Du x i + Da x i * u x = a x * Du x i + u x * Da x i
    ring
  refine ⟨⟨hval, hgrad⟩, fun K _ _ => hval.restrict K, fun i K _ _ => (hgrad i).restrict K, ?_⟩
  refine Ch4Infra.hasWeakGradientOn_of_local_ball isOpen_univ
    ((hval.locallyIntegrable one_le_two).locallyIntegrableOn _)
    (fun i => ((hgrad i).locallyIntegrable one_le_two).locallyIntegrableOn _) ?_
  intro x _
  by_cases hx : x ∈ U
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨r, hr, subset_univ _, ?_⟩
    have : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    let A : H1Function (Metric.ball x r) := ⟨a, Da, (ha.restrict _).mono_exponent le_top,
      fun i => ((hDa i).restrict _).mono_exponent le_top,
      hwa.restrict Metric.isOpen_ball (subset_univ _)⟩
    let V : H1Function (Metric.ball x r) :=
      ⟨u, Du, hu.mono_measure (Measure.restrict_mono_set _ hsub),
        fun i => (hDu i).mono_measure (Measure.restrict_mono_set _ hsub),
        hwu.restrict Metric.isOpen_ball hsub⟩
    exact SobolevAdapt.hasWeakGradientOn_mul Metric.isOpen_ball A V
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hC.isOpen_compl x fun h => hx (hCU h)
    refine ⟨r, hr, subset_univ _, ?_⟩
    refine SobolevAdapt.hasWeakGradientOn_congr_ae (U := Metric.ball x r)
      HasWeakGradientOn.zero ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      change 0 = a y * u y
      rw [ha0 y (hsub hy), zero_mul]
    · filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hDa0] with y hy h0
      change 0 = a y • Du y + u y • Da y
      rw [ha0 y (hsub hy), h0 (hsub hy), zero_smul, smul_zero, add_zero]

end IsotropicDrift.Construction

end
