/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Trace.Density.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Sobolev density by local inward translations

The crescents of Section 4 of an earlier version, have corners. Local inward
translations permit the translate-and-mollify proof of density at such corners.
-/

public section

open MeasureTheory PDE Set Filter Metric Topology
open scoped ENNReal Manifold

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U : Set (Vec d)}

private theorem translate_cover_of_compact {V K : Set (Vec d)}
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) (e : Vec d)
    {r : ℝ} (hr : 0 < r)
    (hin : ∀ x ∈ closure U ∩ V, ∀ t : ℝ, 0 < t → t < r → x + t • e ∈ U) :
    ∃ r' : ℝ, 0 < r' ∧
      ∀ t : ℝ, 0 < t → t < r' → ∀ x ∈ closure U, x + t • e ∈ U ∪ Kᶜ := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  have he : 0 < ‖e‖ + 1 := by positivity
  refine ⟨min r (δ / (‖e‖ + 1)), lt_min hr (div_pos hδ he), ?_⟩
  intro t ht ht' x hx
  by_cases hk : x + t • e ∈ K
  · have htδ := (lt_div_iff₀ he).mp (ht'.trans_le (min_le_right _ _))
    have hd : dist x (x + t • e) ≤ δ := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
      linarith
    have hxV := hδV (mem_cthickening_of_dist_le x _ δ K hk hd)
    exact Or.inl (hin x ⟨hx, hxV⟩ t ht (ht'.trans_le (min_le_left _ _)))
  · exact Or.inr hk

private theorem approx_of_subordinate {V : Set (Vec d)} {p : ℝ} (hp : 1 ≤ p)
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1pFunction U (ENNReal.ofReal p)) {ζ : Vec d → ℝ}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hV : IsOpen V) (hζV : tsupport ζ ⊆ V) (e : Vec d) {r : ℝ} (hr : 0 < r)
    (hin : ∀ x ∈ closure U ∩ V, ∀ t : ℝ, 0 < t → t < r → x + t • e ∈ U) :
    TraceLane.ApproxW1p U p (u.mulContDiffHasCompactSupport hζ hζc) := by
  obtain ⟨r', hr', hcov⟩ := translate_cover_of_compact hV hζc hζV e hr hin
  intro ε hε
  refine TraceLane.exists_smooth_approx_of_vanishing hUo hUb hp _ (isClosed_tsupport ζ)
    (fun x _ hx => ?_) (fun x _ hx => ?_) e hr' hcov hε
  · simp [image_eq_zero_of_notMem_tsupport hx]
  · funext i
    have h0 : fderiv ℝ ζ x (basisVec i) = 0 := TraceLane.fderiv_eq_zero_of_notMem_tsupport hx i
    simp [classicalGradient_apply, image_eq_zero_of_notMem_tsupport hx, h0]

private theorem exists_subordinate_partition {ι : Type*}
    (hUb : Bornology.IsBounded U) (V : ι → Set (Vec d)) (hVo : ∀ i, IsOpen (V i))
    (hcover : closure U ⊆ ⋃ i, V i) :
    ∃ s : Finset ι, ∃ f : s → Vec d → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) ∧ (∀ j, HasCompactSupport (f j)) ∧
      (∀ j, tsupport (f j) ⊆ V j.1) ∧ (∀ x ∈ closure U, ∑ j, f j x = 1) := by
  classical
  have hK : IsCompact (closure U) :=
    isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo hcover
  obtain ⟨M, hM⟩ := hK.isBounded.subset_ball (0 : Vec d)
  let W : s → Set (Vec d) := fun j => V j.1 ∩ ball 0 M
  have hWo (j : s) : IsOpen (W j) := (hVo j.1).inter isOpen_ball
  have hKW : closure U ⊆ ⋃ j, W j := by
    intro x hx
    obtain ⟨j, hjs, hj⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨⟨j, hjs⟩, hj, hM hx⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Vec d))
    isClosed_closure W hWo hKW
  have hfs (j : s) : ContDiff ℝ (⊤ : ℕ∞) (f j) :=
    contMDiff_iff_contDiff.1 ((f j).contMDiff)
  have hfc (j : s) : HasCompactSupport (f j) :=
    (isCompact_closedBall (0 : Vec d) M).of_isClosed_subset (isClosed_tsupport _)
      ((hf j).trans (inter_subset_right.trans ball_subset_closedBall))
  refine ⟨s, fun j => f j, hfs, hfc, fun j => (hf j).trans inter_subset_left, ?_⟩
  intro x hx
  have h := f.sum_eq_one hx
  rwa [finsum_eq_sum_of_fintype] at h

private theorem w1p_sum_apply {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Finset ι) (w : ι → W1pFunction U p) (x : Vec d) :
    (∑ j ∈ s, w j).toFun x = ∑ j ∈ s, (w j).toFun x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]; rfl

private theorem w1p_sum_grad_apply {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Finset ι) (w : ι → W1pFunction U p) (x : Vec d) :
    (∑ j ∈ s, w j).grad x = ∑ j ∈ s, (w j).grad x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]; rfl

private theorem approx_of_partition {ι : Type*} (s : Finset ι) (V : ι → Set (Vec d))
    (e : ι → Vec d) (r : ι → ℝ) (hVo : ∀ j, IsOpen (V j)) (hr : ∀ j, 0 < r j)
    (hVr : ∀ j, ∀ y ∈ closure U ∩ V j, ∀ t : ℝ, 0 < t → t < r j → y + t • e j ∈ U)
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1pFunction U (ENNReal.ofReal p))
    (f : s → Vec d → ℝ) (hfs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j))
    (hfc : ∀ j, HasCompactSupport (f j)) (hfV : ∀ j, tsupport (f j) ⊆ V j.1)
    (hone : ∀ x ∈ closure U, ∑ j, f j x = 1) :
    TraceLane.ApproxW1p U p u := by
  classical
  let w (j : s) := u.mulContDiffHasCompactSupport (hfs j) (hfc j)
  have hsum : TraceLane.ApproxW1p U p (∑ j, w j) :=
    TraceLane.ApproxW1p.sum hp _ _ fun j _ =>
      approx_of_subordinate hp hUo hUb u (hfs j) (hfc j) (hVo j.1)
        (hfV j) (e j.1) (hr j.1) (hVr j.1)
  have hgrad (x : Vec d) (hx : x ∈ U) : ∑ j, classicalGradient (f j) x = 0 := by
    have hev : (fun y => ∑ j, f j y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (hUo.eventually_mem hx).mono (fun y hy => hone y (subset_closure hy))
    have hd := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum (fun j _ => ((hfs j).differentiable (by simp)) x)] at hd
    funext i
    have hi := congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) hd
    simpa only [classicalGradient, Finset.sum_apply, fderiv_fun_const, Pi.zero_apply, zero_apply,
      sum_apply] using hi
  intro ε hε
  obtain ⟨φ, hφ, hφlt⟩ := hsum ε hε
  refine ⟨φ, hφ, ?_⟩
  have hu : (∑ j, w j).toFun =ᵐ[volumeOn U] u.toFun := by
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    rw [w1p_sum_apply Finset.univ w x]
    simp only [w, W1pFunction.mulContDiffHasCompactSupport_toFun]
    rw [← Finset.sum_mul, hone x (subset_closure hx), one_mul]
  have hg : (∑ j, w j).grad =ᵐ[volumeOn U] u.grad := by
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    rw [w1p_sum_grad_apply Finset.univ w x]
    simp only [w, W1pFunction.mulContDiffHasCompactSupport_grad]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, hone x (subset_closure hx), hgrad x hx]
    simp
  rw [← TraceLane.w1pPairNorm_congr_ae
    (f := φ - (∑ j, w j).toFun) (F := classicalGradient φ - (∑ j, w j).grad)
    (hu.mono fun x hx => by simp only [Pi.sub_apply, hx])
    (hg.mono fun x hx => by simp only [Pi.sub_apply, hx])]
  exact hφlt

/-- Smooth functions are dense in finite-exponent Sobolev spaces on a bounded
open domain that admits a local inward translation at every point of its closure. -/
theorem approxW1p_of_local_inward_translation
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hin : ∀ x ∈ closure U, ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧
      ∃ (e : Vec d) (r : ℝ), 0 < r ∧
        ∀ y ∈ closure U ∩ V, ∀ t : ℝ, 0 < t → t < r → y + t • e ∈ U)
    {p : ℝ} (hp : 1 ≤ p) (u : W1pFunction U (ENNReal.ofReal p)) :
    TraceLane.ApproxW1p U p u := by
  classical
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  choose V hVo hVx e r hr hVr using fun x : closure U => hin x x.2
  obtain ⟨s, f, hfs, hfc, hfV, hone⟩ := exists_subordinate_partition hUb V hVo
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hVx ⟨x, hx⟩⟩)
  exact approx_of_partition s V e r hVo hr hVr hUo hUb hp u f hfs hfc hfV hone

end IsotropicDrift.Foundations.Neumann
