/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Trace.Defs
public import PDEFoundation.Sobolev.W1p.Basic
import PDEFoundation.Sobolev.Trace.Density.Atlas
import PDEFoundation.Sobolev.Trace.Density.Glue
import PDEFoundation.Sobolev.Trace.Chart.AtlasPartition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Approximation where the wall is met

The translate-and-mollify argument localizes to the physical boundary points
met by the compactly supported Sobolev tests at Section 8 of an earlier version.
-/

public section

open PDE PDE.TraceLane MeasureTheory Filter Set Topology Metric
open scoped ENNReal Manifold

namespace IsotropicDrift.Construction

private theorem translate_mem_union_compl {d : ℕ} {V O K : Set (Vec d)}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) {e : Vec d} {δ : ℝ}
    (hδ : 0 < δ) (hin : ∀ y ∈ closure V ∩ O, ∀ t : ℝ, 0 < t → t < δ → y + t • e ∈ V) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η → ∀ y ∈ closure V, y + t • e ∈ V ∪ Kᶜ := by
  obtain ⟨r, hr, hrO⟩ := hK.exists_cthickening_subset_open hO hKO
  have hd : 0 < ‖e‖ + 1 := by positivity
  refine ⟨min δ (r / (‖e‖ + 1)), lt_min hδ (div_pos hr hd), ?_⟩
  intro t ht hη y hy
  by_cases hKmem : y + t • e ∈ K
  · have ht' := hη.trans_le (min_le_right δ (r / (‖e‖ + 1)))
    have hdist : dist y (y + t • e) ≤ r := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
      have htr := (lt_div_iff₀ hd).mp ht'
      linarith
    have hyO := hrO (Metric.mem_cthickening_of_dist_le y _ r K hKmem hdist)
    exact Or.inl (hin y ⟨hy, hyO⟩ t ht (hη.trans_le (min_le_left _ _)))
  · exact Or.inr hKmem

/-- Density for a Sobolev test that vanishes with its gradient off a
compact set. Only the boundary inside that set needs inward charts. -/
theorem exists_compact_smooth_approx_of_supported_inward_directions {n : ℕ}
    {V : Set (Vec (n + 1))} (hV : IsOpen V) (hb : Bornology.IsBounded V)
    {K : Set (Vec (n + 1))} (hK : IsCompact K)
    (hin : ∀ x ∈ K ∩ frontier V, ∃ (O : Set (Vec (n + 1))) (e : Vec (n + 1)) (δ : ℝ),
      IsOpen O ∧ x ∈ O ∧ 0 < δ ∧
      ∀ y ∈ closure V ∩ O, ∀ t : ℝ, 0 < t → t < δ → y + t • e ∈ V)
    {p : ℝ} (hp : 1 ≤ p) (u : W1pFunction V (ENNReal.ofReal p))
    (hu : ∀ x ∈ V, x ∉ K → u.toFun x = 0 ∧ u.grad x = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : Vec (n + 1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      w1pPairNorm V p (φ - u.toFun) (classicalGradient φ - u.grad) < ε := by
  classical
  let F := K ∩ closure V
  have hF : IsCompact F := hK.inter_right isClosed_closure
  have hlocal (x : F) : ∃ (O : Set (Vec (n + 1))) (e : Vec (n + 1)) (δ : ℝ),
      IsOpen O ∧ x.1 ∈ O ∧ 0 < δ ∧
        ∀ y ∈ closure V ∩ O, ∀ t : ℝ, 0 < t → t < δ → y + t • e ∈ V := by
    by_cases hx : x.1 ∈ V
    · refine ⟨V, 0, 1, hV, hx, one_pos, ?_⟩
      intro y hy t _ _
      simpa only [smul_zero, add_zero] using hy.2
    · exact hin x.1 ⟨x.2.1, by rw [frontier, hV.interior_eq]; exact ⟨x.2.2, hx⟩⟩
  choose O e δ hO hxO hδ hstep using hlocal
  obtain ⟨t, ht⟩ := hF.elim_finite_subcover O hO
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩)
  obtain ⟨M, hM⟩ := hF.isBounded.subset_ball (0 : Vec (n + 1))
  let U : t → Set (Vec (n + 1)) := fun j => O j.1 ∩ ball 0 M
  have hU (j : t) : IsOpen (U j) := (hO j.1).inter isOpen_ball
  have hcov : F ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨j, hj⟩, hxj, hM hx⟩
  obtain ⟨ζ, hζ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Vec (n + 1))) hF.isClosed U hU hcov
  have hsm (j : t) : ContDiff ℝ (⊤ : ℕ∞) (ζ j) :=
    contMDiff_iff_contDiff.1 (ζ j).contMDiff
  have hcmp (j : t) : HasCompactSupport (ζ j) :=
    (isCompact_closedBall (0 : Vec (n + 1)) M).of_isClosed_subset (isClosed_tsupport _)
      ((hζ j).trans (inter_subset_right.trans ball_subset_closedBall))
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  let w (j : t) := u.mulContDiffHasCompactSupport (hsm j) (hcmp j)
  have hpiece (j : t) : ApproxW1p V p (w j) := by
    obtain ⟨η, hη, htrans⟩ := translate_mem_union_compl (hO j.1) (hcmp j).isCompact
      ((hζ j).trans inter_subset_left) (hδ j.1) (hstep j.1)
    intro a ha
    apply exists_smooth_approx_of_vanishing hV hb hp (w j) (isClosed_tsupport (ζ j))
      _ _ (e j.1) hη htrans ha
    · intro x _ hx
      simp [w, image_eq_zero_of_notMem_tsupport hx]
    · intro x _ hx
      funext i
      have hd : fderiv ℝ (ζ j) x (basisVec i) = 0 := fderiv_eq_zero_of_notMem_tsupport hx i
      simp [w, image_eq_zero_of_notMem_tsupport hx, hd]
  obtain ⟨φ, hφ, herror⟩ := ApproxW1p.sum hp Finset.univ w (fun j _ => hpiece j) ε hε
  let χ : Vec (n + 1) → ℝ := fun x => ∑ j, ζ j x
  have hχ (x : Vec (n + 1)) (hx : x ∈ F) : χ x = 1 := by
    simpa only [χ, finsum_eq_sum_of_fintype] using ζ.sum_eq_one hx
  have hχgrad (x : Vec (n + 1)) (hx : x ∈ F) :
      ∑ j, classicalGradient (ζ j) x = 0 := by
    have hmax : IsLocalMax χ x := by
      apply Eventually.of_forall
      intro y
      rw [hχ x hx]
      simpa only [χ, finsum_eq_sum_of_fintype] using ζ.sum_le_one y
    have hd := hmax.fderiv_eq_zero
    change fderiv ℝ (fun y => ∑ j, ζ j y) x = _ at hd
    rw [fderiv_fun_sum (fun j _ => ((hsm j).differentiable (by simp)) x)] at hd
    funext i
    simpa only [Pi.zero_apply, classicalGradient, Finset.sum_apply,
      sum_apply, zero_apply] using congrArg (fun L => L (basisVec i)) hd
  obtain ⟨ξ, hξ, hξc, _, hξone⟩ := exists_cutoff_near_compact
    hb.isCompact_closure isOpen_univ (subset_univ (closure V))
  refine ⟨ξ * φ, hξ.mul hφ, hξc.mul_right, ?_⟩
  refine (w1pPairNorm_congr_ae (Ω := V) (p := p) ?_ ?_).trans_lt herror
  · filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    have hξx := (hξone x (subset_closure hx)).self_of_nhds
    rw [Pi.sub_apply, Pi.sub_apply, Pi.mul_apply, hξx, one_mul, w1pFunction_sum_toFun_apply]
    simp only [w, W1pFunction.mulContDiffHasCompactSupport_toFun, ← Finset.sum_mul]
    change _ = φ x - χ x * u.toFun x
    by_cases hk : x ∈ K
    · rw [hχ x ⟨hk, subset_closure hx⟩, one_mul]
    · rw [(hu x hx hk).1, mul_zero]
  · filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    have he : ξ * φ =ᶠ[𝓝 x] φ :=
      (hξone x (subset_closure hx)).mono fun y hy => by simp only [Pi.mul_apply, hy, one_mul]
    have hφgrad : classicalGradient (ξ * φ) x = classicalGradient φ x := by
      funext i
      simp only [classicalGradient_apply, he.fderiv_eq]
    rw [Pi.sub_apply, Pi.sub_apply, hφgrad, w1pFunction_sum_grad_apply]
    simp only [w, W1pFunction.mulContDiffHasCompactSupport_grad,
      Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum]
    change _ = classicalGradient φ x - (χ x • u.grad x + u.toFun x • ∑ j, classicalGradient (ζ j) x)
    by_cases hk : x ∈ K
    · have hxf : x ∈ F := ⟨hk, subset_closure hx⟩
      rw [hχ x hxf, hχgrad x hxf, smul_zero, add_zero, one_smul]
    · rw [(hu x hx hk).1, (hu x hx hk).2, smul_zero, zero_smul, add_zero]

end IsotropicDrift.Construction
