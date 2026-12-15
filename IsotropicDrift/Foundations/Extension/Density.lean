/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Trace.Density.Atlas
public import PDEFoundation.Sobolev.H1.Basic
import PDEFoundation.Sobolev.Trace.Chart.AtlasPartition

/-!
# Density by local inward translation

Sections 2 and 4. A finite smooth partition localizes a Sobolev
function into pieces admitting inward translations. EllipticRegularityLean's translate-and-mollify
lemma then gives approximation up to the boundary, including patch corners.
-/

public section

namespace IsotropicDrift.Foundations.Extension

open PDE PDE.TraceLane MeasureTheory Filter Set Topology Metric
open scoped ENNReal Manifold

/-- Each boundary point has a neighborhood in which a common direction translates
nearby points of the closure immediately into the domain. -/
@[expose] def HasLocalInwardDirections {d : ℕ} (V : Set (Vec d)) : Prop :=
  ∀ x ∈ frontier V, ∃ (O : Set (Vec d)) (e : Vec d) (δ : ℝ),
    IsOpen O ∧ x ∈ O ∧ 0 < δ ∧
      ∀ y ∈ closure V ∩ O, ∀ t : ℝ, 0 < t → t < δ → y + t • e ∈ V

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

/-- Ambient compactly supported smooth functions are dense for every finite
Sobolev exponent on bounded open domains with local inward directions. -/
theorem exists_compact_smooth_approx_of_local_inward_directions {n : ℕ}
    {V : Set (Vec (n + 1))} (hV : IsOpen V) (hb : Bornology.IsBounded V)
    (hin : HasLocalInwardDirections V) {p : ℝ} (hp : 1 ≤ p)
    (u : W1pFunction V (ENNReal.ofReal p)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : Vec (n + 1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      w1pPairNorm V p (φ - u.toFun) (classicalGradient φ - u.grad) < ε := by
  classical
  have hlocal (x : closure V) : ∃ (O : Set (Vec (n + 1))) (e : Vec (n + 1)) (δ : ℝ),
      IsOpen O ∧ x.1 ∈ O ∧ 0 < δ ∧
        ∀ y ∈ closure V ∩ O, ∀ t : ℝ, 0 < t → t < δ → y + t • e ∈ V := by
    by_cases hx : x.1 ∈ V
    · refine ⟨V, 0, 1, hV, hx, one_pos, ?_⟩
      intro y hy t _ _
      simpa only [smul_zero, add_zero] using hy.2
    · exact hin x.1 (by rw [frontier, hV.interior_eq]; exact ⟨x.2, hx⟩)
  choose O e δ hO hxO hδ hstep using hlocal
  obtain ⟨t, ht⟩ := hb.isCompact_closure.elim_finite_subcover O hO
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩)
  obtain ⟨M, hM⟩ := hb.closure.subset_ball (0 : Vec (n + 1))
  let U : t → Set (Vec (n + 1)) := fun j => O j.1 ∩ ball 0 M
  have hU (j : t) : IsOpen (U j) := (hO j.1).inter isOpen_ball
  have hcov : closure V ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨j, hj⟩, hxj, hM hx⟩
  obtain ⟨ζ, hζ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Vec (n + 1))) isClosed_closure U hU hcov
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
  have hχ (x : Vec (n + 1)) (hx : x ∈ V) : χ x = 1 := by
    simpa only [χ, finsum_eq_sum_of_fintype] using ζ.sum_eq_one (subset_closure hx)
  have hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ := ContDiff.sum (fun j _ => hsm j)
  have hχcomp : HasCompactSupport χ := by
    apply HasCompactSupport.intro (K := closedBall 0 M) (isCompact_closedBall _ _)
    intro x hx
    apply Finset.sum_eq_zero
    intro j _
    exact image_eq_zero_of_notMem_tsupport fun hj =>
      hx (ball_subset_closedBall ((hζ j).trans inter_subset_right hj))
  have hχgrad (x : Vec (n + 1)) (hx : x ∈ V) :
      ∑ j, classicalGradient (ζ j) x = 0 := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_of_mem (hV.mem_nhds hx) fun y hy => hχ y hy
    have hd := he.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (fun y => ∑ j, ζ j y) x = _ at hd
    rw [fderiv_fun_sum (fun j _ => ((hsm j).differentiable (by simp)) x)] at hd
    funext i
    simpa only [Pi.zero_apply, classicalGradient, Finset.sum_apply,
      sum_apply, fderiv_fun_const, zero_apply] using
      congrArg (fun L => L (basisVec i)) hd
  refine ⟨χ * φ, hχsmooth.mul hφ, hχcomp.mul_right, ?_⟩
  have hEq (x : Vec (n + 1)) (hx : x ∈ V) : (χ * φ) x = φ x := by
    simp only [Pi.mul_apply, hχ x hx, one_mul]
  have hEqD (x : Vec (n + 1)) (hx : x ∈ V) :
      classicalGradient (χ * φ) x = classicalGradient φ x := by
    have he : χ * φ =ᶠ[𝓝 x] φ :=
      eventually_of_mem (hV.mem_nhds hx) fun y hy => hEq y hy
    have hd := he.fderiv_eq (𝕜 := ℝ)
    funext i
    exact congrArg (fun L => L (basisVec i)) hd
  refine (w1pPairNorm_congr_ae (Ω := V) (p := p) ?_ ?_).trans_lt herror
  · filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    rw [Pi.sub_apply, Pi.sub_apply, hEq x hx, w1pFunction_sum_toFun_apply]
    simp only [w, W1pFunction.mulContDiffHasCompactSupport_toFun, ← Finset.sum_mul]
    change _ = φ x - χ x * u.toFun x
    rw [hχ x hx, one_mul]
  · filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    rw [Pi.sub_apply, Pi.sub_apply, hEqD x hx, w1pFunction_sum_grad_apply]
    simp only [w, W1pFunction.mulContDiffHasCompactSupport_grad,
      Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum]
    change _ = classicalGradient φ x - (χ x • u.grad x + u x • ∑ j, classicalGradient (ζ j) x)
    rw [hχ x hx, hχgrad x hx, smul_zero, add_zero, one_smul]

end IsotropicDrift.Foundations.Extension
