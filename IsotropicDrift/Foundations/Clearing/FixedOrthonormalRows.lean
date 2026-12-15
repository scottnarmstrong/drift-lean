/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.CrescentGeometry
import PDEFoundation.Sobolev.H1.GraphPairing
import Mathlib.Topology.Sequences

/-! # Approximating the fixed parent normals by orthonormal rows

For `ss.current.lift#shell-chart` (Section 4 of an earlier version), choose the tolerance of
the Gram matrix before the particular parent list. Only qualitative
smallness is needed to fit the analytic perturbation neighborhood.
-/

public section

open PDE Set Filter
open scoped Topology

namespace IsotropicDrift.Foundations.Clearing

private theorem isCompact_unit_native_vectors (d : ℕ) :
    IsCompact {x : Vec d | vecEuclideanNorm x = 1} := by
  apply (isCompact_euclideanClosedBall (0 : Vec d) (by norm_num : (0 : ℝ) ≤ 1)).of_isClosed_subset
  · exact isClosed_singleton.preimage continuous_vecEuclideanNorm
  · intro x hx
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (by rw [sub_zero, show vecEuclideanNorm x = 1 from hx])

/-- Every sufficiently near-orthogonal unit tuple in fixed dimension
is uniformly close, entry by entry, to an orthonormal tuple. The Euclidean
tolerance is chosen independently of the actual parent normals. -/
theorem exists_orthonormal_rows_of_small_gram {d : ℕ} (I : Finset (Fin d))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ v : I → Vec d, (∀ i, vecEuclideanNorm (v i) = 1) →
      (Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε) →
      ∃ w : I → Vec d, (∀ i, vecEuclideanNorm (w i) = 1) ∧
        (Pairwise fun i j => vecDot (w i) (w j) = 0) ∧
        ∀ i, vecEuclideanNorm (v i - w i) < δ := by
  classical
  by_contra h
  have hbad (ε : ℝ) (hε : 0 < ε) : ∃ v : I → Vec d,
      (∀ i, vecEuclideanNorm (v i) = 1) ∧
      (Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε) ∧
      ¬ (∃ w : I → Vec d, (∀ i, vecEuclideanNorm (w i) = 1) ∧
        (Pairwise fun i j => vecDot (w i) (w j) = 0) ∧
        ∀ i, vecEuclideanNorm (v i - w i) < δ) := by
    by_contra hn
    refine h ⟨ε, hε, fun v hv hgram => ?_⟩
    by_contra hb
    exact hn ⟨v, hv, hgram, hb⟩
  let a (k : ℕ) := ((k : ℝ) + 1)⁻¹
  choose v hnorm hgram hno using fun k : ℕ => hbad (a k) (by dsimp only [a]; positivity)
  let K := {z : I → Vec d | ∀ i, vecEuclideanNorm (z i) = 1}
  have hK : IsCompact K := isCompact_pi_infinite fun _ => isCompact_unit_native_vectors d
  obtain ⟨w, hw, k, hk, hlim⟩ := hK.tendsto_subseq (fun n => hnorm n)
  have hn : ∀ i, vecEuclideanNorm (w i) = 1 := hw
  have ha : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hdot : Pairwise fun i j => vecDot (w i) (w j) = 0 := by
    intro i j hij
    have hc : Continuous (fun z : I → Vec d => |vecDot (z i) (z j)|) := by
      unfold vecDot
      fun_prop
    have hle := le_of_tendsto_of_tendsto' (hc.continuousAt.tendsto.comp hlim)
      (ha.comp hk.tendsto_atTop) (fun n => hgram (k n) hij)
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hnear : ∀ᶠ n in atTop, ∀ i, vecEuclideanNorm (v (k n) i - w i) < δ := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun z : I → Vec d => vecEuclideanNorm (z i - w i)) :=
      continuous_vecEuclideanNorm.comp ((continuous_apply i).sub continuous_const)
    have hh : vecEuclideanNorm (w i - w i) < δ := by
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hδ
    exact (hc.continuousAt.tendsto.comp hlim).eventually
      (Iio_mem_nhds hh)
  obtain ⟨n, hn'⟩ := hnear.exists
  exact hno (k n) ⟨w, hn, hdot, hn'⟩

/-- An orthonormal row list extends to a Euclidean frame carrying the
selected rows to their designated coordinate axes. -/
theorem exists_euclidean_frame_of_orthonormal_rows {d : ℕ} (I : Finset (Fin d))
    (w : I → Vec d) (hw : ∀ i, vecEuclideanNorm (w i) = 1)
    (horth : Pairwise fun i j => vecDot (w i) (w j) = 0) :
    ∃ e : Poincare.CoordEquiv d, (∀ x, vecEuclideanNorm (e x) = vecEuclideanNorm x) ∧
      ∀ i : I, e (w i) = basisVec i.val := by
  classical
  let v (i : Fin d) : HilbertVec d :=
    if hi : i ∈ I then (w ⟨i, hi⟩).toHilbertVec else 0
  have hv (i : I) : v i.val = (w i).toHilbertVec := dite_eq_left i.property
  have horth' : Orthonormal ℝ ((I : Set (Fin d)).domRestrict v) := by
    constructor
    · intro i
      change ‖v i.val‖ = 1
      rw [hv i, ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
      exact hw i
    · intro i j hij
      change inner ℝ (v i.val) (v j.val) = 0
      rw [hv i, hv j, inner_toHilbertVec_eq_vecDot]
      exact horth hij
  have hd : Module.finrank ℝ (HilbertVec d) = Fintype.card (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Vec d)).finrank_eq.trans (by simp)
  obtain ⟨B, hB⟩ := horth'.exists_orthonormalBasis_extension_of_card_eq hd
  let A : HilbertVec d ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let e := (A.symm.trans B.repr.toContinuousLinearEquiv).trans A
  refine ⟨e, fun x => ?_, fun i => ?_⟩
  · change vecEuclideanNorm (HilbertVec.toVec (B.repr x.toHilbertVec)) = vecEuclideanNorm x
    rw [← HilbertVec.norm_eq_vecEuclideanNorm, B.repr.norm_map,
      ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  · have hi : B i.val = (w i).toHilbertVec := (hB i.val i.property).trans (hv i)
    funext j
    change B.repr (w i).toHilbertVec j = basisVec i.val j
    rw [← hi, B.repr_apply_apply]
    by_cases h : j = i.val
    · subst j
      rw [real_inner_self_eq_norm_sq, B.orthonormal.norm_eq_one, one_pow, basisVec_apply, ite_eq_left rfl]
    · rw [B.orthonormal.inner_eq_zero h, basisVec_apply, ite_eq_right h]

end IsotropicDrift.Foundations.Clearing
