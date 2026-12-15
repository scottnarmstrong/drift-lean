/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
import IsotropicDrift.Proofs.UpdateResidual.Trials
import PDEFoundation.Sobolev.Ch4.Local
import PDEFoundation.Sobolev.WeakDerivative.Linear
import PDEFoundation.Sobolev.WeakDerivative.Algebra
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import IsotropicDrift.Foundations.UpdateKernel.Skew

/-!
# A function in `W^{1,p}` on every ball is in `W^{1,p}_loc(ℝ^d)`

`updRes_exists_h1_of_balls` of `UpdateResidual/WeakGrad` together with the `L^p_loc` integrability of
the value and of the weak gradient.
Ported from `UpdateResidual/WeakGrad` of this library.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

theorem linb_exists_w1p_of_balls {p : ℝ≥0∞} (hp : 2 ≤ p) {u : Vec d → ℝ}
    (h : ∀ k : ℕ, MemW1p (euclideanBall (0 : Vec d) (k + 1)) p u) :
    ∃ Du : Vec d → Vec d, UpdResH1 u Du ∧ MemLpLocOn univ p u ∧
      ∀ i, MemLpLocOn univ p (fun x => Du x i) := by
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
  have hvalp : MemLpLocOn univ p u := by
    intro K hK _
    obtain ⟨k, hk⟩ := hcover K hK
    have h := (v k).memLp
    rw [hv k] at h
    exact h.mono_measure (Measure.restrict_mono_set _ hk)
  have hgradp (i : Fin d) : MemLpLocOn univ p (fun x => G x i) := by
    intro K hK _
    obtain ⟨k, hk⟩ := hcover K hK
    refine ((v k).gradMemLp i |>.mono_measure
      (Measure.restrict_mono_set _ hk)).ae_eq ?_
    refine (ae_restrict_iff' hK.measurableSet).mpr ((hG k).mono fun x hx hxK => ?_)
    exact (congrFun (hx (hk hxK)) i).symm
  refine ⟨G, ⟨hval, hgrad, ?_⟩, hvalp, hgradp⟩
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


end IsotropicDrift.Construction

end
