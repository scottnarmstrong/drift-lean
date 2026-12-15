/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Foundations.UpdatePartition.Denominator
import IsotropicDrift.Foundations.GeomTopo.LatticeShells
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import PDEFoundation.Sobolev.Ch4.LipschitzWeak
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# Size and normalization of the update partition

The weight estimates in Section 11 for the cutoff of Section 11.
-/

public section

open Set Filter
open scoped Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations

variable {d : ℕ}

private theorem lattice_mem_box {s : ℝ} {u x : PDE.Vec d} (hs : 1 ≤ s)
    (hux : ‖u - x‖ ≤ 1) {z : Fin d → ℤ}
    (he : u ∈ eBall (latticePoint z) (1.02 * s)) :
    z ∈ latticeBall (fun k => ⌊x k⌋) ⌈4 * s⌉₊ := by
  rw [latticeBall, Fintype.mem_piFinset]
  intro k
  have hu : |u k - x k| ≤ 1 := by
    exact (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u - x) k :
      |u k - x k| ≤ ‖u - x‖).trans hux
  have hcoord := (PDE.abs_apply_le_vecEuclideanNorm (u - latticePoint z) k).trans
    (le_of_lt he)
  change |u k - (z k : ℝ)| ≤ 1.02 * s at hcoord
  have hceil : 4 * s ≤ (⌈4 * s⌉₊ : ℝ) := Nat.le_ceil _
  have hlo : (⌊x k⌋ : ℝ) - (⌈4 * s⌉₊ : ℝ) ≤ z k := by
    linarith only [(abs_le.mp hu).1, (abs_le.mp hu).2, (abs_le.mp hcoord).1,
      (abs_le.mp hcoord).2, hceil, hs, Int.floor_le (x k)]
  have hhi : (z k : ℝ) ≤ (⌊x k⌋ : ℝ) + (⌈4 * s⌉₊ : ℝ) := by
    linarith only [(abs_le.mp hu).1, (abs_le.mp hu).2, (abs_le.mp hcoord).1,
      (abs_le.mp hcoord).2, hceil, hs, Int.lt_floor_add_one (x k)]
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private theorem varpi_range (st : State d) (s : ℝ) (z : Fin d → ℤ) (x : PDE.Vec d) :
    0 ≤ varpiRamp st s z x ∧ varpiRamp st s z x ≤ 1 := by
  unfold varpiRamp ramp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem weight_bounds (hd : 3 ≤ d) (st : State d) (s : ℝ) (hs : 8 * d ≤ s)
    (hsupp : ∀ z : Fin d → ℤ, tsupport (varpiRamp st s z) ⊆ eBall (latticePoint z) (1.02 * s))
    (x : PDE.Vec d) :
    s ^ d / (8 * (d : ℝ)) ^ d ≤ (∑ᶠ z : Fin d → ℤ, varpiRamp st s z x) ∧
    (∀ z : Fin d → ℤ, 0 ≤ etaPart st s z x ∧ etaPart st s z x ≤ (8 * (d : ℝ)) ^ d / s ^ d) ∧
      ∑ᶠ z : Fin d → ℤ, etaPart st s z x = 1 := by
  have hdpos : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hsone : 1 ≤ s := by linarith only [hs, hdpos]
  let B := latticeBall (fun k => ⌊x k⌋) ⌈4 * s⌉₊
  have hB : Function.support (fun z => varpiRamp st s z x) ⊆ ↑B := by
    intro z hz
    exact lattice_mem_box hsone (by simp) (hsupp z (subset_closure hz))
  obtain ⟨Q, hQ, hplateau⟩ := varpiRamp_card_one_of_large_scale hd st s hs x
  have hsub : Q ⊆ B := fun z hz => hB (by simpa only [Function.mem_support, hplateau z hz] using one_ne_zero)
  let D := ∑ᶠ z : Fin d → ℤ, varpiRamp st s z x
  have hD : (1 / (8 * (d : ℝ))) ^ d * s ^ d ≤ D := by
    change _ ≤ ∑ᶠ z : Fin d → ℤ, varpiRamp st s z x
    rw [finsum_eq_sum_of_support_subset _ hB]
    have hsum : ∑ z ∈ Q, varpiRamp st s z x = (Q.card : ℝ) := by
      rw [Finset.sum_congr rfl hplateau]
      simp
    calc
      _ ≤ (Q.card : ℝ) := hQ
      _ = _ := hsum.symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => (varpi_range st s z x).1)
  have hdp : 0 < (8 * (d : ℝ)) ^ d := by positivity
  have hsp : 0 < s ^ d := pow_pos (zero_lt_one.trans_le hsone) _
  rw [div_pow, one_pow, one_div, inv_mul_eq_div] at hD
  have hDpos : 0 < D := (div_pos hsp hdp).trans_le hD
  refine ⟨hD, ?_, ?_⟩
  · intro z
    change 0 ≤ varpiRamp st s z x / D ∧
      varpiRamp st s z x / D ≤ (8 * (d : ℝ)) ^ d / s ^ d
    refine ⟨div_nonneg (varpi_range st s z x).1 hDpos.le, ?_⟩
    calc
      _ ≤ 1 / D := div_le_div_of_nonneg_right (varpi_range st s z x).2 hDpos.le
      _ = D⁻¹ := one_div _
      _ ≤ (s ^ d / (8 * (d : ℝ)) ^ d)⁻¹ := inv_anti₀ (div_pos hsp hdp) hD
      _ = _ := inv_div _ _
  · have hB' : Function.support (fun z => etaPart st s z x) ⊆ ↑B := by
      intro z hz
      apply hB
      intro hzero
      exact hz (by simp only [etaPart, hzero, zero_div])
    rw [finsum_eq_sum_of_support_subset _ hB']
    change ∑ z ∈ B, varpiRamp st s z x / D = 1
    rw [← Finset.sum_div, ← finsum_eq_sum_of_support_subset _ hB]
    exact div_self hDpos.ne'

/-- The weight component of the two bounds in Section 11,
with the normalized sum equal to one. -/
theorem etaPart_weight_bounds (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (st : State d) (s : ℝ), IsAdmissibleHierarchy S n st.labels →
      S.r n ≤ s / 1000 → (∀ β ∈ st.labels, 4 * (cRad d * β.radius) ≤ S.r n) →
      ∀ x : PDE.Vec d, (∀ z : Fin d → ℤ, 0 ≤ etaPart st s z x ∧
        etaPart st s z x ≤ C / s ^ d) ∧ ∑ᶠ z : Fin d → ℤ, etaPart st s z x = 1 := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨(8 * (d : ℝ)) ^ d, by positivity, ?_⟩
  apply forHierarchyScales_of_threshold (90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d))
  intro K hsep α hα _
  obtain ⟨N₁, hN₁⟩ := varpiRamp_tsupport_subset_threshold hd hα hsep
  obtain ⟨N₂, hN₂⟩ := hierarchy_scale_threshold (K := K) hα (8 * d) (by positivity) 1 one_pos
  refine ⟨max N₁ N₂, fun S hS n st s hH hr hcap x => ?_⟩
  have h := hN₂ S ((le_max_right _ _).trans hS) n
  rw [Real.rpow_one] at h
  exact (weight_bounds hd st s (by linarith only [hr, h])
    (hN₁ S ((le_max_left _ _).trans hS) n st s hH hr hcap) x).2

private theorem quotient_abs_sub_le (F : Set (PDE.Vec d × ℝ)) (u x z : PDE.Vec d) :
    |quotientDistBalls F u z - quotientDistBalls F x z| ≤ PDE.vecEuclideanNorm (u - x) := by
  have step (v w : PDE.Vec d) :
      quotientDistBalls F v z ≤ PDE.vecEuclideanNorm (v - w) + quotientDistBalls F w z := by
    refine (quotientDistBalls_le_prefix F v w z).trans (add_le_add_left ?_ _)
    split_ifs
    · exact PDE.vecEuclideanNorm_nonneg _
    · exact (PDE.vecEuclideanNorm_sub_comm _ _).le
  have h₁ := step u x
  have h₂ := step x u
  rw [PDE.vecEuclideanNorm_sub_comm x u] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

private theorem varpi_abs_sub_le (hd : 3 ≤ d) (st : State d) {s : ℝ} (hs : 0 < s)
    (z : Fin d → ℤ) (u x : PDE.Vec d) :
    |varpiRamp st s z u - varpiRamp st s z x| ≤
      (Real.sqrt d / ((Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ))) / 4)) /
        s * ‖u - x‖ := by
  let b := Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ))
  have hb : 0 < b := by
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    dsimp [b]
    positivity
  let F : Set (PDE.Vec d × ℝ) :=
    {q | ∃ β ∈ st.labels, q = (β.center, 4 * (cRad d * β.radius))}
  have hrewrite : b * s -
      0.75 * Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * s =
      b / 4 * s := by dsimp [b]; ring
  change |ramp _ (b * s) (quotientDistBalls F u (latticePoint z)) -
    ramp _ (b * s) (quotientDistBalls F x (latticePoint z))| ≤ (Real.sqrt d / (b / 4)) / s * ‖u - x‖
  unfold ramp
  rw [hrewrite]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    positivity
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self, abs_zero]
      positivity
    · rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos (mul_pos (by positivity) hs)]
      rw [abs_sub_comm]
      calc
        _ ≤ PDE.vecEuclideanNorm (u - x) / (b / 4 * s) :=
          div_le_div_of_nonneg_right (quotient_abs_sub_le F u x (latticePoint z)) (by positivity)
        _ ≤ (Real.sqrt d * ‖u - x‖) / (b / 4 * s) :=
          div_le_div_of_nonneg_right (PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm _) (by positivity)
        _ = _ := by ring

private theorem card_box_le (d : ℕ) (x : PDE.Vec d) {s : ℝ} (hs : 1 ≤ s) :
    ((latticeBall (fun k => ⌊x k⌋) ⌈4 * s⌉₊).card : ℝ) ≤ 11 ^ d * s ^ d := by
  rw [card_latticeBall, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * s by positivity)
  linarith only [hc, hs]

private theorem div_sub_bound {a b Du Dx U V : ℝ}
    (hDu : 0 < Du) (hDx : 0 < Dx) (hU : Du⁻¹ ≤ U)
    (hb : 0 ≤ b / Dx) (hb' : b / Dx ≤ U)
    (ha : |a - b| ≤ V) {W : ℝ} (hW : |Dx - Du| ≤ W) :
    |a / Du - b / Dx| ≤ U * V + U * (W * U) := by
  have he : a / Du - b / Dx = (a - b) * Du⁻¹ + (b / Dx) * ((Dx - Du) * Du⁻¹) := by
    field_simp [hDu.ne', hDx.ne']
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hDu), mul_comm U]
    exact mul_le_mul ha hU (inv_nonneg.mpr hDu.le) ((abs_nonneg _).trans ha)
  · rw [abs_mul, abs_of_nonneg hb, abs_mul, abs_of_pos (inv_pos.mpr hDu)]
    exact mul_le_mul hb' (mul_le_mul hW hU (inv_nonneg.mpr hDu.le) ((abs_nonneg _).trans hW))
      (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hDu.le)) (hb.trans hb')

private theorem grad_euclidean_le (f : PDE.Vec d → ℝ) (x : PDE.Vec d) :
    PDE.vecEuclideanNorm (fun i => fderiv ℝ f x (PDE.basisVec i)) ≤
      Real.sqrt d * ‖fderiv ℝ f x‖ := by
  refine (PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  refine ((fderiv ℝ f x).le_opNorm (PDE.basisVec i)).trans ?_
  have hi := (PDE.norm_le_vecEuclideanNorm (PDE.basisVec i)).trans_eq (PDE.vecEuclideanNorm_basisVec i)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hi (norm_nonneg (fderiv ℝ f x))

private theorem etaPart_derivative_bounds (hd : 3 ≤ d) (st : State d) (s : ℝ)
    (hs : 8 * d ≤ s)
    (hsupp : ∀ z : Fin d → ℤ, tsupport (varpiRamp st s z) ⊆ eBall (latticePoint z) (1.02 * s))
    (x : PDE.Vec d) :
    let A := Real.sqrt d / ((Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ))) / 4)
    let k := (8 * (d : ℝ)) ^ d
    let G := Real.sqrt d * A * (k + k * (11 ^ d * k))
    (∀ z : Fin d → ℤ,
      s * PDE.vecEuclideanNorm (fun i => fderiv ℝ (etaPart st s z) x (PDE.basisVec i)) ≤ G / s ^ d) ∧
    (∑ᶠ z : Fin d → ℤ, s * PDE.vecEuclideanNorm
      (fun i => fderiv ℝ (etaPart st s z) x (PDE.basisVec i))) ≤ 11 ^ d * G ∧
    (Function.support (fun z : Fin d → ℤ => s * PDE.vecEuclideanNorm
      (fun i => fderiv ℝ (etaPart st s z) x (PDE.basisVec i)))).Finite ∧
    (∀ (z : Fin d → ℤ) (u : PDE.Vec d), ‖u - x‖ ≤ 1 →
      |etaPart st s z u - etaPart st s z x| ≤
        (k / s ^ d * (A / s) + k / s ^ d * (11 ^ d * s ^ d * (A / s) * (k / s ^ d))) * ‖u - x‖) := by
  dsimp only
  have hdpos : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hsone : 1 ≤ s := by linarith only [hs, hdpos]
  have hspos : 0 < s := zero_lt_one.trans_le hsone
  let A := Real.sqrt d / ((Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ))) / 4)
  let k := (8 * (d : ℝ)) ^ d
  let V := 11 ^ d * s ^ d
  let U := k / s ^ d
  let L := A / s
  let T := U * L + U * ((V * L) * U)
  let G := Real.sqrt d * A * (k + k * (11 ^ d * k))
  change (∀ z : Fin d → ℤ, _ ≤ G / s ^ d) ∧ _ ≤ 11 ^ d * G ∧ _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hU : 0 < U := div_pos hk (pow_pos hspos _)
  have hL : 0 ≤ L := div_nonneg hA hspos.le
  have hT : 0 ≤ T := add_nonneg (mul_nonneg hU.le hL)
    (mul_nonneg hU.le (mul_nonneg (mul_nonneg hV hL) hU.le))
  let D (u : PDE.Vec d) := ∑ᶠ z : Fin d → ℤ, varpiRamp st s z u
  let B := latticeBall (fun j => ⌊x j⌋) ⌈4 * s⌉₊
  have hB {u : PDE.Vec d} (hu : ‖u - x‖ ≤ 1) :
      Function.support (fun z => varpiRamp st s z u) ⊆ ↑B := by
    intro z hz
    exact lattice_mem_box hsone hu (hsupp z (subset_closure hz))
  have hDx (u : PDE.Vec d) : 0 < D u ∧ (D u)⁻¹ ≤ U := by
    have h := (weight_bounds hd st s hs hsupp u).1
    have hpos := div_pos (pow_pos hspos d) hk
    exact ⟨hpos.trans_le h, (inv_anti₀ hpos h).trans_eq (inv_div _ _)⟩
  have hDsub {u : PDE.Vec d} (hu : ‖u - x‖ ≤ 1) :
      |D x - D u| ≤ V * (L * ‖u - x‖) := by
    change |(∑ᶠ z : Fin d → ℤ, varpiRamp st s z x) - (∑ᶠ z : Fin d → ℤ, varpiRamp st s z u)| ≤ _
    rw [finsum_eq_sum_of_support_subset _ (hB (by simp)), finsum_eq_sum_of_support_subset _ (hB hu),
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _z ∈ B, L * ‖u - x‖ := Finset.sum_le_sum fun z _ => by
        rw [abs_sub_comm]
        exact varpi_abs_sub_le hd st hspos z u x
      _ = (B.card : ℝ) * (L * ‖u - x‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_box_le d x hsone) (mul_nonneg hL (norm_nonneg _))
  have hnear : ∀ᶠ u in 𝓝 x, ‖u - x‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with u hu
    exact le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hu)
  have hlocal (z : Fin d → ℤ) (u : PDE.Vec d) (hu : ‖u - x‖ ≤ 1) :
      |etaPart st s z u - etaPart st s z x| ≤ T * ‖u - x‖ := by
    obtain ⟨hb, hb'⟩ := (weight_bounds hd st s hs hsupp x).2.1 z
    change |varpiRamp st s z u / D u - varpiRamp st s z x / D x| ≤ T * ‖u - x‖
    refine (div_sub_bound (hDx u).1 (hDx x).1 (hDx u).2 hb hb'
      (varpi_abs_sub_le hd st hspos z u x) (hDsub hu)).trans_eq ?_
    dsimp only [T]
    ring
  have hderiv (z : Fin d → ℤ) : ‖fderiv ℝ (etaPart st s z) x‖ ≤ T := by
    apply norm_fderiv_le_of_lip' ℝ hT
    filter_upwards [hnear] with u hu
    simpa only [Real.norm_eq_abs] using hlocal z u hu
  have hgrad (z : Fin d → ℤ) :
      s * PDE.vecEuclideanNorm (fun i => fderiv ℝ (etaPart st s z) x (PDE.basisVec i)) ≤ G / s ^ d := by
    calc
      _ ≤ s * (Real.sqrt d * T) := mul_le_mul_of_nonneg_left
        ((grad_euclidean_le _ _).trans (mul_le_mul_of_nonneg_left (hderiv z) (Real.sqrt_nonneg _))) hspos.le
      _ = _ := by
        dsimp only [T, L, U, V, G]
        field_simp [hspos.ne', (pow_pos hspos d).ne']
  refine ⟨hgrad, ?_⟩
  have hB' : Function.support (fun z : Fin d → ℤ => s * PDE.vecEuclideanNorm
      (fun i => fderiv ℝ (etaPart st s z) x (PDE.basisVec i))) ⊆ ↑B := by
    intro z hz
    by_contra hzB
    have hzero : etaPart st s z =ᶠ[𝓝 x] (0 : PDE.Vec d → ℝ) := by
      filter_upwards [hnear] with u hu
      have hz0 : varpiRamp st s z u = 0 := by
        by_contra hne
        exact hzB (hB hu hne)
      simp only [etaPart, hz0, zero_div, Pi.zero_apply]
    have hd0 := hzero.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (etaPart st s z) x = fderiv ℝ (fun _ : PDE.Vec d => (0 : ℝ)) x at hd0
    rw [fderiv_const_apply] at hd0
    apply hz
    simp only [hd0, zero_apply]
    change s * PDE.vecEuclideanNorm (0 : PDE.Vec d) = 0
    rw [PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl, mul_zero]
  refine ⟨?_, B.finite_toSet.subset hB', hlocal⟩
  rw [finsum_eq_sum_of_support_subset _ hB']
  calc
    _ ≤ ∑ _z ∈ B, G / s ^ d := Finset.sum_le_sum fun z _ => hgrad z
    _ = (B.card : ℝ) * (G / s ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ V * (G / s ^ d) := mul_le_mul_of_nonneg_right (card_box_le d x hsone) (by
      dsimp only [G]
      positivity)
    _ = _ := by dsimp only [V]; field_simp

/-- The two bounds in Section 11. The gradient is expressed by the
coordinate Fréchet derivative, using Lean's zero value at nondifferentiability points. -/
theorem etaPart_value_gradient_bounds (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (st : State d) (s : ℝ), IsAdmissibleHierarchy S n st.labels →
      S.r n ≤ s / 1000 → (∀ β ∈ st.labels, 4 * (cRad d * β.radius) ≤ S.r n) →
      ∀ x : PDE.Vec d,
        (∀ z : Fin d → ℤ, etaPart st s z x + s * PDE.vecEuclideanNorm
          (fun i => fderiv ℝ (etaPart st s z) x (PDE.basisVec i)) ≤ C / s ^ d) ∧
        (∑ᶠ z : Fin d → ℤ, (etaPart st s z x + s * PDE.vecEuclideanNorm
          (fun i => fderiv ℝ (etaPart st s z) x (PDE.basisVec i)))) ≤ C := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let k := (8 * (d : ℝ)) ^ d
  let A := Real.sqrt d / ((Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ))) / 4)
  let G := Real.sqrt d * A * (k + k * (11 ^ d * k))
  have hG : 0 ≤ G := by dsimp [G, A, k]; positivity
  refine ⟨max (k + G) (1 + 11 ^ d * G), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  apply forHierarchyScales_of_threshold (90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d))
  intro K hsep α hα _
  obtain ⟨N₁, hN₁⟩ := varpiRamp_tsupport_subset_threshold hd hα hsep
  obtain ⟨N₂, hN₂⟩ := hierarchy_scale_threshold (K := K) hα (8 * d) (by positivity) 1 one_pos
  refine ⟨max N₁ N₂, fun S hS n st s hH hr hcap x => ?_⟩
  have h := hN₂ S ((le_max_right _ _).trans hS) n
  rw [Real.rpow_one] at h
  have hs : 8 * d ≤ s := by linarith only [hr, h]
  have hpos : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hsupp := hN₁ S ((le_max_left _ _).trans hS) n st s hH hr hcap
  obtain ⟨hweight, hsum⟩ := (weight_bounds hd st s hs hsupp x).2
  obtain ⟨hgrad, hgradSum, hgradFin, _⟩ := etaPart_derivative_bounds hd st s hs hsupp x
  constructor
  · intro z
    refine (add_le_add (hweight z).2 (hgrad z)).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hpos.le _)
  · have hsone : 1 ≤ s := by
      have hdim : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      linarith only [hs, hdim]
    have hwFin : (Function.support (fun z : Fin d → ℤ => etaPart st s z x)).Finite := by
      apply (latticeBall (fun j => ⌊x j⌋) ⌈4 * s⌉₊).finite_toSet.subset
      intro z hz
      have hv : varpiRamp st s z x ≠ 0 := fun hzero =>
        hz (by simp only [etaPart, hzero, zero_div])
      exact lattice_mem_box hsone (by simp) (hsupp z (subset_closure hv))
    rw [finsum_add_distrib hwFin hgradFin, hsum]
    exact (add_le_add_right hgradSum 1).trans (le_max_right _ _)

/-- The derivative representative in the partition bounds is a weak gradient on the whole space. -/
theorem etaPart_hasWeakGradient (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d) (s : ℝ),
      IsAdmissibleHierarchy S n st.labels → S.r n ≤ s / 1000 →
      (∀ β ∈ st.labels, 4 * (cRad d * β.radius) ≤ S.r n) →
      ∀ z : Fin d → ℤ, PDE.HasWeakGradientOn univ (etaPart st s z)
        (fun x i => fderiv ℝ (etaPart st s z) x (PDE.basisVec i)) := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  apply forHierarchyScales_of_threshold (90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d))
  intro K hsep α hα _
  obtain ⟨N₁, hN₁⟩ := varpiRamp_tsupport_subset_threshold hd hα hsep
  obtain ⟨N₂, hN₂⟩ := hierarchy_scale_threshold (K := K) hα (8 * d) (by positivity) 1 one_pos
  refine ⟨max N₁ N₂, fun S hS n st s hH hr hcap z => ?_⟩
  have h := hN₂ S ((le_max_right _ _).trans hS) n
  rw [Real.rpow_one] at h
  have hs : 8 * d ≤ s := by linarith only [hr, h]
  have hsupp := hN₁ S ((le_max_left _ _).trans hS) n st s hH hr hcap
  let A := Real.sqrt d / ((Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ))) / 4)
  let k := (8 * (d : ℝ)) ^ d
  let U := k / s ^ d
  let T := U * (A / s) + U * (11 ^ d * s ^ d * (A / s) * U)
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hU : 0 ≤ U := by dsimp [U, k]; positivity
  have hmax : 0 ≤ max T U := hU.trans (le_max_right _ _)
  have hLip : PDE.Ch4Infra.EucLip (max T U) (etaPart st s z) := by
    apply PDE.Ch4Infra.EucLip.of_norm hmax
    intro u x
    by_cases hux : ‖u - x‖ ≤ 1
    · exact ((etaPart_derivative_bounds hd st s hs hsupp x).2.2.2 z u hux).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · obtain ⟨hu₀, hu₁⟩ := (weight_bounds hd st s hs hsupp u).2.1 z
      obtain ⟨hx₀, hx₁⟩ := (weight_bounds hd st s hs hsupp x).2.1 z
      have he : |etaPart st s z u - etaPart st s z x| ≤ U :=
        abs_le.mpr ⟨by linarith only [hu₀, hx₁], by linarith only [hx₀, hu₁]⟩
      exact he.trans ((le_max_right T U).trans (le_mul_of_one_le_right hmax (le_of_not_ge hux)))
  intro i
  exact hLip.hasWeakPartialDerivOn_univ hmax i

end IsotropicDrift.Construction
