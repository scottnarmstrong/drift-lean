/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PoincareForms.Morrey
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Foundations.Scaling.HolderNorm
import IsotropicDrift.Foundations.Scaling.MorreyGrowth
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import IsotropicDrift.Proofs.UpdateBounds.EnergyBound
import IsotropicDrift.Proofs.UpdateSolve.Unique
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# The continuous representative of a Dirichlet solution with `L^{2d}_loc` gradient

Section 11: the trial `φ*_z` lies in `H¹₀(B_{6S}(z))` and `∇φ*_z ∈ L^{2d}` on the
compact subsets of the ball, so `φ*_z` has a representative which is continuous on the ball. The
proof uses the Dirichlet growth `∫_{B_s(y)} |∇φ|² ≤ C s^{d-1}` (Hölder) and Morrey's lemma.
No integrability of `φ` beyond `L²` is needed.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- Hölder on a ball of radius `s`: if `|G| ∈ L^{2d}(U)` and `B_s(y) ⊆ U`, then
`∫_{B_s(y)} |G|² ≤ N² 2^{d-1} s^{d-1}` with `N = ‖G‖_{L^{2d}(U)}`. -/
private theorem trialClose_dirichlet_growth (hd : 2 ≤ d) {U : Set (Vec d)} {G : Vec d → Vec d}
    (hG : VecMemLp (2 * d : ℕ) U G) {y : Vec d} {s : ℝ} (hs : 0 < s)
    (hsub : euclideanBall y s ⊆ U) :
    ∫ x in euclideanBall y s, vecNormSq (G x) ≤
      (vecLpNorm (2 * d : ℕ) U G).toReal ^ 2 * 2 ^ ((d : ℝ) - 1) * s ^ ((d : ℝ) - 1) := by
  set V := euclideanBall y s with hV
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hVsup : V ⊆ Metric.ball y s := euclideanBall_subset_supBall hs
  have hvol : volume V ≤ ENNReal.ofReal ((2 * s) ^ d) := by
    refine (measure_mono hVsup).trans_eq ?_
    rw [Real.volume_pi_ball y hs, Fintype.card_fin]
  have hfin : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.mpr (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hGV : VecMemLp (2 * d : ℕ) V G := fun i =>
    (hG i).mono_measure (Measure.restrict_mono_set _ hsub)
  have h2q : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hG2 : VecMemLp 2 V G := fun i => (hGV i).mono_exponent h2q
  have hfinN : vecLpNorm (2 * d : ℕ) U G ≠ ∞ :=
    (RoughGradient.memLp_vecEuclideanNorm hG).eLpNorm_ne_top
  have he : (1 : ℝ) / (2 : ℝ≥0∞).toReal - 1 / (((2 * d : ℕ) : ℝ≥0∞)).toReal =
      ((d : ℝ) - 1) / (2 * d) := by
    rw [ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    push_cast
    field_simp
  have hhold : vecLpNorm 2 V G ≤ vecLpNorm (2 * d : ℕ) U G *
      ENNReal.ofReal ((2 * s) ^ (((d : ℝ) - 1) / 2)) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2q
      (RoughGradient.memLp_vecEuclideanNorm hGV).aestronglyMeasurable
    rw [he, Measure.restrict_apply_univ] at h
    refine h.trans (mul_le_mul' (eLpNorm_mono_measure _
      (Measure.restrict_mono_set _ hsub)) ?_)
    have hexp : 0 ≤ ((d : ℝ) - 1) / (2 * d) := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      exact div_nonneg (by linarith only [this]) (by positivity)
    refine (ENNReal.rpow_le_rpow hvol hexp).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2
    field_simp
  have hsq := pow_le_pow_left' hhold 2
  rw [vecLpNorm_two_sq hG2, mul_pow, ← ENNReal.ofReal_pow (by positivity)] at hsq
  have hpow : ((2 * s) ^ (((d : ℝ) - 1) / 2)) ^ 2 =
      2 ^ ((d : ℝ) - 1) * s ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((d : ℝ) - 1) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) - 1 by push_cast; ring,
      Real.mul_rpow (by norm_num) hs.le]
  rw [hpow] at hsq
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top hfinN)
    ENNReal.ofReal_ne_top) hsq
  rw [ENNReal.toReal_ofReal (integral_nonneg fun x => vecNormSq_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ← mul_assoc] at h
  exact h

/-- An `H¹` function on an open set whose gradient is in `L^{2d}` on the compact subsets has a
representative continuous near every point. -/
private theorem trialClose_local_representative (hd : 2 ≤ d) {B : Set (Vec d)} (hB : IsOpen B)
    (w : H1Function B)
    (hloc : ∀ K : Set (Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K w.grad)
    {x : Vec d} (hx : x ∈ B) :
    ∃ (V : Set (Vec d)) (f : Vec d → ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ B ∧ ContinuousOn f V ∧
      f =ᵐ[volume.restrict V] w.toFun := by
  obtain ⟨C, -, hmorrey⟩ := Scaling.exists_morrey_growth_on_ball hd
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hB.mem_nhds hx)
  have hEsup : euclideanBall x ε ⊆ Metric.closedBall x ε :=
    (euclideanBall_subset_supBall hε).trans Metric.ball_subset_closedBall
  have hE : euclideanBall x ε ⊆ B := hEsup.trans hball
  have hG : VecMemLp (2 * d : ℕ) (euclideanBall x ε) w.grad := fun i =>
    (hloc _ (isCompact_closedBall x ε) hball i).mono_measure (Measure.restrict_mono_set _ hEsup)
  set N := (vecLpNorm (2 * d : ℕ) (euclideanBall x ε) w.grad).toReal with hN
  let u := w.restrict (isOpen_euclideanBall x ε) hE
  obtain ⟨v, M, hv, -, hH, -⟩ := hmorrey (1 / 2) (N ^ 2 * 2 ^ ((d : ℝ) - 1)) (by norm_num)
    (by norm_num) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by norm_num) _)) x ε hε u (by
      intro y hy s hs hsε
      have hsub : euclideanBall y s ⊆ euclideanBall x ε := by
        intro z hz
        have h1 := (mem_euclideanBall_iff_vecEuclideanNorm_lt hs).mp hz
        have h2 := (mem_euclideanBall_iff_vecEuclideanNorm_lt (half_pos hε)).mp hy
        refine (mem_euclideanBall_iff_vecEuclideanNorm_lt hε).mpr ?_
        have he : z - x = (z - y) + (y - x) := by abel
        rw [he]
        exact (vecEuclideanNorm_add_le _ _).trans_lt (by linarith only [h1, h2, hsε])
      rw [show (d : ℝ) - 2 + 2 * (1 / 2) = (d : ℝ) - 1 by ring]
      exact trialClose_dirichlet_growth hd hG hs hsub)
  refine ⟨euclideanBall x (ε / 2), v, isOpen_euclideanBall _ _,
    center_mem_euclideanBall x (half_pos hε), ?_,
    PoincareForms.continuousOn_of_euclideanHolderSeminormLE (by norm_num) hH, hv⟩
  intro z hz
  refine hE ((mem_euclideanBall_iff_vecEuclideanNorm_lt hε).mpr ?_)
  exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt (half_pos hε)).mp hz).trans
    (half_lt_self hε)

/-- **The continuous representative** (Section 11): a zero-data Dirichlet solution on an open
set `B`, whose gradient is in `L^{2d}` on the compact subsets of `B`, agrees almost everywhere
with a function which is continuous on `B` (and which equals the solution off `B`). -/
theorem trialClose_exists_continuousOn_of_dirichlet (hd : 2 ≤ d) {B : Set (Vec d)}
    (hB : IsOpen B) {A : Vec d → Mat d} {F : Vec d → Vec d} {u : Vec d → ℝ}
    {Du : Vec d → Vec d}
    (h : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (hloc : ∀ K : Set (Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K Du) :
    ∃ v : Vec d → ℝ, v =ᵐ[volume] u ∧ ContinuousOn v B := by
  classical
  obtain ⟨w, hwu, hwD⟩ := exists_h1_rep_of_isDirichletSolution h
  have hwloc : ∀ K : Set (Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K w.grad := by
    intro K hK hKB i
    refine (hloc K hK hKB i).ae_eq ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKB hwD] with x hx
    rw [hx]
  choose V f hVo hxV hVB hfc hfae using fun x : B =>
    trialClose_local_representative hd hB w hwloc x.2
  obtain ⟨v, hv, hEq⟩ := Scaling.exists_ae_eq_of_continuous_representatives
    (U := B) (V := V) (f := f) (u := w.toFun) hVo hxV hVB hfc hfae
  have hvc : ContinuousOn v B := by
    intro x hx
    let i : B := ⟨x, hx⟩
    have hmem : V i ∈ nhds x := (hVo i).mem_nhds (hxV i)
    exact (((hfc i).continuousAt hmem).congr
      ((hEq i).eventuallyEq_of_mem hmem).symm).continuousWithinAt
  refine ⟨B.piecewise v u, ?_, hvc.congr fun x hx => piecewise_eq_of_mem _ _ _ hx⟩
  have h1 : ∀ᵐ x ∂volume, x ∈ B → v x = u x :=
    (ae_restrict_iff' hB.measurableSet).mp (hv.trans hwu)
  filter_upwards [h1] with x hx
  by_cases hxB : x ∈ B
  · rw [piecewise_eq_of_mem _ _ _ hxB, hx hxB]
  · rw [piecewise_eq_of_notMem _ _ _ hxB]

/-- A zero-data Dirichlet solution may be changed on a null set. -/
theorem trialClose_isDirichletSolution_congr_value {B : Set (Vec d)} {A : Vec d → Mat d}
    {F : Vec d → Vec d} {u v : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (hv : v =ᵐ[volume.restrict B] u) :
    IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) v Du := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨W, hW, hWu, hWD⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4.ae_eq hv.symm, h5,
    SobolevAdapt.hasWeakGradientOn_congr_ae h6 hv.symm EventuallyEq.rfl,
    ⟨W, hW, ?_, hWD⟩, h8⟩
  filter_upwards [hWu, hv] with x hx hx'
  rw [hx, hx']

end IsotropicDrift.Construction

end
