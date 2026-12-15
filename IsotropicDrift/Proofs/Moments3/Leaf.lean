/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import IsotropicDrift.Frozen.Defs.ScaleParametersM
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
import IsotropicDrift.Proofs.Moments3.Chain
import IsotropicDrift.Proofs.Moments3.Norms
import IsotropicDrift.Proofs.Moments3.Oscillation
import IsotropicDrift.Proofs.Moments3.RatioBounds
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UnitB.HarnackGeom
import IsotropicDrift.Proofs.UnitB.HarnackInputs

/-!
# The leaf estimate (Section 14, (e.mom.leaf))

For a cell `u` of level `0` on whose quadruple `4u` the density `ρ = ρ_b` solves the physical
equation `∇·(aᵗ∇ρ + ρ b_{m_b}) = 0`, `t.harnack` with the empty hierarchy, `a_∘ = a`,
`b_∘ = b_{m_b}` and `λ = 1`, on a chain of balls in `2.6u` with doubles in `4u`, gives with
`Δ_j = b_{m_{j+1}} - b_{m_j}`
`osc_{2.6u} log ρ ≤ C(d) (1 + r₀ ‖b_{m_0}‖_{L̲^{2d}(4u)} + ∑_{j<b} r₀ ‖Δ_j‖_{L̲^{2d}(4u)})`.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The norm of the doubled ball `B_{R/8·2}(z)`, `z ∈ 2.6u`, is at most `4√d` times the norm on
`4u` (`R = 4 r₀`). -/
private theorem momRatio_leaf_norm_ball (hd : 0 < d) {c z : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : eBall z (r / 2) ⊆ cube c (4 * r)) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (cube c (4 * r))))
    (hfin : avgLpNorm (2 * d : ℕ) (cube c (4 * r)) f ≠ ∞) :
    avgLpNorm (2 * d : ℕ) (eBall z (r / 2)) f ≤
      ENNReal.ofReal (4 * Real.sqrt d) * avgLpNorm (2 * d : ℕ) (cube c (4 * r)) f := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd'
  have hsd0 : 0 < Real.sqrt d := lt_of_lt_of_le one_pos hsd
  have hC : (0 : ℝ) ≤ 4 * Real.sqrt d := by positivity
  have hlow := momRatio_le_volume_eBall hd z hr2
  have hQ : volume (cube c (4 * r)) = ENNReal.ofReal ((4 * r) ^ d) :=
    momRatio_volume_cube c (by positivity)
  have hA0 : volume (eBall z (r / 2)) ≠ 0 := (harnack_volume_eBall_pos hr2).ne'
  refine momRatio_avgLpNorm_le_of_cover (by omega) hA0 (momRatio_volume_eBall_ne_top z hr2)
    ({()} : Finset Unit) (fun _ => cube c (4 * r))
    (fun _ _ => by rw [hQ]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    (fun _ _ => by rw [hQ]; exact ENNReal.ofReal_ne_top)
    (Eventually.of_forall fun x hx =>
      mem_iUnion₂.mpr ⟨(), Finset.mem_singleton_self _, hsub hx⟩)
    (hf.mono_measure (Measure.restrict_mono_set volume hsub)) hfin (fun _ _ => le_rfl) ?_
  rw [Finset.sum_singleton, hQ]
  refine le_trans ?_ (mul_le_mul_right hlow _)
  rw [← ENNReal.ofReal_pow hC, ← ENNReal.ofReal_mul (pow_nonneg hC _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbase : 4 * r ≤ 4 * Real.sqrt d * (4 * Real.sqrt d) * (2 * (r / 2) / Real.sqrt d) := by
    have e : 4 * Real.sqrt d * (4 * Real.sqrt d) * (2 * (r / 2) / Real.sqrt d) =
        16 * r * Real.sqrt d := by
      field_simp
      ring
    rw [e]
    have h1 : r * 1 ≤ r * Real.sqrt d := mul_le_mul_of_nonneg_left hsd hr.le
    linarith only [h1, hr]
  calc (4 * r) ^ d
      ≤ (4 * Real.sqrt d * (4 * Real.sqrt d) * (2 * (r / 2) / Real.sqrt d)) ^ d :=
        pow_le_pow_left₀ (by positivity) hbase d
    _ = (4 * Real.sqrt d) ^ (2 * d) * (2 * (r / 2) / Real.sqrt d) ^ d := by
        rw [mul_pow, pow_mul, pow_two]

/-- `‖b_{m_b}‖ ≤ ‖b_{m_0}‖ + ∑_{j<b} ‖Δ_j‖` (Section 14). -/
theorem momRatio_norm_telescope {U : Set (Vec d)} (hU : volume U ≠ 0) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {B : ℕ → Vec d → Vec d} {b : ℕ}
    (hB : ∀ k ≤ b, ∀ i, MemLp (fun x => B k x i) p (volume.restrict U)) :
    (avgLpNorm p U (fun x => vecEuclideanNorm (B b x))).toReal ≤
      (avgLpNorm p U (fun x => vecEuclideanNorm (B 0 x))).toReal +
        ∑ k ∈ Finset.range b,
          (avgLpNorm p U (fun x => vecEuclideanNorm (B (k + 1) x - B k x))).toReal := by
  have hΔ (k : ℕ) (hk : k ∈ Finset.range b) :
      ∀ i, MemLp (fun x => (B (k + 1) x - B k x) i) p (volume.restrict U) := fun i =>
    (hB (k + 1) (Finset.mem_range.mp hk) i).sub (hB k (Finset.mem_range.mp hk).le i)
  have hm {f : Vec d → Vec d} (hf : ∀ i, MemLp (fun x => f x i) p (volume.restrict U)) :
      AEStronglyMeasurable (fun x => vecEuclideanNorm (f x))
        ((volume U)⁻¹ • volume.restrict U) :=
    (continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun i =>
        (hf i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable).smul_measure _
  have h0fin := momRatio_avgLpNorm_ne_top (f := B 0) hU (hB 0 (Nat.zero_le b))
  have hΔfin (k : ℕ) (hk : k ∈ Finset.range b) :=
    momRatio_avgLpNorm_ne_top (f := fun x => B (k + 1) x - B k x) hU (hΔ k hk)
  have hsum : (∑ k ∈ Finset.range b,
      avgLpNorm p U (fun x => vecEuclideanNorm (B (k + 1) x - B k x))) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr hΔfin
  have hmain : avgLpNorm p U (fun x => vecEuclideanNorm (B b x)) ≤
      avgLpNorm p U (fun x => vecEuclideanNorm (B 0 x)) +
        ∑ k ∈ Finset.range b,
          avgLpNorm p U (fun x => vecEuclideanNorm (B (k + 1) x - B k x)) := by
    unfold avgLpNorm
    have h1 : eLpNorm (fun x => vecEuclideanNorm (B b x)) p
          ((volume U)⁻¹ • volume.restrict U) ≤
        eLpNorm ((fun x => vecEuclideanNorm (B 0 x)) +
          ∑ k ∈ Finset.range b, fun x => vecEuclideanNorm (B (k + 1) x - B k x)) p
          ((volume U)⁻¹ • volume.restrict U) := by
      refine eLpNorm_mono_ae_real (hm (hB b le_rfl)) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Pi.add_apply, Finset.sum_apply]
      have htel : ∀ n, vecEuclideanNorm (B n x) ≤ vecEuclideanNorm (B 0 x) +
          ∑ k ∈ Finset.range n, vecEuclideanNorm (B (k + 1) x - B k x) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h := vecEuclideanNorm_add_le (B n x) (B (n + 1) x - B n x)
          rw [add_sub_cancel] at h
          rw [Finset.sum_range_succ]
          linarith only [h, ih]
      exact htel b
    refine h1.trans ((eLpNorm_add_le hp).trans (add_le_add le_rfl ?_))
    exact eLpNorm_sum_le hp
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h0fin, hsum⟩) hmain
  rwa [ENNReal.toReal_add h0fin hsum, ENNReal.toReal_sum hΔfin] at h

/-- **(e.mom.leaf)** (Section 14). There is `C(d)` such that, at every
sufficiently large base exponent: let `u = r₀(j + □̄₀)` be a cell of level `0`, let `a` satisfy
(A2) on `4u` with contrast at most `2`, let `b_{m_k} ∈ L^{2d}(4u)` for `k ≤ b`, and let the
continuous positive `ρ ∈ W^{1,2d}_loc` solve `∇·(aᵗ∇ρ + ρ b_{m_b}) = 0` weakly in `4u`. Then for
all `x, y ∈ 2.6u`,
`|log ρ x - log ρ y| ≤ C (1 + r₀‖b_{m_0}‖_{L̲^{2d}(4u)} + ∑_{k<b} r₀‖Δ_k‖_{L̲^{2d}(4u)})`. -/
theorem leaf_oscillation (hd : 3 ≤ d) :
    ∃ C : ℝ, ForHierarchyScales d fun _ _ S =>
    ∀ (b : ℕ) (j : Fin d → ℤ) (a : Vec d → Mat d) (bm : ℕ → Vec d → Vec d) (F : FieldPair d),
      let Q := cube (S.r 0 • latticePoint j) (4 * S.r 0)
      -- (A2) on `4u` and the drifts
      AEStronglyMeasurable a (volume.restrict Q) →
      (∀ᵐ x ∂volume.restrict Q, ∀ ξ : Vec d,
        vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
          vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ) →
      (∀ k ≤ b, ∀ i, MemLp (fun x => bm (S.m k) x i) (2 * d : ℕ) (volume.restrict Q)) →
      -- the density
      IsW1pLocWithGrad (2 * d : ℕ) F.rho F.drho → Continuous F.rho → (∀ x, 0 < F.rho x) →
      -- the physical equation on `4u`
      (∀ φ : WeakTestFunction Q,
        ∫ x in Q, vecDot (matVecMul (a x).transpose (F.drho x) + F.rho x • bm (S.m b) x)
          (fun i => φ.partialDeriv i x) = 0) →
      ∀ x ∈ cube (S.r 0 • latticePoint j) (2.6 * S.r 0),
      ∀ y ∈ cube (S.r 0 • latticePoint j) (2.6 * S.r 0),
        |Real.log (F.rho x) - Real.log (F.rho y)| ≤
          C * (1 +
            S.r 0 * (avgLpNorm (2 * d : ℕ) Q
              (fun z => vecEuclideanNorm (bm (S.m 0) z))).toReal +
            ∑ k ∈ Finset.range b, S.r 0 * (avgLpNorm (2 * d : ℕ) Q
              (fun z => vecEuclideanNorm (bm (S.m (k + 1)) z - bm (S.m k) z))).toReal) := by
  obtain ⟨CH, hCH⟩ := harnack_center hd
  refine ⟨(25 * d + 1) * (max CH 0 * (2 * d)), ?_⟩
  refine ForHierarchyScales.mono hCH ?_
  intro K α S hhar b j a bm F Q ha hab hbm hρ hcont hpos heq x hx y hy
  have hd0 : 0 < d := by omega
  set r : ℝ := S.r 0 with hr_def
  have hr : 0 < r := hierarchy_radius_pos S 0
  set c : Vec d := r • latticePoint j with hc
  have hQ0 : volume Q ≠ 0 := by
    rw [show volume Q = ENNReal.ofReal ((4 * r) ^ d) from
      momRatio_volume_cube c (by positivity)]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hp : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hbQ : ∀ i, MemLp (fun z => bm (S.m b) z i) (2 * d : ℕ) (volume.restrict Q) :=
    hbm b le_rfl
  have hbm' : AEStronglyMeasurable (fun z => vecEuclideanNorm (bm (S.m b) z))
      (volume.restrict Q) :=
    continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun i =>
        (hbQ i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hbfin := momRatio_avgLpNorm_ne_top (f := bm (S.m b)) hQ0 hbQ
  set X : ℝ := (avgLpNorm (2 * d : ℕ) Q
    (fun z => vecEuclideanNorm (bm (S.m b) z))).toReal with hX
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  -- the oscillation on one ball
  have hball : ∀ z ∈ cube c (2.6 * r), ∀ x' ∈ eBall z (r / 4 / 2), ∀ y' ∈ eBall z (r / 4 / 2),
      |Real.log (F.rho x') - Real.log (F.rho y')| ≤ max CH 0 * (2 * d * (1 + r * X)) := by
    intro z hz x' hx' y' hy'
    have hs : 0 < r / 4 := by positivity
    have h2s : 2 * (r / 4) = r / 2 := by ring
    have hr2 : 0 < r / 2 := half_pos hr
    have hsub : eBall z (r / 2) ⊆ Q := by
      intro w hw i _
      have h1 : |w i - z i| < r / 2 :=
        lt_of_le_of_lt (abs_apply_le_vecEuclideanNorm (w - z) i) hw
      rw [abs_lt] at h1
      have h2 := hz i (mem_univ i)
      rw [mem_Ioo] at h2 ⊢
      exact ⟨by linarith only [h1.1, h2.1, hr], by linarith only [h1.2, h2.2, hr]⟩
    have hUo : IsOpen (eBall z (r / 2)) := by
      rw [← harnack_euclideanBall_eq_eBall hr2]
      exact isOpen_euclideanBall _ _
    have hsubK : eBall z (r / 2) ⊆ euclideanClosedBall z (r / 2) := by
      rw [← harnack_euclideanBall_eq_eBall hr2]
      exact euclideanBall_subset_euclideanClosedBall _ _
    have hKc := isCompact_euclideanClosedBall z hr2.le
    have hmono : volume.restrict (eBall z (r / 2)) ≤ volume.restrict Q :=
      Measure.restrict_mono_set volume hsub
    have habU : ∀ᵐ w ∂volume.restrict (eBall z (r / 2)), ∀ ξ : Vec d,
        vecNormSq ξ ≤ vecDot ξ (matVecMul (a w) ξ) ∧
          vecEuclideanNorm (matVecMul (a w) ξ) ≤ 2 * vecEuclideanNorm ξ := ae_mono hmono hab
    have hDρ : ∀ i, MemLp (fun w => F.drho w i) 2 (volume.restrict (eBall z (r / 2))) := by
      intro i
      have : IsFiniteMeasure (volume.restrict (eBall z (r / 2))) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact (momRatio_volume_eBall_ne_top z hr2).lt_top⟩
      refine ((hρ.2.2 _ hKc i).mono_measure
        (Measure.restrict_mono_set volume hsubK)).mono_exponent ?_
      exact_mod_cast (show 2 ≤ 2 * d by omega)
    have heqU : ∀ φ : WeakTestFunction (eBall z (r / 2)),
        ∫ w in eBall z (r / 2),
          vecDot (matVecMul (a w).transpose (F.drho w) + F.rho w • bm (S.m b) w)
            (fun i => φ.partialDeriv i w) = 0 := by
      intro φ
      let ψ : WeakTestFunction Q :=
        ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hsub⟩
      have h := heq ψ
      have hQm : MeasurableSet Q :=
        (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).measurableSet
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQm hsub] at h
      · exact h
      intro w hw
      have h0 : ∀ i, ψ.partialDeriv i w = 0 := fun i =>
        image_eq_zero_of_notMem_tsupport (fun hw' =>
          hw.2 (φ.tsupport_subset (tsupport_fderiv_apply_subset ℝ (basisVec i) hw')))
      simp only [vecDot, h0, mul_zero, Finset.sum_const_zero]
    set N : ℝ := 4 * Real.sqrt d * X with hN
    have hN0 : 0 ≤ N := mul_nonneg (by positivity) hX0
    have hNb : avgLpNorm (2 * d : ℕ) (eBall z (r / 2))
        (fun w => vecEuclideanNorm (bm (S.m b) w)) ≤ ENNReal.ofReal N := by
      refine (momRatio_leaf_norm_ball hd0 hr hsub hbm' hbfin).trans_eq ?_
      rw [hN, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 * Real.sqrt d by positivity), hX,
        ENNReal.ofReal_toReal hbfin]
    have hosc := momRatio_harnack_osc hd (HarnackAt.mono_const hhar (le_max_left CH 0))
      (harnack_isAdmissibleHierarchy_empty S 8) (x₀ := z) hs (by simp) one_pos le_rfl
      (a := a) (b := bm (S.m b)) (v := F.rho) (Dv := F.drho) (M := 2) (N := N)
    rw [h2s] at hosc
    have h := hosc (ha.mono_measure hmono) zero_le_two
      (habU.mono fun w hw ξ => (hw ξ).2)
      (habU.mono fun w hw ξ => by simpa only [one_mul] using (hw ξ).1)
      (habU.mono fun w hw _ => ⟨fun ξ => (hw ξ).2, fun ξ =>
        le_trans (by linarith only [vecNormSq_nonneg ξ]) (hw ξ).1⟩)
      (fun i => (hbQ i).mono_measure hmono) hcont hpos
      (hρ.2.1.restrict hUo (subset_univ _)) hDρ heqU hN0 hNb x' hx' y' hy'
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right CH 0))
    rw [Real.one_rpow, Real.sqrt_one, inv_one, one_mul, one_mul]
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hsd : Real.sqrt d ≤ d := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
      exact le_self_pow₀ (by linarith only [hd']) two_ne_zero
    have hrX : 0 ≤ r * X := mul_nonneg hr.le hX0
    have e : r / 4 * N = Real.sqrt d * (r * X) := by
      rw [hN]
      ring
    have h1 := mul_le_mul_of_nonneg_right hsd hrX
    have h2 : (3 : ℝ) * (r * X) ≤ d * (r * X) := mul_le_mul_of_nonneg_right hd' hrX
    rw [e]
    linarith only [h1, h2, hd']
  have hchain := momRatio_chain_cube hd0 (c := c) (R := 2.6 * r) (t := r / 4 / 2)
    (by positivity) (by linarith only [hr]) hball x hx y hy
  refine hchain.trans ?_
  -- the telescoping of the drift
  have htel := momRatio_norm_telescope (U := Q) hQ0 hp (B := fun k => bm (S.m k)) (b := b) hbm
  have hsum : r * X ≤ r * (avgLpNorm (2 * d : ℕ) Q
        (fun z => vecEuclideanNorm (bm (S.m 0) z))).toReal +
      ∑ k ∈ Finset.range b, r * (avgLpNorm (2 * d : ℕ) Q
        (fun z => vecEuclideanNorm (bm (S.m (k + 1)) z - bm (S.m k) z))).toReal := by
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left htel hr.le
  have hC : 0 ≤ (25 * (d : ℝ) + 1) * (max CH 0 * (2 * d)) :=
    mul_nonneg (by positivity) (mul_nonneg (le_max_right CH 0) (by positivity))
  have e : (25 * (d : ℝ) + 1) * (max CH 0 * (2 * d * (1 + r * X))) =
      (25 * d + 1) * (max CH 0 * (2 * d)) * (1 + r * X) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hC
  linarith only [hsum]

end IsotropicDrift.Construction

end
