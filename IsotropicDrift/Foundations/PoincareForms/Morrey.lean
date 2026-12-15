/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Foundations.PoincareForms.Domains
public import PDEFoundation.Sobolev.W1p.Local
public import PDEFoundation.Sobolev.Mean
public import PDEFoundation.Regularity.Holder
import IsotropicDrift.Foundations.Scaling.MorreyBall
import IsotropicDrift.Foundations.Scaling.MorreyCube
import IsotropicDrift.Foundations.Scaling.HolderNorm

/-! # Morrey's inequality on balls and cubes

For `p > d`, a `W^{1,p}` function on a ball or cube has a continuous representative
`v` with `[v]_{C^{0,1-d/p}} ≤ C ‖∇u‖_{L^p} = C R^{d/p} ‖∇u‖_{L̲^p}`; hence the
oscillation and the deviation from the mean are at most `C R ‖∇u‖_{L̲^p}`
(Section 15). With `p = 2d` the exponent is `1/2`. Functions of
`W^{1,p}_loc`, `p > d`, have a continuous representative, hence are locally
bounded (Section 6).

The ball and cube estimates wrap `Foundations.Scaling.exists_holder_on_ball_of_w1p`
and `Foundations.Scaling.exists_holder_on_cube_of_w1p`; the local statement glues
them with `Foundations.Scaling.exists_ae_eq_of_continuous_representatives`.
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- A Euclidean Hölder bound with positive exponent gives continuity. -/
theorem continuousOn_of_euclideanHolderSeminormLE {U : Set (Vec d)} {v : Vec d → ℝ}
    {α M : ℝ} (hα : 0 < α) (h : EuclideanHolderSeminormLE U v α M) : ContinuousOn v U := by
  intro x hx
  have hc : Continuous fun y : Vec d => M * vecEuclideanNorm (x - y) ^ α :=
    continuous_const.mul ((continuous_vecEuclideanNorm.comp
      (continuous_const.sub continuous_id)).rpow_const fun _ => Or.inr hα.le)
  have h0 : Filter.Tendsto (fun y : Vec d => M * vecEuclideanNorm (x - y) ^ α)
      (nhdsWithin x U) (nhds 0) := by
    have := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := U))
    rwa [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, Real.zero_rpow hα.ne',
      mul_zero] at this
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact h x hx y hy

/-- A Euclidean Hölder bound controls the paper's Hölder seminorm. -/
theorem holderSeminorm_le_of_euclidean {U : Set (Vec d)} {v : Vec d → ℝ}
    {α M : ℝ} (h : EuclideanHolderSeminormLE U v α M) :
    holderSeminorm U α v ≤ ENNReal.ofReal M := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hxy => ENNReal.ofReal_le_ofReal ?_
  have hpos : 0 < vecEuclideanNorm (x - y) :=
    lt_of_le_of_ne (vecEuclideanNorm_nonneg _)
      (Ne.symm fun hz => hxy (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp hz)))
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hpos α)).mpr (h x hx y hy)

private theorem morrey_exponent_pos {p : ℝ} (hp : (d : ℝ) < p) : 0 < 1 - (d : ℝ) / p := by
  have h : 0 < p := (Nat.cast_nonneg d).trans_lt hp
  exact sub_pos.mpr ((div_lt_one h).mpr hp)

private theorem norm_eq_rpow_mul_avg {U : Set (Vec d)} {R p : ℝ} (hR : 0 < R) (hp : 0 < p)
    {K : ℝ} (hK : 0 ≤ K) (hvol : volume U = ENNReal.ofReal K * ENNReal.ofReal (R ^ d))
    (hK0 : 0 < K) (f : Vec d → ℝ) :
    (eLpNorm f (ENNReal.ofReal p) (volume.restrict U)).toReal =
      K ^ (1 / p) * R ^ ((d : ℝ) / p) * (avgLpNorm (ENNReal.ofReal p) U f).toReal := by
  have hV : volume U = ENNReal.ofReal (K * R ^ d) := by
    rw [hvol, ENNReal.ofReal_mul hK]
  have hpos : 0 < K * R ^ d := mul_pos hK0 (pow_pos hR d)
  have h := eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn (U := U)
    (by rw [hV]; exact ENNReal.ofReal_pos.mpr hpos) (by rw [hV]; exact ENNReal.ofReal_lt_top)
    (ENNReal.ofReal p) f
  change eLpNorm f _ (volume.restrict U) = _ * avgLpNorm _ U f at h
  rw [h, ENNReal.toReal_mul, hV, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hpos.le,
    one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,
    Real.mul_rpow hK (pow_nonneg hR.le d), ← Real.rpow_natCast R d, ← Real.rpow_mul hR.le,
    one_div, div_eq_mul_inv]

/-- Morrey on a Euclidean ball: continuous representative and Hölder seminorm
with the plain gradient norm. -/
theorem exists_morrey_ball (hd : 2 ≤ d) {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (euclideanBall c R) (ENNReal.ofReal p),
        ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (euclideanBall c R)] u.toFun ∧
          ContinuousOn v (euclideanBall c R) ∧
          EuclideanHolderSeminormLE (euclideanBall c R) v (1 - d / p)
            (C * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
              (volume.restrict (euclideanBall c R))).toReal) := by
  obtain ⟨C, hC, h⟩ := Scaling.exists_holder_on_ball_of_w1p hd hp
  refine ⟨C, hC, fun c R hR u => ?_⟩
  obtain ⟨v, hv, hH⟩ := h c R hR u
  exact ⟨v, hv, continuousOn_of_euclideanHolderSeminormLE (morrey_exponent_pos hp) hH, hH⟩

/-- Morrey on a cube of side `R`: continuous representative and Hölder seminorm
with the plain gradient norm. -/
theorem exists_morrey_cube (hd : 2 ≤ d) {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (cube c R) (ENNReal.ofReal p),
        ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (cube c R)] u.toFun ∧
          ContinuousOn v (cube c R) ∧
          EuclideanHolderSeminormLE (cube c R) v (1 - d / p)
            (C * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
              (volume.restrict (cube c R))).toReal) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  obtain ⟨C, hC, h⟩ := Scaling.exists_holder_on_cube_of_w1p (n := n) hp
  refine ⟨C, hC, fun c R hR u => ?_⟩
  obtain ⟨v, hv, hH⟩ := h c R hR u
  exact ⟨v, hv, continuousOn_of_euclideanHolderSeminormLE (morrey_exponent_pos hp) hH, hH⟩

/-- Morrey on a cube in the paper's normalization:
`[v]_{C^{0,1-d/p}(Q)} ≤ C R^{d/p} ‖∇u‖_{L̲^p(Q)}`, together with the oscillation
bound and the bound on the deviation from the mean, both `≤ C R ‖∇u‖_{L̲^p(Q)}`. -/
theorem exists_morrey_cube_avg (hd : 2 ≤ d) {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (cube c R) (ENNReal.ofReal p),
        ∀ G : ℝ, G = (avgLpNorm (ENNReal.ofReal p) (cube c R)
          (fun x => vecEuclideanNorm (u.grad x))).toReal →
        ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (cube c R)] u.toFun ∧
          ContinuousOn v (cube c R) ∧
          holderSeminorm (cube c R) (1 - d / p) v ≤
            ENNReal.ofReal (C * R ^ ((d : ℝ) / p) * G) ∧
          (∀ x ∈ cube c R, ∀ y ∈ cube c R, |v x - v y| ≤ C * R * G) ∧
          (∀ x ∈ cube c R, |v x - integralAverage (cube c R) u.toFun| ≤ C * R * G) := by
  obtain ⟨C, hC, h⟩ := exists_morrey_cube hd hp
  have hp0 : 0 < p := (Nat.cast_nonneg d).trans_lt hp
  have hα := morrey_exponent_pos hp
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.sqrt d ^ (1 - (d : ℝ) / p) := ⟨_, rfl⟩
  have hL : 0 < L := hLdef ▸ Real.rpow_pos_of_pos hs _
  refine ⟨max C (C * L), lt_max_of_lt_left hC, fun c R hR u => ?_⟩
  intro G hGdef
  obtain ⟨v, hv, hcont, hH⟩ := h c R hR u
  have hG : 0 ≤ G := hGdef ▸ ENNReal.toReal_nonneg
  have hnorm : (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
      (volume.restrict (cube c R))).toReal = R ^ ((d : ℝ) / p) * G := by
    have := norm_eq_rpow_mul_avg (U := cube c R) hR hp0 zero_le_one
      (by rw [volume_cube c hR, ENNReal.ofReal_one, one_mul]) one_pos
      (fun x => vecEuclideanNorm (u.grad x))
    rw [Real.one_rpow, one_mul] at this
    rwa [hGdef]
  rw [hnorm] at hH
  have hosc : ∀ x ∈ cube c R, ∀ y ∈ cube c R, |v x - v y| ≤ max C (C * L) * R * G := by
    intro x hx y hy
    have hxy : vecEuclideanNorm (x - y) ≤ Real.sqrt d * R :=
      hasEuclideanDiameterLE_cube c hR hx hy
    have hpow : vecEuclideanNorm (x - y) ^ (1 - (d : ℝ) / p) ≤
        L * R ^ (1 - (d : ℝ) / p) := by
      refine (Real.rpow_le_rpow (vecEuclideanNorm_nonneg _) hxy hα.le).trans_eq ?_
      rw [Real.mul_rpow hs.le hR.le, hLdef]
    have hRR : R ^ ((d : ℝ) / p) * R ^ (1 - (d : ℝ) / p) = R := by
      rw [← Real.rpow_add hR, show (d : ℝ) / p + (1 - d / p) = 1 by ring, Real.rpow_one]
    have hA : 0 ≤ C * (R ^ ((d : ℝ) / p) * G) :=
      mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg hR.le _) hG)
    calc |v x - v y|
        ≤ C * (R ^ ((d : ℝ) / p) * G) *
            vecEuclideanNorm (x - y) ^ (1 - (d : ℝ) / p) := hH x hx y hy
      _ ≤ C * (R ^ ((d : ℝ) / p) * G) * (L * R ^ (1 - (d : ℝ) / p)) :=
          mul_le_mul_of_nonneg_left hpow hA
      _ = (C * L) * (R ^ ((d : ℝ) / p) * R ^ (1 - (d : ℝ) / p)) * G := by ring
      _ = (C * L) * R * G := by rw [hRR]
      _ ≤ max C (C * L) * R * G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le) hG
  refine ⟨v, hv, hcont, ?_, hosc, fun x hx => ?_⟩
  · refine holderSeminorm_le_of_euclidean (hH.mono_const ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (Real.rpow_nonneg hR.le _) hG)
  · let μ := volume.restrict (cube c R)
    have hfin : IsFiniteMeasure μ :=
      isFiniteMeasure_restrict.mpr (volume_cube_lt_top c hR).ne
    have hV : 0 < (volume (cube c R)).toReal :=
      ENNReal.toReal_pos (volume_cube_pos c hR).ne' (volume_cube_lt_top c hR).ne
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      exact ENNReal.one_le_ofReal.mpr (hd1.trans hp.le)
    have hvi : Integrable v μ := (u.memLp.integrable h1).congr hv.symm
    have hav : integralAverage (cube c R) u.toFun =
        (volume (cube c R)).toReal⁻¹ * ∫ y, v y ∂μ := by
      rw [integralAverage, integral_congr_ae hv]
    have hsub : v x - integralAverage (cube c R) u.toFun =
        (volume (cube c R)).toReal⁻¹ * ∫ y, (v x - v y) ∂μ := by
      rw [hav, integral_sub (integrable_const _) hvi, integral_const, smul_eq_mul,
        measureReal_def, Measure.restrict_apply_univ, mul_sub,
        inv_mul_cancel_left₀ hV.ne']
    have hbound : ‖∫ y, (v x - v y) ∂μ‖ ≤
        max C (C * L) * R * G * (volume (cube c R)).toReal := by
      have := norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun y => v x - v y) (C := max C (C * L) * R * G) (by
          filter_upwards [ae_restrict_mem (isOpen_cube c R).measurableSet] with y hy
          exact hosc x hx y hy)
      rwa [measureReal_def, Measure.restrict_apply_univ] at this
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hV), ← div_eq_inv_mul, div_le_iff₀ hV]
    exact hbound

/-- Morrey on a ball in underlined norms: `[v]_{C^{0,1-d/p}(B)} ≤ C R^{d/p}
‖∇u‖_{L̲^p(B)}`. -/
theorem exists_morrey_ball_avg (hd : 2 ≤ d) {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (euclideanBall c R) (ENNReal.ofReal p),
        ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (euclideanBall c R)] u.toFun ∧
          ContinuousOn v (euclideanBall c R) ∧
          holderSeminorm (euclideanBall c R) (1 - d / p) v ≤
            ENNReal.ofReal (C * R ^ ((d : ℝ) / p) *
              (avgLpNorm (ENNReal.ofReal p) (euclideanBall c R)
                (fun x => vecEuclideanNorm (u.grad x))).toReal) := by
  obtain ⟨C, hC, h⟩ := exists_morrey_ball hd hp
  have hp0 : 0 < p := (Nat.cast_nonneg d).trans_lt hp
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (volume (euclideanBall (0 : Vec d) 1)).toReal := ⟨_, rfl⟩
  have hK : 0 < K := hKdef ▸ volume_euclideanBall_toReal_pos 0 one_pos
  refine ⟨C * K ^ (1 / p), mul_pos hC (Real.rpow_pos_of_pos hK _), fun c R hR u => ?_⟩
  obtain ⟨v, hv, hcont, hH⟩ := h c R hR u
  have hvol : volume (euclideanBall c R) = ENNReal.ofReal K * ENNReal.ofReal (R ^ d) := by
    have hfin := volume_euclideanBall_lt_top' (0 : Vec d) one_pos
    have haff := Scaling.volume_affineDomain c hR (euclideanBall (0 : Vec d) 1)
    rw [show Scaling.affineDomain c R (euclideanBall (0 : Vec d) 1) = euclideanBall c R from
      (euclideanBall_eq_translateSet_smul_unit_of_pos c hR).symm] at haff
    rw [haff, hKdef, ENNReal.ofReal_toReal hfin.ne, mul_comm]
  have hnorm := norm_eq_rpow_mul_avg (U := euclideanBall c R) hR hp0 hK.le hvol hK
    (fun x => vecEuclideanNorm (u.grad x))
  rw [hnorm] at hH
  refine ⟨v, hv, hcont, ?_⟩
  exact holderSeminorm_le_of_euclidean (hH.mono_const (le_of_eq (by ring)))

/-- The printed case `p = 2d`: exponent `1/2`, on cubes. -/
theorem exists_morrey_cube_two_mul (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (cube c R) (ENNReal.ofReal (2 * d)),
        ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (cube c R)] u.toFun ∧
          ContinuousOn v (cube c R) ∧
          EuclideanHolderSeminormLE (cube c R) v (1 / 2)
            (C * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal (2 * d))
              (volume.restrict (cube c R))).toReal) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hexp : 1 - (d : ℝ) / (2 * d) = 1 / 2 := by
    field_simp
    ring
  have h := exists_morrey_cube hd (p := 2 * d) (by linarith)
  rwa [hexp] at h

/-- The printed case `p = 2d`: exponent `1/2`, on balls. -/
theorem exists_morrey_ball_two_mul (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (euclideanBall c R) (ENNReal.ofReal (2 * d)),
        ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (euclideanBall c R)] u.toFun ∧
          ContinuousOn v (euclideanBall c R) ∧
          EuclideanHolderSeminormLE (euclideanBall c R) v (1 / 2)
            (C * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal (2 * d))
              (volume.restrict (euclideanBall c R))).toReal) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hexp : 1 - (d : ℝ) / (2 * d) = 1 / 2 := by
    field_simp
    ring
  have h := exists_morrey_ball hd (p := 2 * d) (by linarith)
  rwa [hexp] at h

/-- A `W^{1,p}_loc` function with `p > d` on an open set has a representative
which is continuous on the set. -/
theorem exists_continuousOn_of_w1pLoc (hd : 2 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {V : Set (Vec d)} (hV : IsOpen V) {u : Vec d → ℝ}
    (hu : W1pLoc V (ENNReal.ofReal p) u) :
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict V] u ∧ ContinuousOn v V := by
  obtain ⟨C, _, h⟩ := exists_morrey_ball hd hp
  have hloc (x : V) : ∃ r : ℝ, 0 < r ∧ closure (euclideanBall x.1 r) ⊆ V := by
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds x.2)
    refine ⟨ε, hε, (closure_minimal ?_ Metric.isClosed_closedBall).trans hball⟩
    exact (euclideanBall_subset_supBall hε).trans Metric.ball_subset_closedBall
  choose r hr hrV using hloc
  have hrep (x : V) : ∃ f : Vec d → ℝ,
      ContinuousOn f (euclideanBall x.1 (r x)) ∧
        f =ᵐ[volume.restrict (euclideanBall x.1 (r x))] u := by
    have hcomp : IsCompact (closure (euclideanBall x.1 (r x))) := by
      refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
      exact (Metric.isBounded_ball.subset (euclideanBall_subset_supBall (hr x))).closure
    obtain ⟨w, hw⟩ := hu _ (isOpen_euclideanBall x.1 (r x)) hcomp (hrV x)
    obtain ⟨f, hf, hfc, _⟩ := h x.1 (r x) (hr x) w
    exact ⟨f, hfc, hf.trans hw⟩
  choose f hfc hfae using hrep
  obtain ⟨v, hv, hEq⟩ := Scaling.exists_ae_eq_of_continuous_representatives
    (V := fun x : V => euclideanBall x.1 (r x)) (f := f)
    (fun x => isOpen_euclideanBall _ _) (fun x => center_mem_euclideanBall _ (hr x))
    (fun x => subset_closure.trans (hrV x)) hfc hfae
  refine ⟨v, hv, fun x hx => ?_⟩
  let i : V := ⟨x, hx⟩
  have hmem : euclideanBall i.1 (r i) ∈ nhds x :=
    (isOpen_euclideanBall _ _).mem_nhds (center_mem_euclideanBall _ (hr i))
  exact (((hfc i).continuousAt hmem).congr
    ((hEq i).eventuallyEq_of_mem hmem).symm).continuousWithinAt

/-- Local boundedness of `W^{1,p}_loc`, `p > d`: the continuous representative is
bounded on every compact subset. -/
theorem exists_locallyBounded_of_w1pLoc (hd : 2 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {V : Set (Vec d)} (hV : IsOpen V) {u : Vec d → ℝ}
    (hu : W1pLoc V (ENNReal.ofReal p) u) :
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict V] u ∧ ContinuousOn v V ∧
      ∀ K : Set (Vec d), IsCompact K → K ⊆ V → ∃ M : ℝ, ∀ x ∈ K, |v x| ≤ M := by
  obtain ⟨v, hv, hc⟩ := exists_continuousOn_of_w1pLoc hd hp hV hu
  refine ⟨v, hv, hc, fun K hK hKV => ?_⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono hKV)
  exact ⟨M, fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx⟩

end IsotropicDrift.Foundations.PoincareForms

end
