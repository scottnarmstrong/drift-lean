/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Cover.Geometry
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
import IsotropicDrift.Foundations.DriftLimit.CubeNorm
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The residual of the stage data off `B_*`

The fourth bound of `t.structure`(ii) (Section 15): the residual `e_N` is bounded on
the tiles of side `r_N` by (H4)(b), and the drift increments beyond level `m_N` by clause (a)
of the cover events.
-/

@[expose] public section

open Finset MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction IsotropicDrift.DriftLimit

variable {d : ℕ}

/-- A bound on every tile bounds the normalized `L^{2d}` norm on the tiled cube. -/
theorem avgLpNorm_le_of_tiles (hd : 0 < d) (z : Fin d → ℤ) (l q : ℕ)
    {g : PDE.Vec d → ℝ}
    (hg : AEStronglyMeasurable g
      (volume.restrict (cube (latticePoint z) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ l))))
    {M : ℝ≥0∞}
    (h : ∀ j : Fin d → Fin (2 * q + 1),
      avgLpNorm (2 * d : ℕ) (cube (latticePoint (tileCenter z l q j)) (3 ^ l)) g ≤ M) :
    avgLpNorm (2 * d : ℕ) (cube (latticePoint z) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ l)) g ≤ M := by
  set N := 2 * q + 1 with hN
  set S : ℝ := (3 : ℝ) ^ l with hS
  set R : ℝ := (N : ℝ) * S with hRdef
  set U := cube (latticePoint z) R with hU
  let V := fun j : Fin d → Fin N => cube (latticePoint (tileCenter z l q j)) S
  have hS0 : 0 < S := by positivity
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hR0 : 0 < R := mul_pos hN0 hS0
  have h0 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := exponent_ne_zero hd
  have htop : ((2 * d : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  set e : ℝ := (((2 * d : ℕ) : ℝ≥0∞)).toReal with he
  have he0 : 0 < e := ENNReal.toReal_pos h0 htop
  have hcover : U ≤ᵐ[volume] ⋃ j, V j := cube_ae_le_tiles z l q
  have hgV : AEStronglyMeasurable g (volume.restrict (⋃ j, V j)) := by
    refine AEStronglyMeasurable.iUnion fun j => ?_
    by_cases hj : V j ⊆ U
    · exact hg.mono_measure (Measure.restrict_mono_set _ hj)
    refine absurd ?_ hj
    intro x hx i _
    have hxi := hx i (mem_univ _)
    have hjN : ((j i : ℕ) : ℝ) + 1 ≤ N := by
      exact_mod_cast Nat.succ_le_of_lt (j i).isLt
    have hj0 : (0 : ℝ) ≤ ((j i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc : latticePoint (tileCenter z l q j) i =
        latticePoint z i + (((j i : ℕ) : ℝ) - q) * S := by
      simp only [latticePoint, tileCenter, Int.cast_add, Int.cast_sub, Int.cast_mul,
        Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, S]
    have hNq : (N : ℝ) = 2 * (q : ℝ) + 1 := by
      rw [hN]
      push_cast
      ring
    simp only [Set.mem_Ioo] at hxi ⊢
    rw [hc] at hxi
    have h1 := mul_nonneg hj0 hS0.le
    have h2 := mul_le_mul_of_nonneg_right hjN hS0.le
    rw [hRdef]
    constructor
    · rw [hNq]
      linarith only [hxi.1, h1]
    · rw [hNq] at h2 ⊢
      linarith only [hxi.2, h2]
  have hnorm (j : Fin d → Fin N) :
      eLpNorm g (2 * d : ℕ) (volume.restrict (V j)) ≤
        ENNReal.ofReal (S ^ (1 / 2 : ℝ)) * M := by
    rw [restrict_eLpNorm_cube_eq hd _ hS0]
    exact mul_le_mul_right (h j) _
  have hpow (j : Fin d → Fin N) :
      (∫⁻ x in V j, ‖g x‖ₑ ^ e) ≤ (ENNReal.ofReal (S ^ (1 / 2 : ℝ)) * M) ^ e := by
    have hm : AEStronglyMeasurable g (volume.restrict (V j)) :=
      hgV.mono_measure (Measure.restrict_mono_set _ (subset_iUnion V j))
    have h1 := ENNReal.rpow_le_rpow (hnorm j) he0.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 htop hm, ← he, ← ENNReal.rpow_mul,
      one_div_mul_cancel he0.ne', ENNReal.rpow_one] at h1
    exact h1
  have hmain : (∫⁻ x in U, ‖g x‖ₑ ^ e) ≤ (ENNReal.ofReal (R ^ (1 / 2 : ℝ)) * M) ^ e := by
    calc
      (∫⁻ x in U, ‖g x‖ₑ ^ e) ≤ ∫⁻ x in ⋃ j, V j, ‖g x‖ₑ ^ e :=
        lintegral_mono' (Measure.restrict_mono_ae hcover) le_rfl
      _ ≤ ∑' j, ∫⁻ x in V j, ‖g x‖ₑ ^ e := lintegral_iUnion_le _ _
      _ ≤ ∑' _j : Fin d → Fin N, (ENNReal.ofReal (S ^ (1 / 2 : ℝ)) * M) ^ e :=
        ENNReal.tsum_le_tsum hpow
      _ = ((N : ℝ≥0∞) ^ d) * (ENNReal.ofReal (S ^ (1 / 2 : ℝ)) * M) ^ e := by
        rw [tsum_fintype, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ = _ := by
        have hed : e = 2 * (d : ℝ) := exponent_toReal d
        have hd2 : (1 / 2 : ℝ) * e = (d : ℝ) := by
          rw [hed]
          ring
        rw [ENNReal.mul_rpow_of_nonneg _ _ he0.le, ENNReal.mul_rpow_of_nonneg _ _ he0.le,
          ← mul_assoc]
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hS0.le _) he0.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR0.le _) he0.le,
          ← Real.rpow_mul hS0.le, ← Real.rpow_mul hR0.le, hd2, Real.rpow_natCast,
          Real.rpow_natCast, hRdef, mul_pow, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow hN0.le, ENNReal.ofReal_natCast]
  have hfinal : eLpNorm g (2 * d : ℕ) (volume.restrict U) ≤
      ENNReal.ofReal (R ^ (1 / 2 : ℝ)) * M := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 htop hg, ← he]
    have h := ENNReal.rpow_le_rpow hmain (show 0 ≤ 1 / e by positivity)
    rwa [← ENNReal.rpow_mul (ENNReal.ofReal (R ^ (1 / 2 : ℝ)) * M),
      mul_one_div_cancel he0.ne', ENNReal.rpow_one] at h
  rw [restrict_eLpNorm_cube_eq hd _ hR0] at hfinal
  have hpos : ENNReal.ofReal (R ^ (1 / 2 : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR0 _)).ne'
  exact (ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top).mp hfinal

/-- `Σ_{j<J} (j+1) 3^{-j/2} ≤ 25/4`. -/
private theorem sum_succ_mul_geometric_le (J : ℕ) :
    ∑ j ∈ range J, ((j : ℝ) + 1) * ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j ≤ 7 := by
  set q : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ)) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q ≤ 3 / 5 := by
    have h2 : q ^ 2 = 1 / 3 := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by push_cast; ring, Real.rpow_neg_one]
      norm_num
    refine (pow_le_pow_iff_left₀ hq0 (by norm_num) (two_ne_zero)).mp ?_
    rw [h2]
    norm_num
  have hb : ∑ j ∈ range J, ((j : ℝ) + 1) * q ^ j ≤
      ∑ j ∈ range J, ((j : ℝ) + 1) * (3 / 5 : ℝ) ^ j :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq1 j)
      (by positivity)
  have hn : ‖(3 / 5 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (by norm_num)]
    norm_num
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_geometric_of_norm_lt_one hn
  have h3 : HasSum (fun j : ℕ => ((j : ℝ) + 1) * (3 / 5 : ℝ) ^ j) (25 / 4) := by
    have h := h1.add h2
    have heq : (3 / 5 : ℝ) / (1 - 3 / 5) ^ 2 + (1 - 3 / 5)⁻¹ = 25 / 4 := by norm_num
    rw [heq] at h
    simpa only [add_mul, one_mul] using h
  have h4 := h3.summable.sum_le_tsum (range J) (fun j _ => by positivity)
  rw [h3.tsum_eq] at h4
  linarith only [hb, h4]

variable {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
variable {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {run : Run d} {bad : Set Ω}

/-- The increments beyond level `m_N` on `□_m` (Section 15). -/
private theorem avg_increment_le (Dat : IsCoverData p kit P run a bs bad) (hd : 0 < d)
    (hη : 0 < p.η) {D : ℝ} {m : ℕ} (hR : AtRadius p.S D m) {ω : Ω}
    (hinc : ∀ l, p.S.m (stageOf p.S (D / 2)) ≤ l → ∀ k ∈ levelIdx d D l,
      driftCubeNorm (levelPoint l k) l (increment bs (l + 1) ω) ≤
        ENNReal.ofReal (incLevel p.η p.α D l))
    (j : ℕ) :
    avgLpNorm (2 * d : ℕ) (cube 0 ((3 : ℝ) ^ m))
        (fun x => PDE.vecEuclideanNorm
          (increment bs (p.S.m (p.S.stage m) + j + 1) ω x)) ≤
      ENNReal.ofReal (6 * ((p.S.m (p.S.stage m) : ℝ) + 1) * (Real.log D) ^ 2 * p.η *
        (3 : ℝ) ^ (-(p.α * p.S.m (p.S.stage m))) *
          (((j : ℝ) + 1) * ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j)) := by
  set mN := p.S.m (p.S.stage m) with hmN
  set l := mN + j with hl
  have hα : 1 < p.α := p.S.one_lt_alpha
  have hle : p.S.m (stageOf p.S (D / 2)) ≤ l :=
    (m_mono p.S hR.from_stage).trans (Nat.le_add_right _ _)
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity : (0 : ℝ) < 3 ^ m) hR.upper
  have hmNm : mN ≤ m := hR.m_le
  have hlat0 : latticePoint (0 : Fin d → ℤ) = (0 : PDE.Vec d) := by
    funext i
    simp only [latticePoint, Pi.zero_apply, Int.cast_zero]
  have hinc0 : 0 ≤ incLevel p.η p.α D l := by
    unfold incLevel
    have : 0 ≤ (3 : ℝ) ^ (-(p.α * l)) := Real.rpow_nonneg (by norm_num) _
    positivity
  have hmeas : AEStronglyMeasurable
      (fun x => PDE.vecEuclideanNorm (increment bs (l + 1) ω x))
      (volume.restrict (cube 0 ((3 : ℝ) ^ m))) := by
    have h : Measurable (increment bs (l + 1) ω) :=
      (measurable_increment Dat.env.2 (l + 1)).comp measurable_prodMk_left
    exact (PDE.measurable_vecEuclideanNorm.comp h).aestronglyMeasurable
  -- the bound with the volume factor
  have hmain : avgLpNorm (2 * d : ℕ) (cube 0 ((3 : ℝ) ^ m))
      (fun x => PDE.vecEuclideanNorm (increment bs (l + 1) ω x)) ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((j : ℝ) / 2) * incLevel p.η p.α D l) := by
    have hfac : (1 : ℝ) ≤ (3 : ℝ) ^ ((j : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    by_cases hlm : l ≤ m
    · obtain ⟨q, hq⟩ : Odd (3 ^ (m - l)) := (show Odd (3 : ℕ) from ⟨1, by decide⟩).pow
      have hside : (((2 * q + 1 : ℕ) : ℝ) * 3 ^ l) = (3 : ℝ) ^ m := by
        rw [← hq, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hlm]
      have h := avgLpNorm_le_of_tiles (d := d) hd 0 l q
        (g := fun x => PDE.vecEuclideanNorm (increment bs (l + 1) ω x))
        (by rw [hside, hlat0]; exact hmeas)
        (M := ENNReal.ofReal (incLevel p.η p.α D l)) (fun i => by
          let k : Fin d → ℤ := fun c => ((i c : ℕ) : ℤ) - q
          have hpt : tileCenter 0 l q i = levelPoint l k := by
            funext c
            simp only [tileCenter, levelPoint, k, Pi.zero_apply, zero_add]
            ring
          have hk : k ∈ levelIdx d D l := by
            refine mem_levelIdx ?_
            have h3 : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
            refine ⟨latticePoint (levelPoint l k), fun c _ => ?_, fun c _ => ?_⟩
            · simp only [Set.mem_Ioo]
              exact ⟨by linarith only [h3], by linarith only [h3]⟩
            · have hic : ((i c : ℕ) : ℝ) ≤ 2 * q := by
                have : (i c : ℕ) ≤ 2 * q := Nat.le_of_lt_succ (i c).isLt
                exact_mod_cast this
              have hi0 : (0 : ℝ) ≤ ((i c : ℕ) : ℝ) := Nat.cast_nonneg _
              have hval : latticePoint (levelPoint l k) c =
                  (3 : ℝ) ^ l * (((i c : ℕ) : ℝ) - q) := by
                simp only [latticePoint, levelPoint, k, Int.cast_mul, Int.cast_pow,
                  Int.cast_ofNat, Int.cast_sub, Int.cast_natCast]
              have hm' : (3 : ℝ) ^ l * (2 * q + 1) = (3 : ℝ) ^ m := by
                rw [← hside]
                push_cast
                ring
              have hu := hR.upper
              simp only [Pi.zero_apply, zero_sub, zero_add, Set.mem_Ioo, hval]
              have h4 : |(3 : ℝ) ^ l * (((i c : ℕ) : ℝ) - q)| ≤ (3 : ℝ) ^ l * q := by
                rw [abs_mul, abs_of_pos h3]
                exact mul_le_mul_of_nonneg_left
                  (abs_le.mpr ⟨by linarith only [hi0], by linarith only [hic]⟩) h3.le
              have h5 : (3 : ℝ) ^ l * q < D := by
                linarith only [hm', hu, h3, hD0]
              have h6 := abs_lt.mp (h4.trans_lt h5)
              exact ⟨by linarith only [h6.1], by linarith only [h6.2]⟩
          have h := hinc l hle k hk
          rwa [← hpt] at h)
      rw [hside, hlat0] at h
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      exact le_mul_of_one_le_left hinc0 hfac
    · have hml : m ≤ l := (not_le.mp hlm).le
      have hk : (0 : Fin d → ℤ) ∈ levelIdx d D l := by
        refine mem_levelIdx ⟨0, ?_, ?_⟩
        · have hpt : levelPoint l (0 : Fin d → ℤ) = 0 := by
            funext c
            simp only [levelPoint, Pi.zero_apply, mul_zero]
          rw [hpt, hlat0]
          intro c _
          have h3 : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
          simp only [Pi.zero_apply, zero_sub, zero_add, Set.mem_Ioo]
          exact ⟨by linarith only [h3], by linarith only [h3]⟩
        · intro c _
          simp only [Pi.zero_apply, zero_sub, zero_add, Set.mem_Ioo]
          exact ⟨by linarith only [hD0], by linarith only [hD0]⟩
      have h := hinc l hle 0 hk
      have hpt : levelPoint l (0 : Fin d → ℤ) = 0 := by
        funext c
        simp only [levelPoint, Pi.zero_apply, mul_zero]
      rw [hpt] at h
      unfold driftCubeNorm at h
      rw [hlat0] at h
      have h' := avgLpNorm_cube_le hd (0 : PDE.Vec d) (R := (3 : ℝ) ^ m) (S := (3 : ℝ) ^ l)
        (by positivity) (pow_le_pow_right₀ (by norm_num) hml)
        (fun x => PDE.vecEuclideanNorm (increment bs (l + 1) ω x))
      refine h'.trans ((mul_le_mul_right h _).trans ?_)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hinc0)
      have hratio : (3 : ℝ) ^ l / (3 : ℝ) ^ m = (3 : ℝ) ^ ((l - m : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, div_eq_iff (by positivity), ← pow_add,
          Nat.sub_add_cancel hml]
      rw [hratio, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : l - m ≤ j := by omega
      have h2 : ((l - m : ℕ) : ℝ) ≤ j := by exact_mod_cast h1
      linarith only [h2]
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hlcast : (l : ℝ) = (mN : ℝ) + j := by
    rw [hl, Nat.cast_add]
  have h3 : (3 : ℝ) ^ ((j : ℝ) / 2) * (3 : ℝ) ^ (-(p.α * l)) ≤
      (3 : ℝ) ^ (-(p.α * mN)) * ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (-(1 / 2 : ℝ))),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [hlcast]
    have h := mul_le_mul_of_nonneg_right hα.le (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith only [h]
  have h4 : (l : ℝ) + 1 ≤ ((mN : ℝ) + 1) * ((j : ℝ) + 1) := by
    rw [hlcast]
    have h := mul_nonneg (Nat.cast_nonneg mN : (0 : ℝ) ≤ mN)
      (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith only [h]
  have hA : 0 ≤ 6 * (Real.log D) ^ 2 * p.η := by positivity
  have h5 := mul_le_mul h4 h3
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))
    (by positivity : (0 : ℝ) ≤ ((mN : ℝ) + 1) * ((j : ℝ) + 1))
  have h6 := mul_le_mul_of_nonneg_left h5 hA
  unfold incLevel
  refine le_trans (le_of_eq ?_) (h6.trans (le_of_eq ?_))
  · ring
  · ring

/-- The tail of the drift series on `□_m` (Section 15). -/
theorem avg_drift_tail_le (Dat : IsCoverData p kit P run a bs bad) (hd : 0 < d)
    (hη : 0 < p.η) {D : ℝ} {m : ℕ} (hR : AtRadius p.S D m) {ω : Ω}
    {b : PDE.Vec d → PDE.Vec d} (hb : AEStronglyMeasurable b volume)
    (hlim : Tendsto (fun M => eLpNorm (fun x => PDE.vecEuclideanNorm (bs M ω x - b x))
      (2 * d : ℕ) (volume.restrict (cube 0 ((3 : ℝ) ^ m)))) atTop (𝓝 0))
    (hinc : ∀ l, p.S.m (stageOf p.S (D / 2)) ≤ l → ∀ k ∈ levelIdx d D l,
      driftCubeNorm (levelPoint l k) l (increment bs (l + 1) ω) ≤
        ENNReal.ofReal (incLevel p.η p.α D l)) :
    avgLpNorm (2 * d : ℕ) (cube 0 ((3 : ℝ) ^ m))
        (fun x => PDE.vecEuclideanNorm (b x - bs (p.S.m (p.S.stage m)) ω x)) ≤
      ENNReal.ofReal (42 * ((p.S.m (p.S.stage m) : ℝ) + 1) * (Real.log D) ^ 2 * p.η *
        (3 : ℝ) ^ (-(p.α * p.S.m (p.S.stage m)))) := by
  set mN := p.S.m (p.S.stage m) with hmN
  set R : ℝ := (3 : ℝ) ^ m with hRdef
  set U := cube (0 : PDE.Vec d) R with hU
  set μ := volume.restrict U with hμ
  have hR0 : 0 < R := by positivity
  set A : ℝ := 6 * ((mN : ℝ) + 1) * (Real.log D) ^ 2 * p.η * (3 : ℝ) ^ (-(p.α * mN))
    with hAdef
  have hA0 : 0 ≤ A := by
    have : 0 ≤ (3 : ℝ) ^ (-(p.α * mN)) := Real.rpow_nonneg (by norm_num) _
    positivity
  set c : ℝ≥0∞ := ENNReal.ofReal (R ^ (1 / 2 : ℝ)) with hc
  have hp : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := exponent_one_le hd
  have hbsm (M : ℕ) : AEStronglyMeasurable (bs M ω) μ :=
    ((Dat.env.2 M).comp measurable_prodMk_left).aestronglyMeasurable
  have hbm : AEStronglyMeasurable b μ := hb.mono_measure Measure.restrict_le_self
  have hincm (n : ℕ) : AEStronglyMeasurable (increment bs n ω) μ :=
    ((measurable_increment Dat.env.2 n).comp measurable_prodMk_left).aestronglyMeasurable
  have hnormm {f : PDE.Vec d → PDE.Vec d} (hf : AEStronglyMeasurable f μ) :
      AEStronglyMeasurable (fun x => PDE.vecEuclideanNorm (f x)) μ :=
    PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hf
  have hsum (J : ℕ) : eLpNorm (fun x => PDE.vecEuclideanNorm (bs (mN + J) ω x - bs mN ω x))
      (2 * d : ℕ) μ ≤ ∑ j ∈ range J,
        eLpNorm (fun x => PDE.vecEuclideanNorm (increment bs (mN + j + 1) ω x))
          (2 * d : ℕ) μ := by
    induction J with
    | zero =>
      have h0 : (fun x => PDE.vecEuclideanNorm (bs (mN + 0) ω x - bs mN ω x)) = 0 := by
        funext x
        have h := PDE.vecEuclideanNorm_smul (0 : ℝ) (0 : PDE.Vec d)
        rw [zero_smul, abs_zero, zero_mul] at h
        rw [Nat.add_zero, sub_self]
        exact h
      rw [h0, eLpNorm_zero, range_zero, sum_empty]
    | succ J ih =>
      have heq : (fun x => PDE.vecEuclideanNorm (bs (mN + (J + 1)) ω x - bs mN ω x)) =
          fun x => PDE.vecEuclideanNorm ((bs (mN + J) ω x - bs mN ω x) +
            increment bs (mN + J + 1) ω x) := by
        funext x
        congr 1
        change bs (mN + J + 1) ω x - bs mN ω x =
          (bs (mN + J) ω x - bs mN ω x) + (bs (mN + J + 1) ω x - bs (mN + J) ω x)
        abel
      rw [heq, sum_range_succ]
      exact (eLpNorm_euclidean_add_le hp ((hbsm _).sub (hbsm _)) (hincm _)).trans
        (add_le_add_left ih _)
  have hterm (J : ℕ) : ∑ j ∈ range J,
      eLpNorm (fun x => PDE.vecEuclideanNorm (increment bs (mN + j + 1) ω x))
        (2 * d : ℕ) μ ≤ c * ENNReal.ofReal (7 * A) := by
    have h1 (j : ℕ) : eLpNorm (fun x => PDE.vecEuclideanNorm (increment bs (mN + j + 1) ω x))
        (2 * d : ℕ) μ ≤ c * ENNReal.ofReal
          (A * (((j : ℝ) + 1) * ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j)) := by
      rw [hμ, hU, restrict_eLpNorm_cube_eq hd _ hR0]
      exact mul_le_mul_right (avg_increment_le Dat hd hη hR hinc j) _
    refine (sum_le_sum fun j _ => h1 j).trans ?_
    have h2 (j : ℕ) : 0 ≤ A * (((j : ℝ) + 1) * ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j) := by
      have : 0 ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
      exact mul_nonneg hA0 (by positivity)
    rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun j _ => h2 j]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    rw [← mul_sum, mul_comm 7]
    exact mul_le_mul_of_nonneg_left (sum_succ_mul_geometric_le J) hA0
  have hbound : eLpNorm (fun x => PDE.vecEuclideanNorm (b x - bs mN ω x)) (2 * d : ℕ) μ ≤
      c * ENNReal.ofReal (7 * A) := by
    have h1 : ∀ J : ℕ, eLpNorm (fun x => PDE.vecEuclideanNorm (b x - bs mN ω x))
        (2 * d : ℕ) μ ≤ eLpNorm (fun x => PDE.vecEuclideanNorm (bs (mN + J) ω x - b x))
          (2 * d : ℕ) μ + c * ENNReal.ofReal (7 * A) := by
      intro J
      have heq : (fun x => PDE.vecEuclideanNorm (b x - bs mN ω x)) =
          fun x => PDE.vecEuclideanNorm (-(bs (mN + J) ω x - b x) +
            (bs (mN + J) ω x - bs mN ω x)) := by
        funext x
        congr 1
        abel
      rw [heq]
      refine (eLpNorm_euclidean_add_le hp (((hbsm _).sub hbm).neg)
        ((hbsm _).sub (hbsm _))).trans (add_le_add (le_of_eq ?_) ((hsum J).trans (hterm J)))
      congr 1
      funext x
      change PDE.vecEuclideanNorm (-(bs (mN + J) ω x - b x)) = _
      have h := PDE.vecEuclideanNorm_smul (-1 : ℝ) (bs (mN + J) ω x - b x)
      rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h
    have h2 : Tendsto (fun J => eLpNorm (fun x => PDE.vecEuclideanNorm
        (bs (mN + J) ω x - b x)) (2 * d : ℕ) μ + c * ENNReal.ofReal (7 * A)) atTop
        (𝓝 (0 + c * ENNReal.ofReal (7 * A))) := by
      refine Tendsto.add_const _ ?_
      exact hlim.comp (tendsto_atTop_mono (fun J => Nat.le_add_left J mN) tendsto_id)
    rw [zero_add] at h2
    exact ge_of_tendsto' h2 h1
  rw [hμ, hU, restrict_eLpNorm_cube_eq hd _ hR0] at hbound
  have hpos : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR0 _)).ne'
  have h := (ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top).mp hbound
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [hAdef]
  ring

end IsotropicDrift.Cover

end
