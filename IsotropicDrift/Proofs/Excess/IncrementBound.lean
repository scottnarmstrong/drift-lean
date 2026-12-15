/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
import IsotropicDrift.Proofs.Excess.ResidualCover
import IsotropicDrift.Proofs.Excess.ResidualNorm
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! # The drift increment on a next-stage cube (Section 12)

The increment event `ℐ_n(z)` controls `b_{m_{n+1}} - b_{m_n}` on the cubes of side `r_n` centred in
`z + r_n ℤ^d`. A cube of side `T = r_{n+1}` inside `z + 4T□₀` meets at most `(L_n + 1)^d` of them. -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A cube of side `N r` is covered, up to a null set, by the pieces of at most `(N + 1)^d` cubes
of side `r` of the grid `z + r ℤ^d`. -/
theorem exists_finset_grid_cover (y z : Vec d) {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ K : Finset (Fin d → ℤ), K.card = (N + 1) ^ d ∧
      cube y ((N : ℝ) * r) ≤ᵐ[volume]
        ⋃ k : K, (cube y ((N : ℝ) * r) ∩ cube (z + r • latticePoint (k : Fin d → ℤ)) r : Set (Vec d)) := by
  classical
  let a (i : Fin d) : ℝ := (y i - z i - (r + (N : ℝ) * r) / 2) / r
  let K : Finset (Fin d → ℤ) := Fintype.piFinset fun i =>
    Finset.Ioc ⌊a i⌋ (⌊a i⌋ + ((N + 1 : ℕ) : ℤ))
  refine ⟨K, ?_, ?_⟩
  · have hc (i : Fin d) : (Finset.Ioc ⌊a i⌋ (⌊a i⌋ + ((N + 1 : ℕ) : ℤ))).card = N + 1 := by
      rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast]
    simp only [K, Fintype.card_piFinset, hc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hplanes : ∀ᵐ x : Vec d ∂volume, ∀ (i : Fin d) (k : ℤ),
      x i ≠ z i - r / 2 + k * r :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
      Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i _
  filter_upwards [hplanes] with x hx hxQ
  let k (i : Fin d) : ℤ := ⌊(x i - z i + r / 2) / r⌋
  have hlow (i : Fin d) : z i - r / 2 + (k i : ℝ) * r < x i := by
    have h := (le_div_iff₀ hr).1 (Int.floor_le ((x i - z i + r / 2) / r))
    refine lt_of_le_of_ne ?_ (Ne.symm (hx i (k i)))
    change z i - r / 2 + (k i : ℝ) * r ≤ x i
    change (k i : ℝ) * r ≤ x i - z i + r / 2 at h
    linarith only [h]
  have hhigh (i : Fin d) : x i < z i + r / 2 + (k i : ℝ) * r := by
    have h := (div_lt_iff₀ hr).1 (Int.lt_floor_add_one ((x i - z i + r / 2) / r))
    change x i - z i + r / 2 < ((k i : ℝ) + 1) * r at h
    linarith only [h]
  have hk : k ∈ K := by
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Ioc.mpr ?_
    have hxi := hxQ i (mem_univ i)
    have h1 : y i - (N : ℝ) * r / 2 < x i := hxi.1
    have h2 : x i < y i + (N : ℝ) * r / 2 := hxi.2
    have ha : a i * r = y i - z i - (r + (N : ℝ) * r) / 2 := div_mul_cancel₀ _ hr.ne'
    have hlo : a i < (k i : ℝ) := by
      refine lt_of_mul_lt_mul_right ?_ hr.le
      linarith only [ha, h1, hhigh i]
    have hup : (k i : ℝ) < a i + (N + 1 : ℕ) := by
      refine lt_of_mul_lt_mul_right ?_ hr.le
      rw [add_mul, ha]
      push_cast
      linarith only [h2, hlow i]
    constructor
    · exact_mod_cast (Int.floor_le (a i)).trans_lt hlo
    · have h3 : (k i : ℝ) < (⌊a i⌋ : ℝ) + 1 + (N + 1 : ℕ) := by
        linarith only [hup, Int.lt_floor_add_one (a i)]
      have h4 : k i < ⌊a i⌋ + 1 + ((N + 1 : ℕ) : ℤ) := by exact_mod_cast h3
      omega
  refine mem_iUnion.mpr ⟨⟨k, hk⟩, hxQ, fun i _ => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, latticePoint, smul_eq_mul, mem_Ioo]
  constructor
  · linarith only [hlow i]
  · linarith only [hhigh i]

private theorem scale_ratio_nat (p : ConstructionParams d) (n : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ p.S.r (n + 1) = (N : ℝ) * p.S.r n := by
  have hm : p.S.m n ≤ p.S.m (n + 1) := by
    simp only [ScaleParameters.m, mShifted_eq_exponent]
    exact (Scales.exponent_strictMono (p.K.tau_pos p.S.one_lt_alpha)
      p.S.one_le_mBase).monotone (by omega)
  refine ⟨3 ^ (p.S.m (n + 1) - p.S.m n), Nat.one_le_pow _ _ (by norm_num), ?_⟩
  unfold ScaleParameters.r
  push_cast
  rw [← pow_add, Nat.sub_add_cancel hm]

/-- Section 12: on `ℐ_n(z)`, `‖b_{m_{n+1}} - b_{m_n}‖_{L^d(Q)} ≤ 2 C_b T r_n^{-α+2δ₁}` for the cubes
`Q = y + T□₀ ⊆ z + 4T□₀`. -/
theorem increment_eLpNorm_le {p : ConstructionParams d} (hd : 0 < d) {n : ℕ} {z : Fin d → ℤ}
    {ω : Realization d} (hinc : incrementEvent p n z ω) (hη : p.η ≤ 1) {y : Vec d}
    (hQ : cube y (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)))
    (hmeas : AEStronglyMeasurable
      (fun x => vecEuclideanNorm (ω.b (p.S.m (n + 1)) x - ω.b (p.S.m n) x)) volume) :
    eLpNorm (fun x => vecEuclideanNorm (ω.b (p.S.m (n + 1)) x - ω.b (p.S.m n) x)) (d : ℕ)
        (volume.restrict (cube y (p.S.r (n + 1)))) ≤
      ENNReal.ofReal (2 * p.E.cDrift * p.S.r (n + 1) *
        p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α)) := by
  classical
  obtain ⟨N, hN, hT⟩ := scale_ratio_nat p n
  set r := p.S.r n with hrdef
  set f := fun x => vecEuclideanNorm (ω.b (p.S.m (n + 1)) x - ω.b (p.S.m n) x) with hf
  set e := r ^ (-p.α + 2 * p.K.delta1 p.α) with he
  have hr : 0 < r := by rw [hrdef]; unfold ScaleParameters.r; positivity
  have he0 : 0 ≤ e := by positivity
  have hC := p.E.cDrift_pos
  obtain ⟨K, hcard, hcover⟩ := exists_finset_grid_cover y (latticePoint z) hr N
  rw [← hT] at hcover
  let U : K → Set (Vec d) := fun k =>
    cube y (p.S.r (n + 1)) ∩ cube (latticePoint z + r • latticePoint (k : Fin d → ℤ)) r
  let B := ENNReal.ofReal r * ENNReal.ofReal (p.E.cDrift * e)
  have hbound (k : K) : eLpNorm f (d : ℕ) (volume.restrict (U k)) ≤ B := by
    by_cases hne : (U k).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, eLpNorm_measure_zero]
      exact zero_le
    obtain ⟨x, hxQ, hxk⟩ := hne
    have hr1 : 0 ≤ p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
    have hmeet : (cube (latticePoint z + r • latticePoint (k : Fin d → ℤ)) r ∩
        cube (latticePoint z) (59.5 * p.S.r (n + 1))).Nonempty :=
      ⟨x, hxk, DriftLimit.cube_subset_cube _ (by linarith only [hr1]) (hQ hxQ)⟩
    have h := hinc (k : Fin d → ℤ) hmeet
    have h' := residual_eLpNorm_le_of_avgLpNorm hd
      (x := latticePoint z + r • latticePoint (k : Fin d → ℤ)) hr (D := U k) (Pm := ∅)
      MeasurableSet.empty (by
        intro w hw
        exact ⟨hw.2, notMem_empty w⟩)
      (fun x => ω.b (p.S.m (n + 1)) x - ω.b (p.S.m n) x)
    rw [compl_empty, indicator_univ] at h'
    refine h'.trans (mul_le_mul_right (h.trans (ENNReal.ofReal_le_ofReal ?_)) _)
    calc p.E.cDrift * p.η * e ≤ p.E.cDrift * 1 * e := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη hC.le) he0
      _ = p.E.cDrift * e := by ring
  have hcost := eLpNorm_dim_le_of_finite_cover hd (hmeas.mono_measure le_rfl) hcover hbound
  have hcard' : Fintype.card K = (N + 1) ^ d := by rw [Fintype.card_coe, hcard]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hcard', Nat.cast_pow, ← ENNReal.rpow_natCast_mul, mul_inv_cancel₀ hd',
    ENNReal.rpow_one] at hcost
  refine hcost.trans ?_
  change _ * (ENNReal.ofReal r * ENNReal.ofReal (p.E.cDrift * e)) ≤ _
  rw [show ((N + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N + 1 : ℕ) : ℝ) from
    (ENNReal.ofReal_natCast _).symm, ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN' : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    linarith only [this]
  calc ((N + 1 : ℕ) : ℝ) * (r * (p.E.cDrift * e))
      ≤ 2 * (N : ℝ) * (r * (p.E.cDrift * e)) :=
        mul_le_mul_of_nonneg_right hN' (mul_nonneg hr.le (mul_nonneg hC.le he0))
    _ = 2 * p.E.cDrift * p.S.r (n + 1) * e := by rw [hT]; ring

/-- Section 12, the absorbed form: `‖Δb_n‖_{L^d(Q)} ≤ r_n^{-15τ}` once the base scale absorbs `6 C_b`.
This is the drift input of `gaugeResidual_norm_le`. -/
theorem increment_eLpNorm_le_rpow {p : ConstructionParams d} (hd : 3 ≤ d) {n : ℕ} {z : Fin d → ℤ}
    {ω : Realization d} (hinc : incrementEvent p n z ω) (hη : p.η ≤ 1) {y : Vec d}
    (hQ : cube y (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)))
    (hmeas : AEStronglyMeasurable
      (fun x => vecEuclideanNorm (ω.b (p.S.m (n + 1)) x - ω.b (p.S.m n) x)) volume)
    (hL : p.S.bigL n ≤ 3 * p.S.r n ^ (p.K.tau p.α / 2))
    (hbase : 6 * p.E.cDrift ≤ p.S.r n ^ (2 / 5 * p.K.tau p.α)) :
    eLpNorm (fun x => vecEuclideanNorm (ω.b (p.S.m (n + 1)) x - ω.b (p.S.m n) x)) (d : ℕ)
        (volume.restrict (cube y (p.S.r (n + 1)))) ≤
      ENNReal.ofReal (p.S.r n ^ (-(15 * p.K.tau p.α))) := by
  refine (increment_eLpNorm_le (by omega) hinc hη hQ hmeas).trans (ENNReal.ofReal_le_ofReal ?_)
  set r := p.S.r n with hrdef
  set τ := p.K.tau p.α with hτdef
  have hr1 : 1 ≤ r := by
    rw [hrdef]; unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hC := p.E.cDrift_pos
  have hτ : 0 < τ := p.K.tau_pos p.S.one_lt_alpha
  have hτα : 16 * τ ≤ p.α - 1 := (p.K.tau_bounds (α := p.α)).2
  have hδ : p.K.delta1 p.α ≤ τ / 6000 := by
    rw [p.K.delta1_eq]
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_le_div_of_nonneg_left hτ.le (by norm_num) (by linarith only [hd'])
  have hT : p.S.r (n + 1) ≤ 3 * r ^ (τ / 2) * r := by
    have h := (div_le_iff₀ hr).mp (show p.S.r (n + 1) / r ≤ 3 * r ^ (τ / 2) from hL)
    exact h
  calc 2 * p.E.cDrift * p.S.r (n + 1) * r ^ (-p.α + 2 * p.K.delta1 p.α)
      ≤ 2 * p.E.cDrift * (3 * r ^ (τ / 2) * r) * r ^ (-p.α + 2 * p.K.delta1 p.α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity))
          (Real.rpow_nonneg hr.le _)
    _ = (6 * p.E.cDrift) * (r ^ (τ / 2) * r ^ (1 : ℝ) * r ^ (-p.α + 2 * p.K.delta1 p.α)) := by
        rw [Real.rpow_one]; ring
    _ = (6 * p.E.cDrift) * r ^ (τ / 2 + 1 + (-p.α + 2 * p.K.delta1 p.α)) := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    _ ≤ r ^ (2 / 5 * τ) * r ^ (τ / 2 + 1 + (-p.α + 2 * p.K.delta1 p.α)) :=
        mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hr.le _)
    _ = r ^ (2 / 5 * τ + (τ / 2 + 1 + (-p.α + 2 * p.K.delta1 p.α))) := (Real.rpow_add hr _ _).symm
    _ ≤ r ^ (-(15 * τ)) := Real.rpow_le_rpow_of_exponent_le hr1 (by
        linarith only [hτα, hδ, hτ])

end IsotropicDrift.Construction

end
