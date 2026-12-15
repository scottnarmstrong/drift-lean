/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Foundations.ProbIndep.FieldSigma
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Average
import IsotropicDrift.Foundations.CoverProb.Concentration
import IsotropicDrift.Foundations.CoverProb.LocalColours
import IsotropicDrift.Foundations.CoverProb.BlockCells
import Mathlib.Data.Fintype.Pi
import IsotropicDrift.Foundations.Params.Exponents

/-!
# Concentration for the volume-normalized density on a lattice block

This assembles the unit-cell, locality and moment estimates in
Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open Finset MeasureTheory DriftLimit
open scoped ENNReal

private theorem card_residue_image_le {ι : Type*} {d : ℕ}
    (s : Finset ι) (z : ι → Fin d → ℤ) {b : ℕ} (hb : 0 < b) :
    (s.image (fun i j => z i j % (b : ℤ))).card ≤ b ^ d := by
  classical
  let f : (Fin d → Fin b) → (Fin d → ℤ) := fun x j => (x j : ℕ)
  have hs : s.image (fun i j => z i j % (b : ℤ)) ⊆ Finset.univ.image f := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_image.1 hu
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    have hnon j : 0 ≤ z i j % (b : ℤ) := Int.emod_nonneg _ hb'.ne'
    refine mem_image.2 ⟨fun j => ⟨(z i j % (b : ℤ)).toNat, ?_⟩, mem_univ _, ?_⟩
    · have h := Int.emod_lt_of_pos (z i j) hb'
      rw [← Int.toNat_of_nonneg (hnon j)] at h
      exact_mod_cast h
    · exact funext fun j => Int.toNat_of_nonneg (hnon j)
  exact (card_le_card hs).trans <| card_image_le.trans (by simp)

private theorem stage_exponent_pos {d : ℕ} {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (k : ℕ) : 0 < S.m k := by
  have h (n : ℕ) : 0 < S.mShifted n := by
    induction n with
    | zero => exact S.one_le_mBase
    | succ n ih =>
      rw [ScaleParameters.mShifted]
      apply Nat.ceil_pos.mpr
      have ht := K.tau_pos S.one_lt_alpha
      exact mul_pos (by positivity) (by exact_mod_cast ih)
  exact h (k + 2)

/-- The volume-normalized form of Section 15. H1 locality for the
signed increment is Section 3, as used at Section 15. The equality of
unit-cell means is the consequence of stationarity (A1, H1) used in Section 15.
The input on the absolute integral is Section 15, supplied by the increment
estimate with the update and contact inputs cited there. -/
theorem cube_density_concentration {d : ℕ} (K : DimensionalConstants d) (hd : 3 ≤ d)
    {α : ℝ} (hα : 1 < α) :
    let τ := K.tau α
    let q : ℕ := 2 * ⌈48000 * (d : ℝ) / τ ^ 2⌉₊
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : ScaleParameters K α) (D : ℝ), 1 ≤ D →
      let L : ℕ := 3 ^ ⌊(τ / 2) * (Real.log D / Real.log 3)⌋₊
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
        {η : ℝ}, ScaleDecomposition P 1 η α a bs →
        ∀ (z : Fin d → ℤ) (ρ : ℕ → Ω → PDE.Vec d → ℝ) (p n : ℕ),
        let W := cube (latticePoint z) L
        let X := fun k (w : Fin d → ℤ) ω => ∫ x in cube (latticePoint w) 1, ρ k ω x ^ p
        let m := fun k => ∫ ω, X k 0 ω ∂P
        (∀ k ω, IntegrableOn (fun x => ρ k ω x ^ p) W) →
        (∀ k w ω, IntegrableOn (fun x => ρ k ω x ^ p) (cube (latticePoint w) 1)) →
        (∀ k w, Measurable (X k w)) →
        (∀ k w, Integrable (X k w) P) →
        (∀ k w, (∫ ω, X k w ω ∂P) = m k) →
        (∀ ω x, ρ 0 ω x = 1) →
        (∀ k < n, ∀ w,
          let F := fun ω => ∫ x in cube (latticePoint w) 1, |ρ (k + 1) ω x ^ p - ρ k ω x ^ p|
          MemLp F q P ∧ lpNorm F q P ≤ S.r k ^ (K.delta1 α - τ)) →
        (∀ k < n, ∀ w,
          Measurable[fieldSigma a bs (S.m (k + 1))
            (Metric.ball (latticePoint w) (12 * S.r (k + 1) + 1))]
            (fun ω => X (k + 1) w ω - X k w ω)) →
        let Z := fun ω => (⨍ x in W, ρ n ω x ^ p) - m n
        MemLp Z q P ∧ lpNorm Z q P ≤ C * D ^ (-3 * τ ^ 2 / 8) := by
  dsimp only
  let τ := K.tau α
  let q : ℕ := 2 * ⌈48000 * (d : ℝ) / τ ^ 2⌉₊
  obtain ⟨C, hC, h⟩ := block_concentration K hd hα
  refine ⟨C, hC, ?_⟩
  intro S D hD Ω _ P _ a bs η hscale z ρ p n hW hV hmeas hint hmean hzero hmoment hlocal
  let L : ℕ := 3 ^ ⌊(τ / 2) * (Real.log D / Real.log 3)⌋₊
  let W := cube (latticePoint z) (L : ℝ)
  let X := fun k w ω => ∫ x in cube (latticePoint w) 1, ρ k ω x ^ p
  let m := fun k => ∫ ω, X k 0 ω ∂P
  obtain ⟨l, hl⟩ : Odd L := (show Odd (3 : ℕ) from ⟨1, by decide⟩).pow
  let s : Finset (Fin d → Fin (2 * l + 1)) := univ
  let w := tileCenter z 0 l
  let c := fun k i j => w i j % (27 * (3 : ℤ) ^ S.m (k + 1))
  have hw : Function.Injective w := by
    intro i j hij
    funext k
    apply Fin.ext
    have hh := congrFun hij k
    simp only [w, tileCenter, pow_zero, mul_one] at hh
    omega
  have hc k : (↑(s.image (c k)).card : ℝ) ≤ (27 * S.r (k + 1)) ^ d := by
    have hcc := card_residue_image_le s w (b := 27 * 3 ^ S.m (k + 1)) (by positivity)
    have hh : (s.image (c k)).card ≤ (27 * 3 ^ S.m (k + 1) : ℕ) ^ d := by
      simpa only [c, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hcc
    unfold ScaleParameters.r
    exact_mod_cast hh
  have hzero' i ω : X 0 (w i) ω = 1 := by
    simp only [X, hzero, one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      volume_cube, ENNReal.ofReal_one, one_pow, ENNReal.toReal_one]
  have hcard : (s.card : ℝ) = ((3 : ℝ) ^ ⌊(τ / 2) * (Real.log D / Real.log 3)⌋₊) ^ d := by
    simp only [s, card_univ, Fintype.card_fun, Fintype.card_fin, ← hl, Nat.cast_pow, L, Nat.cast_ofNat]
  have hb k (hk : k < n) i : MemLp (fun ω => X (k + 1) (w i) ω - X k (w i) ω) q P ∧
      lpNorm (fun ω => X (k + 1) (w i) ω - X k (w i) ω) q P ≤ S.r k ^ (K.delta1 α - τ) := by
    let F := fun ω => ∫ x in cube (latticePoint (w i)) 1, |ρ (k + 1) ω x ^ p - ρ k ω x ^ p|
    have hF : MemLp F q P ∧ lpNorm F q P ≤ S.r k ^ (K.delta1 α - τ) := hmoment k hk (w i)
    have hm ω : ‖X (k + 1) (w i) ω - X k (w i) ω‖ ≤ F ω := by
      dsimp only [X]
      rw [← integral_sub (hV _ _ _) (hV _ _ _)]
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (cube (latticePoint (w i)) 1))
          (fun x => ρ (k + 1) ω x ^ p - ρ k ω x ^ p)
    exact ⟨hF.1.mono' ((hmeas _ _).sub (hmeas _ _)).aestronglyMeasurable (.of_forall hm),
      (lpNorm_mono_real hF.1 hm).trans hF.2⟩
  have hind k (hk : k < n) j :
      ProbabilityTheory.iIndepFun (fun i : s.filter (fun i => c k i = j) =>
        fun ω => X (k + 1) (w i) ω - X k (w i) ω) P := by
    refine iIndepFun_block_increments hscale (S.m (k + 1)) (stage_exponent_pos S _)
      (fun i : s.filter (fun i => c k i = j) => w i.val) (hw.comp Subtype.val_injective) ?_
      (fun i ω => X (k + 1) (w i.val) ω - X k (w i.val) ω) ?_
    · intro i i' t
      have hi := (mem_filter.1 i.property).2
      have hi' := (mem_filter.1 i'.property).2
      exact congrFun (hi.trans hi'.symm) t
    · intro i
      exact hlocal k hk (w i)
  have hC₁ := h S D hD s c (fun k i => X k (w i)) m n hcard
    (fun k i => hmeas k (w i)) (fun k i => hint k (w i)) (fun k i => hmean k (w i)) hzero'
    (fun k _ => hc k) (fun k hk i _ => (hb k hk i).1) (fun k hk i _ => (hb k hk i).2)
    (fun k hk j _ => hind k hk j)
  have heq ω : (⨍ x in W, ρ n ω x ^ p) = (∑ i ∈ s, X n (w i) ω) / s.card := by
    have hW' : IntegrableOn (fun x => ρ n ω x ^ p) (cube (latticePoint z) ((2 * l + 1 : ℕ) : ℝ)) := by
      simpa only [← hl] using hW n ω
    simpa only [W, hl, s, w, X, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
      cube_average_eq_unit_sum z l (fun x => ρ n ω x ^ p) hW'
  change MemLp (fun ω => (⨍ x in W, ρ n ω x ^ p) - m n) q P ∧
    lpNorm (fun ω => (⨍ x in W, ρ n ω x ^ p) - m n) q P ≤ C * D ^ (-3 * τ ^ 2 / 8)
  simp_rw [heq]
  exact hC₁

end IsotropicDrift.CoverProb
