/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.DriftSummands
import IsotropicDrift.Proofs.Moments8.GammaTools
import IsotropicDrift.Proofs.Moments8.ScaleSizes
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# `Γ₁` bounds of the summands of `Φ` (Section 14, `e.mom.sizes`)

"For `U ∈ 𝒬_k` we have `R_U ≤ 3 r_{k-1}^{1+τ/2}` and `4R_U ≥ r_{k-1}`; also
`μ̄_k ≤ r_{k-1}^{τ/4+4δ₁}` by Lemma `l.entrance`(b), and `α - 1 ≥ 16τ`. Hence every summand of
`μ̄_k X_k` is at most `O_{Γ₁}(C η r_{k-1}^{-15τ})`. So is each of the five root summands
`μ̄_I R_top ‖Δ_j‖_{L̲^{2d}(4Q_top)}`, `I-1 ≤ j ≤ b-1`, with `k = I`: for `j ≥ I` we have
`R_top ≤ r_I ≤ r_j`, so the restriction gives the factor `R_top^{1/2} r_j^{1/2-α}`, which decreases
in `r_j` and is therefore at most `r_I^{1-α}`."

`mom8_summands_gamma`: the three `Γ₁` hypotheses of `mom7_chain`, with `C_σ = C_σ(d, C_S)`, at a
large base exponent, under (A3) with `λ = 1` and the measurability of the environment. The root
bound holds for every `j ≥ I - 1`. Where the print uses `R_U ≤ 3 r_{k-1}^{1+τ/2}` for the root
`k = I`, only `R_top ≤ r_I` is needed here, through the same product bound
`μ̄_I r_I r_{I-1}^{-α} ≤ r_{I-1}^{-15τ}` (`mom8_mubar_size`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Moments8

open IsotropicDrift.Moments7 IsotropicDrift.Construction

variable {d : ℕ}

/-- A smaller variable satisfies the same `Γ₁` bound, at any larger constant. -/
private theorem mom8_gamma_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ≥0∞} {A A' : ℝ} (h : IsBigOGammaOne P Y A) (hXY : ∀ ω, X ω ≤ Y ω)
    (hA : A ≤ A') : IsBigOGammaOne P X A' := by
  refine mom8_gamma_mono (fun t ht => ?_) hA
  exact le_trans (measure_mono fun ω (hω : ENNReal.ofReal (t * A) < X ω) =>
    lt_of_lt_of_le hω (hXY ω)) (h t ht)

/-- A weighted real norm with a signed weight is bounded in `Γ₁` through `|w|`. -/
private theorem mom8_gamma_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ≥0∞} {X : Ω → ℝ} {w c A B : ℝ} (h : IsBigOGammaOne P Y A) (hc : 0 ≤ c)
    (hX : ∀ ω, X ω = w * (Y ω).toReal) (hw : |w| ≤ c) (hB : c * A ≤ B) :
    IsBigOGammaOne P (fun ω => ENNReal.ofReal (X ω)) B := by
  refine mom8_gamma_of_le (mom8_gamma_scale hc h) (fun ω => ?_) hB
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hX]
  exact mul_le_mul_of_nonneg_right ((le_abs_self w).trans hw) ENNReal.toReal_nonneg

/-- The centre `3^m U` of a cell of level `m` is a lattice point. -/
theorem mom8_smul_latticePoint (m : ℕ) (U : Fin d → ℤ) :
    (3 : ℝ) ^ m • latticePoint U = latticePoint fun j => 3 ^ m * U j := by
  funext j
  simp [latticePoint]

/-- The restriction arithmetic of the root summands: `R r_j^{-α} max(1, r_j/(4R))^{1/2} ≤
r_I r_{I-1}^{-α}` when `R ≤ r_I`, `r_{I-1} ≤ r_j`, and either `r_j ≤ 4R` or `r_I ≤ r_j`. -/
private theorem mom8_root_arith {R x y z α : ℝ} (hα : 1 < α) (hz : 0 < z) (hzx : z ≤ x)
    (hzy : z ≤ y) (hR : 0 < R) (hRy : R ≤ y) (hcase : x ≤ 4 * R ∨ y ≤ x) :
    R * x ^ (-α) * (max 1 (x / (4 * R))) ^ (1 / 2 : ℝ) ≤ y * z ^ (-α) := by
  have hx : 0 < x := lt_of_lt_of_le hz hzx
  have hy : 0 < y := lt_of_lt_of_le hz hzy
  have hα0 : -α ≤ 0 := by linarith only [hα]
  by_cases h : x ≤ 4 * R
  · rw [max_eq_left ((div_le_one (by positivity)).2 h), Real.one_rpow, mul_one]
    exact mul_le_mul hRy (Real.rpow_le_rpow_of_nonpos hz hzx hα0) (Real.rpow_nonneg hx.le _) hy.le
  have hyx : y ≤ x := hcase.resolve_left h
  have h4 : 1 ≤ x / (4 * R) := (one_le_div (by positivity)).2 (not_le.1 h).le
  rw [max_eq_right h4]
  have hmono : (x / (4 * R)) ^ (1 / 2 : ℝ) ≤ (x / R) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hx.le hR (by linarith only [hR])) (by norm_num)
  have hsplit : R * x ^ (-α) * (x / R) ^ (1 / 2 : ℝ) =
      R ^ (1 / 2 : ℝ) * x ^ (1 / 2 - α) := by
    have hR2 : R = R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hR, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hne : R ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    rw [Real.div_rpow hx.le hR.le, sub_eq_add_neg, Real.rpow_add hx]
    nth_rewrite 1 [hR2]
    field_simp
  have hdecr : x ^ (1 / 2 - α) ≤ y ^ (1 / 2 - α) :=
    Real.rpow_le_rpow_of_nonpos hy hyx (by linarith only [hα])
  calc R * x ^ (-α) * (x / (4 * R)) ^ (1 / 2 : ℝ)
      ≤ R * x ^ (-α) * (x / R) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hmono (mul_nonneg hR.le (Real.rpow_nonneg hx.le _))
    _ = R ^ (1 / 2 : ℝ) * x ^ (1 / 2 - α) := hsplit
    _ ≤ y ^ (1 / 2 : ℝ) * y ^ (1 / 2 - α) :=
        mul_le_mul (Real.rpow_le_rpow hR.le hRy (by norm_num)) hdecr
          (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _)
    _ = y * y ^ (-α) := by
        rw [← Real.rpow_add hy, show (1 / 2 : ℝ) + (1 / 2 - α) = 1 + -α by ring,
          Real.rpow_add hy, Real.rpow_one]
    _ ≤ y * z ^ (-α) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hz hzy hα0) hy.le

/-- **The `Γ₁` sizes of the summands of `Φ`** (Section 14): there is
`C_σ = C_σ(d, C_S)` such that, at a large base exponent (depending on `K`, `α`, `C_S`, `C_T`), for
every `η > 0` and every environment satisfying (A3) with `λ = 1`:

* every summand of `μ̄_i X_i`, `i ≥ 1`, is `O_{Γ₁}(C_σ η r_{i-1}^{-15τ})`;
* every base summand, with its factor `C_S`, is `O_{Γ₁}(C_σ η r_0)`;
* every root summand `μ̄_I R_top ‖Δ_j‖_{L̲^{2d}(4Q_top)}`, `j ≥ I - 1 = k`, of a record with
  `L_U ≤ L_{I-1}` is `O_{Γ₁}(C_σ η r_{I-1}^{-15τ})`. -/
theorem mom8_summands_gamma (hd : 3 ≤ d) {CS : ℝ} (hCS : 1 ≤ CS) :
    ∃ Cσ : ℝ, 0 < Cσ ∧ ∀ (K : DimensionalConstants d) (α : ℝ), 1 < α → ∀ CT : ℝ,
      ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → ∀ η : ℝ, 0 < η →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
        IsRandomEnvironment a bs → ScaleDecomposition P 1 η α a bs →
        (∀ i, 1 ≤ i → ∀ U : Fin d → ℤ,
          IsBigOGammaOne P
            (fun ω => ENNReal.ofReal (mom7DriftCell S CS CT i U (realize a bs ω)))
            (mom7Sigma S Cσ η i)) ∧
        (∀ u : Fin d → ℤ,
          IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftBase S CS u (realize a bs ω)))
            (mom7Sigma S Cσ η 0)) ∧
        (∀ (k : ℕ) (T : Finset ((Fin d → ℤ) × ℕ)) (rec : Mom7Record (mom7L S) k T),
          2 * rec.1.1.2 + 1 ≤ mom7L S k → ∀ j, k ≤ j →
          IsBigOGammaOne P
            (fun ω => ENNReal.ofReal (mom7DriftRoot S CS CT rec j (realize a bs ω)))
            (mom7Sigma S Cσ η (k + 1))) := by
  obtain ⟨C1, hC1, hcube⟩ := mom8_cube_gamma (d := d) hd
  obtain ⟨C0, hC0, hbase⟩ := mom8_base_gamma (d := d) hd
  have hCS0 : 0 < CS := lt_of_lt_of_le one_pos hCS
  refine ⟨max C1 (CS * C0), lt_max_of_lt_left hC1, ?_⟩
  intro K α hα CT
  obtain ⟨N, hN⟩ := mom8_mubar_size K (by omega : 1 ≤ d) hα hCS CT
  refine ⟨N, fun S hS η hη Ω _ P _ a bs henv hscale => ⟨?_, ?_, ?_⟩⟩
  · intro i hi U
    have hmm : S.m (i - 1) ≤ S.m (i - 1 + 1) := by
      have h := hierarchy_radius_mono S (Nat.le_succ (i - 1))
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h
    have hsucc : i - 1 + 1 = i := Nat.sub_add_cancel hi
    have hr := hierarchy_radius_pos S i
    have hr' := hierarchy_radius_pos S (i - 1)
    have h := hcube α hα 1 η one_pos hη Ω P a bs henv hscale (S.m (i - 1)) (S.m (i - 1 + 1)) hmm
      (fun j => 3 ^ S.m i * U j) (4 * S.r i) (mul_pos (by norm_num) hr)
    have hmax : max 1 ((3 : ℝ) ^ S.m (i - 1) / (4 * S.r i)) = 1 := by
      refine max_eq_left ((div_le_one (mul_pos (by norm_num) hr)).2 ?_)
      have h1 : (3 : ℝ) ^ S.m (i - 1) ≤ S.r i := hierarchy_radius_mono S (Nat.sub_le i 1)
      linarith only [h1, hr]
    rw [hmax, Real.one_rpow, mul_one, mul_one] at h
    refine mom8_gamma_weight (w := mom7MuBar S CS CT i * S.r i)
      (c := |mom7MuBar S CS CT i| * S.r i) h (mul_nonneg (abs_nonneg _) hr.le) (fun ω => ?_)
      (by rw [abs_mul, abs_of_pos hr]) ?_
    · unfold mom7DriftCell mom7Norm
      rw [show S.r i • latticePoint U = latticePoint fun j => 3 ^ S.m i * U j from
        mom8_smul_latticePoint (S.m i) U]
      unfold mom7Delta
      rw [hsucc]
      rfl
    · have hsig : mom7Sigma S (max C1 (CS * C0)) η i =
          max C1 (CS * C0) * η * S.r (i - 1) ^ (-(15 * K.tau α)) :=
        ite_eq_right (by omega)
      rw [hsig]
      have hsize := hN S hS i hi
      calc |mom7MuBar S CS CT i| * S.r i * (C1 * η * ((3 : ℝ) ^ S.m (i - 1)) ^ (-α))
          = C1 * η * (|mom7MuBar S CS CT i| * S.r i * S.r (i - 1) ^ (-α)) := by
            change _ * (C1 * η * S.r (i - 1) ^ (-α)) = _
            ring
        _ ≤ C1 * η * S.r (i - 1) ^ (-(15 * K.tau α)) :=
            mul_le_mul_of_nonneg_left hsize (mul_nonneg hC1.le hη.le)
        _ ≤ max C1 (CS * C0) * η * S.r (i - 1) ^ (-(15 * K.tau α)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le)
              (Real.rpow_nonneg hr'.le _)
  · intro u
    have hr := hierarchy_radius_pos S 0
    have h := hbase α hα 1 η one_pos hη Ω P a bs henv hscale (S.m 0)
      (fun j => 3 ^ S.m 0 * u j)
    rw [mul_one] at h
    have hc : 0 ≤ CS * S.r 0 := mul_nonneg hCS0.le hr.le
    refine mom8_gamma_weight (w := CS * S.r 0) (c := CS * S.r 0) h hc (fun ω => ?_)
      (by rw [abs_of_nonneg hc]) ?_
    · unfold mom7DriftBase mom7Norm
      rw [show S.r 0 • latticePoint u = latticePoint fun j => 3 ^ S.m 0 * u j from
        mom8_smul_latticePoint (S.m 0) u]
      rfl
    · have hsig : mom7Sigma S (max C1 (CS * C0)) η 0 = max C1 (CS * C0) * η * S.r 0 :=
        ite_eq_left rfl
      rw [hsig]
      calc CS * S.r 0 * (C0 * η) = CS * C0 * η * S.r 0 := by ring
        _ ≤ max C1 (CS * C0) * η * S.r 0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le) hr.le
  · intro k T rec htop j hj
    have hrk := hierarchy_radius_pos S k
    have hrk1 := hierarchy_radius_pos S (k + 1)
    have hrj := hierarchy_radius_pos S j
    set R := mom7RTop S rec with hRdef
    have hM : (1 : ℝ) ≤ 2 * (rec.1.1.2 : ℝ) + 1 := by
      have : (0 : ℝ) ≤ rec.1.1.2 := Nat.cast_nonneg _
      linarith only [this]
    have hRk : S.r k ≤ R := le_mul_of_one_le_left hrk.le hM
    have hR : 0 < R := lt_of_lt_of_le hrk hRk
    have hRk1 : R ≤ S.r (k + 1) := by
      rw [← mom7_L_mul S k]
      refine mul_le_mul_of_nonneg_right ?_ hrk.le
      exact_mod_cast htop
    have hkj : S.r k ≤ S.r j := hierarchy_radius_mono S hj
    have hmm : S.m j ≤ S.m (j + 1) := by
      have h := hierarchy_radius_mono S (Nat.le_succ j)
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h
    have h := hcube α hα 1 η one_pos hη Ω P a bs henv hscale (S.m j) (S.m (j + 1)) hmm
      (fun i => 3 ^ S.m k * rec.1.1.1 i) (4 * R) (mul_pos (by norm_num) hR)
    rw [mul_one] at h
    refine mom8_gamma_weight (w := mom7MuBar S CS CT (k + 1) * R)
      (c := |mom7MuBar S CS CT (k + 1)| * R) h (mul_nonneg (abs_nonneg _) hR.le) (fun ω => ?_)
      (by rw [abs_mul, abs_of_pos hR]) ?_
    · unfold mom7DriftRoot mom7Norm
      rw [show S.r k • latticePoint rec.1.1.1 =
        latticePoint fun i => 3 ^ S.m k * rec.1.1.1 i from mom8_smul_latticePoint (S.m k) _]
      rfl
    · have hsig : mom7Sigma S (max C1 (CS * C0)) η (k + 1) =
          max C1 (CS * C0) * η * S.r k ^ (-(15 * K.tau α)) :=
        ite_eq_right (by omega)
      rw [hsig]
      have hcase : S.r j ≤ 4 * R ∨ S.r (k + 1) ≤ S.r j := by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · left; linarith only [hRk, hR]
        · exact Or.inr (hierarchy_radius_mono S hlt)
      have harith := mom8_root_arith hα hrk hkj
        (hierarchy_radius_mono S (Nat.le_succ k)) hR hRk1 hcase
      have hsize := hN S hS (k + 1) (by omega)
      rw [Nat.add_sub_cancel] at hsize
      calc |mom7MuBar S CS CT (k + 1)| * R *
            (C1 * η * ((3 : ℝ) ^ S.m j) ^ (-α) *
              (max 1 ((3 : ℝ) ^ S.m j / (4 * R))) ^ (1 / 2 : ℝ))
          = C1 * η * |mom7MuBar S CS CT (k + 1)| *
              (R * S.r j ^ (-α) * (max 1 (S.r j / (4 * R))) ^ (1 / 2 : ℝ)) := by
            change _ * (C1 * η * S.r j ^ (-α) * (max 1 (S.r j / (4 * R))) ^ (1 / 2 : ℝ)) = _
            ring
        _ ≤ C1 * η * |mom7MuBar S CS CT (k + 1)| * (S.r (k + 1) * S.r k ^ (-α)) :=
            mul_le_mul_of_nonneg_left harith
              (mul_nonneg (mul_nonneg hC1.le hη.le) (abs_nonneg _))
        _ = C1 * η * (|mom7MuBar S CS CT (k + 1)| * S.r (k + 1) * S.r k ^ (-α)) := by ring
        _ ≤ C1 * η * S.r k ^ (-(15 * K.tau α)) :=
            mul_le_mul_of_nonneg_left hsize (mul_nonneg hC1.le hη.le)
        _ ≤ max C1 (CS * C0) * η * S.r k ^ (-(15 * K.tau α)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le)
              (Real.rpow_nonneg hrk.le _)

end IsotropicDrift.Moments8

end
