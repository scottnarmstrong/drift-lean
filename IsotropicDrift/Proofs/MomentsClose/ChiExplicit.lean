/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Proofs.Density.DensityScales
import IsotropicDrift.Proofs.Excess.StageScales
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The bound `|log χ_j| ≤ l_j` with an explicit `l` (Section 14)

`chi_log_sum` returns an existential `l`, which may depend on the realization. The moment argument
needs one sequence `l` for all realizations, so the proof of `chi_log_sum` is redone here with
the explicit sequence `l_n = 2 ε_0 2^{-n}`. The scale input is the last clause of
`DensityScales` (`Λ_n M_g ≤ 10⁻⁴ r_n^{1.1δ₁ - 1.5τ}`), which is at most `ε_n`, and `ε_{n+1} ≤ ε_n/2`.
The bound clause of `p.update(a)` is used as in `chi_log_sum`; `hvol` (`V_ext` has positive volume)
is `vext_volume_pos`.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The explicit bound for `|log χ_n|`. -/
noncomputable def chiLogBound (p : ConstructionParams d) (n : ℕ) : ℝ :=
  2 * (p.S.eps 0 * (1 / 2) ^ n)

private theorem eps_nonneg_close (p : ConstructionParams d) (n : ℕ) : 0 ≤ p.S.eps n := by
  have hr1 := scale_one_le_r p.S n
  unfold ScaleParameters.eps
  exact div_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hr1).le _) (by norm_num)

private theorem eps_zero_le_close (p : ConstructionParams d) : p.S.eps 0 ≤ 1 / 10 ^ 4 := by
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  unfold ScaleParameters.eps
  have : p.S.r 0 ^ (-p.K.tau p.α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (scale_one_le_r p.S 0) (by linarith only [hτ])
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  exact this

/-- `Λ_n M_g ≤ ε_n` under the numerical facts of the density section. -/
theorem depth_Mg_le_eps {p : ConstructionParams d} (hd : 3 ≤ d) (h : DensityScales p) (n : ℕ) :
    p.E.cDepth ^ (n + 1) * Mg p n ≤ p.S.eps n := by
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hδ : p.K.delta1 p.α ≤ p.K.tau p.α / 6000 := by
    rw [p.K.delta1_eq]
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_le_div_of_nonneg_left hτ.le (by norm_num) (by linarith only [hd'])
  have hr1 := scale_one_le_r p.S n
  have h6 := h.2.2.2.2.2.2 n
  refine h6.trans ?_
  unfold ScaleParameters.eps
  have hexp : p.S.r n ^ (11 * p.K.delta1 p.α / 10 - 3 * p.K.tau p.α / 2) ≤
      p.S.r n ^ (-p.K.tau p.α) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδ, hτ])
  have h4 : (10 : ℝ) ^ (-4 : ℤ) = 1 / 10 ^ 4 := by norm_num
  rw [h4]
  calc 1 / 10 ^ 4 * p.S.r n ^ (11 * p.K.delta1 p.α / 10 - 3 * p.K.tau p.α / 2)
      ≤ 1 / 10 ^ 4 * p.S.r n ^ (-p.K.tau p.α) := by gcongr
    _ = _ := by ring

private theorem opNormLe_nonneg_close (hd : 0 < d) {M : PDE.Mat d} {B : ℝ} (h : OpNormLe M B) :
    0 ≤ B := by
  let e : PDE.Vec d := fun i => if i = ⟨0, hd⟩ then 1 else 0
  have he : 0 < PDE.vecEuclideanNorm e := by
    have : e ≠ 0 := fun h0 => by
      have := congrFun h0 ⟨0, hd⟩
      simp [e] at this
    exact (PDE.vecEuclideanNorm_pos_iff.mpr this)
  have := h e
  exact nonneg_of_mul_nonneg_left ((PDE.vecEuclideanNorm_nonneg _).trans this) he

private theorem abs_log_le_two_mul_close {y : ℝ} (hy : 0 < y) (h : |y - 1| ≤ 1 / 2) :
    |Real.log y| ≤ 2 * |y - 1| := by
  have h1 := Real.log_le_sub_one_of_pos hy
  have h2 := Real.one_sub_inv_le_log_of_pos hy
  have hy2 : 1 / 2 ≤ y := by linarith only [(abs_le.mp h).1]
  have h3 : 1 - y⁻¹ = (y - 1) / y := by field_simp
  rw [h3] at h2
  rw [abs_le]
  have hd : |(y - 1) / y| ≤ 2 * |y - 1| := by
    rw [abs_div, abs_of_pos hy, div_le_iff₀ hy]
    nlinarith only [abs_nonneg (y - 1), hy2]
  constructor
  · have := (abs_le.mp hd).1
    linarith only [h2, this]
  · have := le_abs_self (y - 1)
    nlinarith only [h1, this, abs_nonneg (y - 1)]

/-- (Section 14) For one stage: `|χ_n - 1| ≤ ε_n` and `|log χ_n| ≤ l_n`, from the bound clause of
`p.update(a)` (`hχ`) and `V_ext` of positive volume (`hvol`). -/
theorem chi_log_le_explicit {p : ConstructionParams d} (hd : 3 ≤ d) (hS : DensityScales p)
    (n : ℕ) {labels : Set (Label d)} (hvol : 0 < volume (Vext p labels))
    {χ : PDE.Vec d → ℝ} {J : PDE.Vec d → PDE.Mat d}
    (hχ : (∀ x, 0 < χ x) ∧ ∃ a b : ℝ, (∀ x, |χ x - 1| ≤ a) ∧
      (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ Vext p labels → OpNormLe (J x) b) ∧
      a + b ≤ p.E.cDepth ^ (n + 1) * Mg p n) :
    ∀ x, |Real.log (χ x)| ≤ chiLogBound p n := by
  have hd0 : 0 < d := by omega
  intro x
  obtain ⟨hpos, a, b, ha, hb, hab⟩ := hχ
  have hmeas : MeasurableSet (Vext p labels) := isClosed_closure.measurableSet.compl
  obtain ⟨x₀, hx₀, hx₀'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol.ne'
    ((ae_restrict_iff' hmeas).mpr hb)
  have hb0 : 0 ≤ b := opNormLe_nonneg_close hd0 hx₀'
  have hdm := depth_Mg_le_eps hd hS n
  have h1 : |χ x - 1| ≤ p.S.eps n := by linarith only [ha x, hab, hdm, hb0]
  have hdecay : ∀ k : ℕ, p.S.eps k ≤ p.S.eps 0 * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc p.S.eps (k + 1) ≤ p.S.eps k / 2 := hS.2.2.2.2.2.1 k
        _ ≤ p.S.eps 0 * (1 / 2) ^ k / 2 := by linarith only [ih]
        _ = _ := by rw [pow_succ]; ring
  have h2 := hdecay n
  have h3 : |χ x - 1| ≤ 1 / 2 := by
    have : p.S.eps n ≤ p.S.eps 0 := h2.trans
      (mul_le_of_le_one_right (eps_nonneg_close p 0) (pow_le_one₀ (by norm_num) (by norm_num)))
    linarith only [h1, this, eps_zero_le_close p]
  have := abs_log_le_two_mul_close (hpos x) h3
  unfold chiLogBound
  linarith only [this, h1, h2]

theorem chiLogBound_nonneg (p : ConstructionParams d) (n : ℕ) : 0 ≤ chiLogBound p n := by
  unfold chiLogBound
  have := eps_nonneg_close p 0
  positivity

/-- The partial sums of `l` are below `log 2`: `∑_{k<N} l_k ≤ 4 ε_0 < log 2`. -/
theorem sum_chiLogBound_le (p : ConstructionParams d) (N : ℕ) :
    ∑ k ∈ Finset.range N, chiLogBound p k ≤ Real.log 2 := by
  have hsum : Summable (fun n : ℕ => chiLogBound p n) :=
    (summable_geometric_two.mul_left _).mul_left 2
  refine (hsum.sum_le_tsum _ (fun k _ => chiLogBound_nonneg p k)).trans ?_
  unfold chiLogBound
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_two]
  have := Real.log_two_gt_d9
  have h0 := eps_zero_le_close p
  nlinarith only [h0, this]


/-- The hypothesis `hlsum` of `last_hit_density_moment` with the index shift `l_j = l(j-1)`:
`∑_{b<j≤t} l(j-1) ≤ log 2`. -/
theorem sum_Ioc_chiLogBound_le (p : ConstructionParams d) (b t : ℕ) :
    ∑ j ∈ Finset.Ioc b t, chiLogBound p (j - 1) ≤ Real.log 2 := by
  have hinj : Set.InjOn (fun j : ℕ => j - 1) (Finset.Ioc b t : Set ℕ) := by
    intro j hj j' hj' h
    simp only [Finset.coe_Ioc, Set.mem_Ioc] at hj hj'
    simp only at h
    omega
  rw [← Finset.sum_image (f := fun k => chiLogBound p k) hinj]
  refine le_trans ?_ (sum_chiLogBound_le p t)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => chiLogBound_nonneg p k)
  intro k hk
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
  rw [Finset.mem_Ioc] at hj
  exact Finset.mem_range.mpr (by omega)

end IsotropicDrift.Construction

end
