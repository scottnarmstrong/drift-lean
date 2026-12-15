/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Inversion
public import IsotropicDrift.Foundations.CoarseGrainedMore.ExpectedMatrix
public import IsotropicDrift.Foundations.CoarseGrainedMore.InversionSigma
import Mathlib.Algebra.Order.Star.Real

/-!
# Lemma `l.cg`(c): the inversion inequality for `A(U; c)` and `E A(U; c)`

The paper, Section 6.  Let `X = A(U; c)` or `X = E A(U; c)` for a random
coefficient field `c` with `E |A(U; c)| < ∞`, let `σ > 0`, `R(p, q) = (q, p)` and
`M = B_σ^{-1/2} X B_σ^{-1/2}`.  Then `M ≥ R M⁻¹ R`, and `𝓔(X; σ) ≤ x` implies
`M ≥ (1 + x)⁻¹ 1`.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}
  {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}

section Deterministic

/-- The squared Cauchy–Schwarz bound `|P · R P'|² ≤ (P · A P)(P' · A P')`. -/
theorem coarseGrained_swapBound (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty) (h : EllipticOn U c μ M) (hA : IsCoarseGrained U c A) :
    SwapBound A := fun P P' => by
  have h1 := coarseGrained_abs_pairing_swap_le hU hUb hne h hA P P'
  rw [← cgSwap_mulVec] at h1
  have h2 := sq_le_sq' (neg_le_of_abs_le (h1.trans le_rfl)) (le_of_abs_le h1)
  calc (P ⬝ᵥ (cgSwap d *ᵥ P')) ^ 2 ≤ (√(P ⬝ᵥ (A *ᵥ P)) * √(P' ⬝ᵥ (A *ᵥ P'))) ^ 2 := h2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (coarseGrained_quadratic_nonneg h hA P),
        Real.sq_sqrt (coarseGrained_quadratic_nonneg h hA P')]

/-- **Inversion** (`l.cg`(c)) for `X = A(U; c)`. -/
theorem coarseGrained_conj_inversion (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty) (h : EllipticOn U c μ M) (hA : IsCoarseGrained U c A) {σ : ℝ}
    (hσ : 0 < σ) :
    ((bSigmaInvSqrt σ * A * bSigmaInvSqrt σ) -
        cgSwap d * (bSigmaInvSqrt σ * A * bSigmaInvSqrt σ)⁻¹ * cgSwap d).PosSemidef ∧
      ∀ x : ℝ, matrixExcess A σ ≤ x →
        ((bSigmaInvSqrt σ * A * bSigmaInvSqrt σ) -
          (1 + x)⁻¹ • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).PosSemidef := by
  have hb := coarseGrained_swapBound hU hUb hne h hA
  have hpd := coarseGrained_posDef hU hUb hne h hA
  exact ⟨(hb.conj_swap_inv_le hpd hσ).2, fun x hx => hb.conj_ge_inv_smul_one_of_excess hpd hσ hx⟩

end Deterministic

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Copy of the private `abs_le_sqrt_mul_sqrt_of_forall` of `CoarseGrained/Inversion.lean`
(there private): an AM–GM bound for all scales gives the Cauchy–Schwarz bound. -/
private theorem abs_le_sqrt_mul_sqrt_of_forall' {x α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ t : ℝ, 0 < t → |x| ≤ (t * α + β / t) / 2) : |x| ≤ √α * √β := by
  have degenerate : ∀ γ : ℝ, 0 ≤ γ → (∀ t : ℝ, 0 < t → |x| ≤ γ / t / 2) → x = 0 := by
    intro γ hγ hx
    by_contra hne
    have hx0 : 0 < |x| := abs_pos.2 hne
    have h1 := hx ((γ + 1) / |x|) (by positivity)
    rw [div_div_eq_mul_div, div_div, le_div_iff₀ (by positivity)] at h1
    have : 0 < |x| * (γ + 2) := mul_pos hx0 (by linarith only [hγ])
    nlinarith only [h1, this]
  rcases hα.eq_or_lt with hα0 | hα0
  · have : x = 0 := degenerate β hβ fun t ht => by
      simpa [← hα0] using h t ht
    rw [this, abs_zero]; positivity
  rcases hβ.eq_or_lt with hβ0 | hβ0
  · have : x = 0 := degenerate α hα fun t ht => by
      have h' := h t⁻¹ (inv_pos.2 ht)
      rwa [← hβ0, zero_div, add_zero, inv_mul_eq_div] at h'
    rw [this, abs_zero]; positivity
  have ha := Real.sqrt_pos.2 hα0
  have hb := Real.sqrt_pos.2 hβ0
  refine (h (√β / √α) (div_pos hb ha)).trans (le_of_eq ?_)
  have e1 : √β / √α * α = √α * √β := by
    rw [div_mul_eq_mul_div, div_eq_iff ha.ne', mul_right_comm, Real.mul_self_sqrt hα,
      mul_comm]
  have e2 : β / (√β / √α) = √α * √β := by
    rw [div_div_eq_mul_div, div_eq_iff hb.ne', mul_assoc, Real.mul_self_sqrt hβ, mul_comm]
  rw [e1, e2]
  ring

omit [IsProbabilityMeasure P] in
theorem quadratic_expectedMatrix {ι : Type*} [Fintype ι] (A : Ω → Matrix ι ι ℝ)
    (hint : ∀ α β, Integrable (fun ω => A ω α β) P) (v : ι → ℝ) :
    v ⬝ᵥ (expectedMatrix A P *ᵥ v) = ∫ ω, v ⬝ᵥ (A ω *ᵥ v) ∂P := by
  simp only [dotProduct, mulVec, Finset.mul_sum, expectedMatrix, of_apply]
  have hi : ∀ α β, Integrable (fun ω => v α * (A ω α β * v β)) P := fun α β =>
    ((hint α β).mul_const (v β)).const_mul (v α)
  rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hi α β]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => hi α β]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_const_mul, integral_mul_const]

private theorem abs_le_amgm {s a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (h : s ^ 2 ≤ a * b) : |s| ≤ (t * a + b / t) / 2 := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have : (t * a + b / t) ^ 2 / 4 - a * b = ((t * a - b / t) / 2) ^ 2 := by
    field_simp
    ring
  nlinarith only [h, this, sq_nonneg ((t * a - b / t) / 2)]

variable {c : Ω → PDE.Vec d → PDE.Mat d} {A : Ω → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}

/-- The expectation of the coarse-grained matrices is symmetric, positive semidefinite and
satisfies the Cauchy–Schwarz bound of `l.cg`(c). -/
theorem expected_coarseGrained_swapBound (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty)
    (hA : ∀ᵐ ω ∂P, (∃ μ M : ℝ, EllipticOn U (c ω) μ M) ∧ IsCoarseGrained U (c ω) (A ω))
    (hint : ∀ α β, Integrable (fun ω => A ω α β) P) :
    (expectedMatrix A P).IsSymm ∧ (∀ v, 0 ≤ v ⬝ᵥ (expectedMatrix A P *ᵥ v)) ∧
      SwapBound (expectedMatrix A P) := by
  have hsymm : ∀ᵐ ω ∂P, (A ω).IsSymm := hA.mono fun ω h => h.2.1
  have hpsd : ∀ᵐ ω ∂P, ∀ v, 0 ≤ v ⬝ᵥ (A ω *ᵥ v) := hA.mono fun ω ⟨⟨_, _, h⟩, hω⟩ =>
    coarseGrained_quadratic_nonneg h hω
  have hb : ∀ᵐ ω ∂P, SwapBound (A ω) := hA.mono fun ω ⟨⟨_, _, h⟩, hω⟩ =>
    coarseGrained_swapBound hU hUb hne h hω
  have hqint : ∀ v : Fin d ⊕ Fin d → ℝ, Integrable (fun ω => v ⬝ᵥ (A ω *ᵥ v)) P := fun v => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
      ((hint α β).mul_const (v β)).const_mul (v α)
  refine ⟨?_, fun v => ?_, fun P1 P2 => ?_⟩
  · unfold Matrix.IsSymm
    ext α β
    simp only [transpose_apply, expectedMatrix, of_apply]
    refine integral_congr_ae (hsymm.mono fun ω h => ?_)
    exact (h.apply α β)
  · rw [quadratic_expectedMatrix A hint]
    exact integral_nonneg_of_ae (hpsd.mono fun ω h => h v)
  · set s : ℝ := P1 ⬝ᵥ (cgSwap d *ᵥ P2) with hs
    rw [quadratic_expectedMatrix A hint, quadratic_expectedMatrix A hint]
    have h0a : 0 ≤ ∫ ω, P1 ⬝ᵥ (A ω *ᵥ P1) ∂P := integral_nonneg_of_ae (hpsd.mono fun ω h => h P1)
    have h0b : 0 ≤ ∫ ω, P2 ⬝ᵥ (A ω *ᵥ P2) ∂P := integral_nonneg_of_ae (hpsd.mono fun ω h => h P2)
    have key : ∀ t : ℝ, 0 < t → |s| ≤
        (t * ∫ ω, P1 ⬝ᵥ (A ω *ᵥ P1) ∂P + (∫ ω, P2 ⬝ᵥ (A ω *ᵥ P2) ∂P) / t) / 2 := by
      intro t ht
      have hmono : ∫ _ : Ω, |s| ∂P ≤ ∫ ω, (t * (P1 ⬝ᵥ (A ω *ᵥ P1)) +
          (P2 ⬝ᵥ (A ω *ᵥ P2)) / t) / 2 ∂P := by
        refine integral_mono_ae (integrable_const _)
          ((((hqint P1).const_mul t).add ((hqint P2).div_const t)).div_const 2) ?_
        filter_upwards [hpsd, hb] with ω h1 h2
        exact abs_le_amgm (h1 P1) (h1 P2) ht (h2 P1 P2)
      rw [integral_const, probReal_univ, one_smul, integral_div, integral_add,
        integral_const_mul, integral_div] at hmono
      · exact hmono
      · exact (hqint P1).const_mul t
      · exact (hqint P2).div_const t
    have := abs_le_sqrt_mul_sqrt_of_forall' h0a h0b key
    calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      _ ≤ (√(∫ ω, P1 ⬝ᵥ (A ω *ᵥ P1) ∂P) * √(∫ ω, P2 ⬝ᵥ (A ω *ᵥ P2) ∂P)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt h0a, Real.sq_sqrt h0b]

/-- **Inversion** (`l.cg`(c)) for `X = E A(U; c)`. -/
theorem expected_coarseGrained_conj_inversion (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty)
    (hA : ∀ᵐ ω ∂P, (∃ μ M : ℝ, EllipticOn U (c ω) μ M) ∧ IsCoarseGrained U (c ω) (A ω))
    (hint : ∀ α β, Integrable (fun ω => A ω α β) P) {σ : ℝ} (hσ : 0 < σ) :
    ((bSigmaInvSqrt σ * expectedMatrix A P * bSigmaInvSqrt σ) -
        cgSwap d * (bSigmaInvSqrt σ * expectedMatrix A P * bSigmaInvSqrt σ)⁻¹ *
          cgSwap d).PosSemidef ∧
      ∀ x : ℝ, matrixExcess (expectedMatrix A P) σ ≤ x →
        ((bSigmaInvSqrt σ * expectedMatrix A P * bSigmaInvSqrt σ) -
          (1 + x)⁻¹ • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).PosSemidef := by
  obtain ⟨hsymm, hpsd, hb⟩ := expected_coarseGrained_swapBound hU hUb hne hA hint
  have hpd := hb.posDef hsymm hpsd
  exact ⟨(hb.conj_swap_inv_le hpd hσ).2, fun x hx => hb.conj_ge_inv_smul_one_of_excess hpd hσ hx⟩

end Random

end IsotropicDrift.Foundations
