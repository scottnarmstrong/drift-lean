/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Potentials
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrained.EnergyForm

/-!
# Linear dependence of the minimizer on the load

The paper, Lemma `l.cg`(a): the minimizer of `e.cg.def` depends linearly on
`P = (p, q)`.  If `(φᵢ, gᵢ)` are minimizers for `Pᵢ` and `(φ, g)` for `P₁ + t P₂`, then
`∇φ = ∇φ₁ + t ∇φ₂` and `g = g₁ + t g₂` almost everywhere.  The proof polarizes the minimal
energy `½ P · A P`: the cross energy of the two minimizers is `P₁ · A P₂`, so the
combination of the minimizers has the minimal energy, and the minimizer is unique.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}

theorem IsSolenoidalZero.add_smul {g₁ g₂ : PDE.Vec d → PDE.Vec d} (h₁ : IsSolenoidalZero U g₁)
    (h₂ : IsSolenoidalZero U g₂) (t : ℝ) :
    IsSolenoidalZero U (fun x => g₁ x + t • g₂ x) := by
  refine ⟨fun i => ?_, fun ψ => ?_⟩
  · refine MemLp.ae_eq (Filter.Eventually.of_forall fun x => ?_)
      ((h₁.1 i).add ((h₂.1 i).const_mul t))
    simp
  · have hi : ∀ g : PDE.Vec d → PDE.Vec d, IsSolenoidalZero U g →
        Integrable (fun x => PDE.vecDot (g x) (ψ.grad x)) (volume.restrict U) := fun g hg =>
      integrable_finsetSum _ fun i _ => (hg.1 i).integrable_mul (ψ.gradMemL2 i)
    have e : ∀ x, PDE.vecDot (g₁ x + t • g₂ x) (ψ.grad x) =
        PDE.vecDot (g₁ x) (ψ.grad x) + t * PDE.vecDot (g₂ x) (ψ.grad x) := by
      intro x
      simp only [PDE.vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    simp only [e]
    rw [integral_add (hi g₁ h₁) ((hi g₂ h₂).const_mul t), integral_const_mul, h₁.2 ψ, h₂.2 ψ]
    ring

/-- Combination of admissible pairs. -/
theorem exists_admissible_combo (φ₁ φ₂ : PDE.H10Function U) (t : ℝ) :
    ∃ φ : PDE.H10Function U,
      φ.toH1Function.grad = fun x => φ₁.toH1Function.grad x + t • φ₂.toH1Function.grad x := by
  obtain ⟨ψ, hψ⟩ := exists_h10_smul t φ₂
  obtain ⟨φ, hφ⟩ := exists_h10_add φ₁ ψ
  refine ⟨φ, ?_⟩
  rw [hφ]
  funext x
  rw [hψ, PDE.H1Function.smul_grad]

/-- Expansion of a quadratic form of a symmetric matrix along a combination. -/
theorem quad_combo {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm) (u v : ι → ℝ)
    (t : ℝ) : (u + t • v) ⬝ᵥ (B *ᵥ (u + t • v)) =
      u ⬝ᵥ (B *ᵥ u) + 2 * t * (u ⬝ᵥ (B *ᵥ v)) + t ^ 2 * (v ⬝ᵥ (B *ᵥ v)) := by
  have hsym : v ⬝ᵥ (B *ᵥ u) = u ⬝ᵥ (B *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq, dotProduct_comm]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hsym]
  ring

/-- Polarization of the energy density integral. -/
theorem integral_combo_energy (h : EllipticOn U c μ M)
    {Y Z : PDE.Vec d → Fin d ⊕ Fin d → ℝ}
    (hY : ∀ α, MemLp (fun x => Y x α) 2 (volume.restrict U))
    (hZ : ∀ α, MemLp (fun x => Z x α) 2 (volume.restrict U)) (t : ℝ) :
    ∫ x in U, (Y x + t • Z x) ⬝ᵥ (blockMatrix (c x) *ᵥ (Y x + t • Z x)) =
      (∫ x in U, Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Y x)) +
        2 * t * (∫ x in U, Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x)) +
        t ^ 2 * (∫ x in U, Z x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x)) := by
  have hYY := h.integrable_pairing hY hY
  have hYZ := h.integrable_pairing hY hZ
  have hZZ := h.integrable_pairing hZ hZ
  have hpt : ∀ x, (Y x + t • Z x) ⬝ᵥ (blockMatrix (c x) *ᵥ (Y x + t • Z x)) =
      Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Y x) + 2 * t * (Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x)) +
        t ^ 2 * (Z x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x)) := fun x =>
    quad_combo (isSymm_blockMatrix (c x)) _ _ t
  simp only [hpt]
  have h1 : Integrable (fun x => Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Y x) +
      2 * t * (Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x))) (volume.restrict U) :=
    hYY.add (hYZ.const_mul _)
  rw [integral_add h1 (hZZ.const_mul _), integral_add hYY (hYZ.const_mul _),
    integral_const_mul, integral_const_mul]

theorem elim_add_smul (p₁ q₁ p₂ q₂ a₁ b₁ a₂ b₂ : PDE.Vec d) (t : ℝ) :
    Sum.elim (p₁ + t • p₂ + (a₁ + t • a₂)) (q₁ + t • q₂ + (b₁ + t • b₂)) =
      Sum.elim (p₁ + a₁) (q₁ + b₁) + t • Sum.elim (p₂ + a₂) (q₂ + b₂) := by
  funext α
  cases α <;> simp <;> ring

/-- The energy integral of a combination of admissible pairs. -/
theorem integral_combo_admissible (hUb : Bornology.IsBounded U) (h : EllipticOn U c μ M)
    (p₁ q₁ p₂ q₂ : PDE.Vec d) (φ₁ φ₂ φ : PDE.H10Function U) {g₁ g₂ g : PDE.Vec d → PDE.Vec d}
    (hg₁ : IsSolenoidalZero U g₁) (hg₂ : IsSolenoidalZero U g₂) (t : ℝ)
    (hφ : φ.toH1Function.grad = fun x => φ₁.toH1Function.grad x + t • φ₂.toH1Function.grad x)
    (hg : ∀ x, g x = g₁ x + t • g₂ x) :
    ∫ x in U, Sum.elim (p₁ + t • p₂ + φ.toH1Function.grad x) (q₁ + t • q₂ + g x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₁ + t • p₂ + φ.toH1Function.grad x)
          (q₁ + t • q₂ + g x)) =
      (∫ x in U, Sum.elim (p₁ + φ₁.toH1Function.grad x) (q₁ + g₁ x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₁ + φ₁.toH1Function.grad x) (q₁ + g₁ x))) +
      2 * t * (∫ x in U, Sum.elim (p₁ + φ₁.toH1Function.grad x) (q₁ + g₁ x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₂ + φ₂.toH1Function.grad x) (q₂ + g₂ x))) +
      t ^ 2 * (∫ x in U, Sum.elim (p₂ + φ₂.toH1Function.grad x) (q₂ + g₂ x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₂ + φ₂.toH1Function.grad x) (q₂ + g₂ x))) := by
  rw [← integral_combo_energy h (memLp_admissible hUb p₁ q₁ φ₁ hg₁)
    (memLp_admissible hUb p₂ q₂ φ₂ hg₂) t]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have := elim_add_smul p₁ q₁ p₂ q₂ (φ₁.toH1Function.grad x) (g₁ x) (φ₂.toH1Function.grad x)
    (g₂ x) t
  simp only [hφ, hg x, this]

theorem elim_load_combo (p₁ q₁ p₂ q₂ : PDE.Vec d) (t : ℝ) :
    Sum.elim (p₁ + t • p₂) (q₁ + t • q₂) = Sum.elim p₁ q₁ + t • Sum.elim p₂ q₂ := by
  funext α
  cases α <;> simp

/-- **Linear dependence on the load** (`l.cg`(a)). -/
theorem minimizer_linear_ae (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hconv : Convex ℝ U)
    (hne : U.Nonempty) (h : EllipticOn U c μ M)
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained U c A)
    (p₁ q₁ p₂ q₂ : PDE.Vec d) (t : ℝ) (φ₁ φ₂ φ : PDE.H10Function U)
    {g₁ g₂ g : PDE.Vec d → PDE.Vec d} (hg₁ : IsSolenoidalZero U g₁)
    (hg₂ : IsSolenoidalZero U g₂) (hg : IsSolenoidalZero U g)
    (he₁ : (1 / 2 : ℝ) * (Sum.elim p₁ q₁ ⬝ᵥ (A *ᵥ Sum.elim p₁ q₁)) =
      ⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p₁ + φ₁.toH1Function.grad x) (q₁ + g₁ x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₁ + φ₁.toH1Function.grad x) (q₁ + g₁ x))))
    (he₂ : (1 / 2 : ℝ) * (Sum.elim p₂ q₂ ⬝ᵥ (A *ᵥ Sum.elim p₂ q₂)) =
      ⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p₂ + φ₂.toH1Function.grad x) (q₂ + g₂ x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₂ + φ₂.toH1Function.grad x) (q₂ + g₂ x))))
    (he : (1 / 2 : ℝ) * (Sum.elim (p₁ + t • p₂) (q₁ + t • q₂) ⬝ᵥ
        (A *ᵥ Sum.elim (p₁ + t • p₂) (q₁ + t • q₂))) =
      ⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p₁ + t • p₂ + φ.toH1Function.grad x) (q₁ + t • q₂ + g x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₁ + t • p₂ + φ.toH1Function.grad x)
          (q₁ + t • q₂ + g x)))) :
    (∀ᵐ x ∂volume.restrict U, φ.toH1Function.grad x = φ₁.toH1Function.grad x +
      t • φ₂.toH1Function.grad x) ∧ ∀ᵐ x ∂volume.restrict U, g x = g₁ x + t • g₂ x := by
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hV : 0 < volume.real U :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne
  set V := volume.real U with hVdef
  set P₁ : Fin d ⊕ Fin d → ℝ := Sum.elim p₁ q₁ with hP₁
  set P₂ : Fin d ⊕ Fin d → ℝ := Sum.elim p₂ q₂ with hP₂
  set I₁₁ := ∫ x in U, Sum.elim (p₁ + φ₁.toH1Function.grad x) (q₁ + g₁ x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₁ + φ₁.toH1Function.grad x) (q₁ + g₁ x)) with hI₁₁
  set I₁₂ := ∫ x in U, Sum.elim (p₁ + φ₁.toH1Function.grad x) (q₁ + g₁ x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₂ + φ₂.toH1Function.grad x) (q₂ + g₂ x)) with hI₁₂
  set I₂₂ := ∫ x in U, Sum.elim (p₂ + φ₂.toH1Function.grad x) (q₂ + g₂ x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₂ + φ₂.toH1Function.grad x) (q₂ + g₂ x)) with hI₂₂
  have hAs : A.IsSymm := hA.1
  have ha₁₁ : P₁ ⬝ᵥ (A *ᵥ P₁) = V⁻¹ * I₁₁ := by
    rw [setAverage_eq, integral_const_mul, smul_eq_mul] at he₁
    linarith only [he₁]
  have ha₂₂ : P₂ ⬝ᵥ (A *ᵥ P₂) = V⁻¹ * I₂₂ := by
    rw [setAverage_eq, integral_const_mul, smul_eq_mul] at he₂
    linarith only [he₂]
  -- the energy of a combination, and its comparison with the minimum
  have key : ∀ s : ℝ, ∃ φs : PDE.H10Function U, ∃ gs : PDE.Vec d → PDE.Vec d,
      φs.toH1Function.grad = (fun x => φ₁.toH1Function.grad x + s • φ₂.toH1Function.grad x) ∧
      IsSolenoidalZero U gs ∧ (∀ x, gs x = g₁ x + s • g₂ x) ∧
      (1 / 2 : ℝ) * ((P₁ + s • P₂) ⬝ᵥ (A *ᵥ (P₁ + s • P₂))) ≤
        (1 / 2 : ℝ) * (V⁻¹ * (I₁₁ + 2 * s * I₁₂ + s ^ 2 * I₂₂)) ∧
      (⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p₁ + s • p₂ + φs.toH1Function.grad x)
          (q₁ + s • q₂ + gs x) ⬝ᵥ (blockMatrix (c x) *ᵥ Sum.elim (p₁ + s • p₂ + φs.toH1Function.grad x)
          (q₁ + s • q₂ + gs x))) = (1 / 2 : ℝ) * (V⁻¹ * (I₁₁ + 2 * s * I₁₂ + s ^ 2 * I₂₂))) := by
    intro s
    obtain ⟨φs, hφs⟩ := exists_admissible_combo φ₁ φ₂ s
    have hgs := hg₁.add_smul hg₂ s
    have hint := integral_combo_admissible hUb h p₁ q₁ p₂ q₂ φ₁ φ₂ φs hg₁ hg₂ s hφs
      (g := fun x => g₁ x + s • g₂ x) (fun _ => rfl)
    have havg : (⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p₁ + s • p₂ + φs.toH1Function.grad x)
          (q₁ + s • q₂ + (g₁ x + s • g₂ x)) ⬝ᵥ (blockMatrix (c x) *ᵥ
            Sum.elim (p₁ + s • p₂ + φs.toH1Function.grad x) (q₁ + s • q₂ + (g₁ x + s • g₂ x))))) =
        (1 / 2 : ℝ) * (V⁻¹ * (I₁₁ + 2 * s * I₁₂ + s ^ 2 * I₂₂)) := by
      rw [setAverage_eq, integral_const_mul, smul_eq_mul, hint]
      ring
    refine ⟨φs, fun x => g₁ x + s • g₂ x, hφs, hgs, fun _ => rfl, ?_, havg⟩
    rw [← havg]
    have := (hA.2 (p₁ + s • p₂) (q₁ + s • q₂)).2 ⟨φs, _, hgs, rfl⟩
    rw [elim_load_combo p₁ q₁ p₂ q₂ s] at this
    exact this
  have hcross : V⁻¹ * I₁₂ = P₁ ⬝ᵥ (A *ᵥ P₂) := by
    obtain ⟨_, _, _, _, _, hp, _⟩ := key 1
    obtain ⟨_, _, _, _, _, hm, _⟩ := key (-1)
    rw [quad_combo hAs] at hp hm
    rw [ha₁₁, ha₂₂] at hp hm
    simp only [mul_add] at hp hm
    apply le_antisymm
    · linarith only [hm]
    · linarith only [hp]
  obtain ⟨φt, gt, hφt, hgt, hgt_eq, -, havg⟩ := key t
  have hEt : (1 / 2 : ℝ) * (V⁻¹ * (I₁₁ + 2 * t * I₁₂ + t ^ 2 * I₂₂)) =
      (1 / 2 : ℝ) * (Sum.elim (p₁ + t • p₂) (q₁ + t • q₂) ⬝ᵥ
        (A *ᵥ Sum.elim (p₁ + t • p₂) (q₁ + t • q₂))) := by
    rw [elim_load_combo, quad_combo hAs, ha₁₁, ha₂₂]
    simp only [mul_add]
    have : V⁻¹ * (2 * t * I₁₂) = 2 * t * (V⁻¹ * I₁₂) := by ring
    have h2 : V⁻¹ * (t ^ 2 * I₂₂) = t ^ 2 * (V⁻¹ * I₂₂) := by ring
    rw [this, h2, hcross]
  have hmin : ∀ e ∈ cgEnergies U c (p₁ + t • p₂) (q₁ + t • q₂),
      (⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p₁ + t • p₂ + φ.toH1Function.grad x) (q₁ + t • q₂ + g x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₁ + t • p₂ + φ.toH1Function.grad x)
          (q₁ + t • q₂ + g x)))) ≤ e := by
    intro e he'
    rw [← he]
    exact (hA.2 _ _).2 he'
  have hmin' : ∀ e ∈ cgEnergies U c (p₁ + t • p₂) (q₁ + t • q₂),
      (⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p₁ + t • p₂ + φt.toH1Function.grad x)
        (q₁ + t • q₂ + gt x) ⬝ᵥ (blockMatrix (c x) *ᵥ Sum.elim (p₁ + t • p₂ + φt.toH1Function.grad x)
          (q₁ + t • q₂ + gt x)))) ≤ e := by
    intro e he'
    rw [havg, hEt]
    exact (hA.2 _ _).2 he'
  obtain ⟨e1, e2⟩ := minimizer_unique_ae hU hUb hconv hne h (p₁ + t • p₂) (q₁ + t • q₂) φ φt hg
    hgt hmin hmin'
  refine ⟨?_, ?_⟩
  · filter_upwards [e1] with x hx
    rw [hx, hφt]
  · filter_upwards [e2] with x hx
    rw [hx, hgt_eq]

end IsotropicDrift.Foundations
