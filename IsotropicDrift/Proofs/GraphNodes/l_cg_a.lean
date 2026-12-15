/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.CoarseGrainedMore.AdmissibleIdentity
public import IsotropicDrift.Foundations.CoarseGrained.Comparison
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
import IsotropicDrift.Foundations.CoarseGrained.ExistsUnique
import IsotropicDrift.Foundations.CoarseGrained.Inversion
import IsotropicDrift.Foundations.CoarseGrainedMeas.Minimizer
import IsotropicDrift.Foundations.CoarseGrainedMore.Potentials
import IsotropicDrift.Proofs.GraphNodes.l_cg_euler_lagrange

/-!
# Graph node `l.cg#a`

Section 6, on a bounded Lipschitz domain `U` (open, bounded, connected, nonempty, with
Lipschitz boundary; no convexity): the minimum in `e.cg.def` is attained at an a.e. unique
admissible `X = (p + ∇φ, q + g)`, there are `u, v ∈ H¹(U)` with `X₁ = ∇u + ∇v`,
`X₂ = c∇u - cᵗ∇v`, `∇·c∇u = 0 = ∇·cᵗ∇v`, every admissible field satisfies
`⨍ X₁ · X₂ = p · q` and `⨍ X · A_c X = 2 p · q + ⨍ |X₁ - s⁻¹(X₂ - k X₁)|²_s`, and
`P · A(U; c) P = 2 p · q + 4 ⨍ ∇v · s ∇v`.

The potentials come from the node `l.cg#euler-lagrange`.
-/

public section

open MeasureTheory Filter Set Matrix PDE
open scoped ENNReal Topology

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Construction IsotropicDrift.Foundations

variable {d : ℕ}

/-- **`l.cg#a`** (Section 6) on a bounded Lipschitz domain: the minimizer, its
uniqueness, the potentials `u, v` with both equations, and the energy of the minimum. -/
theorem graphNode_l_cg_a {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hconn : IsPreconnected U) (hne : U.Nonempty)
    (hL : HasLipschitzBoundary U) {c : Vec d → Mat d} {μ M : ℝ} (h : EllipticOn U c μ M)
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained U c A)
    (p q : Vec d) :
    ∃ (φ : H10Function U) (g : Vec d → Vec d), IsSolenoidalZero U g ∧
      (1 / 2 : ℝ) * (Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q)) =
        ⨍ x in U, (1 / 2 : ℝ) *
          (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
            (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x))) ∧
      (∀ (φ' : H10Function U) (g' : Vec d → Vec d), IsSolenoidalZero U g' →
        (∀ e ∈ cgEnergies U c p q,
          (⨍ x in U, (1 / 2 : ℝ) *
            (Sum.elim (p + φ'.toH1Function.grad x) (q + g' x) ⬝ᵥ
              (blockMatrix (c x) *ᵥ
                Sum.elim (p + φ'.toH1Function.grad x) (q + g' x)))) ≤ e) →
        (∀ᵐ x ∂volume.restrict U, φ'.toH1Function.grad x = φ.toH1Function.grad x) ∧
          ∀ᵐ x ∂volume.restrict U, g' x = g x) ∧
      ∃ u v : H1Function U,
        (∀ᵐ x ∂volume.restrict U, p + φ.toH1Function.grad x = u.grad x + v.grad x) ∧
        (∀ᵐ x ∂volume.restrict U, q + g x = c x *ᵥ u.grad x - (c x)ᵀ *ᵥ v.grad x) ∧
        (∀ ψ : H10Function U,
          ∫ x in U, vecDot (c x *ᵥ u.grad x) (ψ.toH1Function.grad x) = 0) ∧
        (∀ ψ : H10Function U,
          ∫ x in U, vecDot ((c x)ᵀ *ᵥ v.grad x) (ψ.toH1Function.grad x) = 0) ∧
        Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q) =
          2 * (p ⬝ᵥ q) + 4 * ⨍ x in U, v.grad x ⬝ᵥ (symmPart (c x) *ᵥ v.grad x) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hV : 0 < volume.real U :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne
  obtain ⟨φ, g, hg, he⟩ := (hA.2 p q).1
  have hmin : ∀ e ∈ cgEnergies U c p q,
      (⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) ≤ e := by
    intro e he'
    rw [← he]
    exact (hA.2 p q).2 he'
  obtain ⟨-, -, u, v, -, -, -, -, h1, h2, -, h3, h4, h5⟩ :=
    graphNode_l_cg_euler_lagrange hU hUb hconn hne hL h p q φ hg hmin
  refine ⟨φ, g, hg, he, fun φ' g' hg' hmin' => ?_, u, v, h1, h2, h3, h4, ?_⟩
  · exact minimizer_unique_ae_of_bounded_open hU hUb hne h p q φ' φ hg' hg hmin' hmin
  have hid := setIntegral_admissible_energy hU hUb h p q φ hg
  have hR : ∫ x in U, cgSymmNormSq (c x) ((p + φ.toH1Function.grad x) -
        cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x)) =
      4 * ∫ x in U, v.grad x ⬝ᵥ (symmPart (c x) *ᵥ v.grad x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h5] with x hx
    rw [hx]
    unfold cgSymmNormSq
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hR] at hid
  rw [setAverage_eq, integral_const_mul, smul_eq_mul, hid] at he
  rw [setAverage_eq, smul_eq_mul]
  have h2' : (volume.real U)⁻¹ * (volume.real U * (p ⬝ᵥ q)) = p ⬝ᵥ q := by
    rw [← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  linear_combination 2 * he + 2 * h2'

/-- **`l.cg#a`**, the identities for every admissible field: `⨍ X₁ · X₂ = p · q` and
`⨍ X · A_c X = 2 p · q + ⨍ |X₁ - s⁻¹(X₂ - k X₁)|²_s`. -/
theorem graphNode_l_cg_a_admissible {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) {c : Vec d → Mat d} {μ M : ℝ}
    (h : EllipticOn U c μ M) (p q : Vec d) (φ : H10Function U) {g : Vec d → Vec d}
    (hg : IsSolenoidalZero U g) :
    (⨍ x in U, vecDot (p + φ.toH1Function.grad x) (q + g x)) = vecDot p q ∧
      (⨍ x in U, Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x))) =
        2 * (p ⬝ᵥ q) + ⨍ x in U, cgSymmNormSq (c x) ((p + φ.toH1Function.grad x) -
          cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x)) := by
  have hV : 0 < volume.real U :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne
  refine ⟨?_, ?_⟩
  · rw [setAverage_eq, smul_eq_mul, setIntegral_vecDot_admissible hU hUb φ hg p q,
      ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  · rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      setIntegral_admissible_energy hU hUb h p q φ hg, mul_add]
    congr 1
    field_simp

/-- **`l.cg#a`**, existence of the coarse-grained matrix on a bounded open set. -/
theorem graphNode_l_cg_a_exists {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {c : Vec d → Mat d} {μ M : ℝ} (h : EllipticOn U c μ M) :
    ∃ A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ, IsCoarseGrained U c A := by
  obtain ⟨A, hA, -⟩ := existsUnique_coarseGrained hU hUb h.aestronglyMeasurable h.pos
    h.bound h.elliptic
  exact ⟨A, hA⟩

end IsotropicDrift.GraphNodes

end
