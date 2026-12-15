/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.CostParts
public import IsotropicDrift.Foundations.MomentComb.Cost
import Mathlib.Tactic.Linarith

/-! # The cost of the realized tree (Section 14, `e.mom.cost`)

"By `(e.mom.transfer)`, `X⁺_{i-1} ≤ C_T (X_i + X⁺_i)`. Unrolling, and using monotonicity,
`∑_{i=0}^I μ_i (X_i + X⁺_i) ≤ ∑_{k=1}^I μ̄_k X_k + μ̄_I X⁺_I` with `μ̄_k := (k+1) C_T^k μ_k`. Insert
`(e.mom.sparse)` and `(e.mom.leaf)` into `(e.mom.cover)`, and use
`‖β_{m_b} - β_{m_h}‖ ≤ ∑_{j ≥ h} ‖Δ_j‖` and `∑_{U ∈ 𝒬_i} m(U) ≤ 5^d B_{i-1}`. With Step 2 this gives
`log (M_b / (2 H_0^{N^core})) ≤ C_S ∑ n_i + 5^d C_S ∑ B_h + Φ`."

`cost_bound`: `C_T = C_T(d)` is quantified first. Everything else is a hypothesis in printed form:
* `hsparse`: `e.mom.sparse` (Section 14 ff): `osc_{G_U} f ≤ C_S (1 + m(U)) +
  C_S L_h^{1/2} T_0^3 R_U ‖β_{m_b} - β_{m_h}‖_{L^{2d}(4U)}`, `T_0 = r_h^{δ₁}`, for the sparse `U`;
* `hleaf`: `e.mom.leaf` (Section 14): `osc_{2.6u} f ≤ C_S (1 + r_0 ‖β_{m_0}‖ + ∑_{j<b} r_0 ‖Δ_j‖)` for
  `u ∈ 𝒬_0`;
* `htri`: the triangle inequality `‖β_{m_b} - β_{m_h}‖ ≤ ∑_{j ≥ h} ‖Δ_j‖` (Section 14);
* `hψ`, `hnorm`: the definition of `ψ` and the overlap bound of `transfer_step`;
* `hμmono`: "this sequence is nondecreasing" (Section 14), a property of the scales;
* `hM`, `hAn`: Step 2 (`|f(p_obs)| = log M_b`, `|f(x_A)| ≤ log(2 H_0^{N^core})`);
and, as in `cover_bound`, `RootOK`, `Admissible` (the printed requirements on the new points),
`Antitone Ω`, and the continuity of `f`.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Foundations.MomentComb

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Env

variable {E : Env d} {C : Choice d} {R : Root d}

theorem cost_bound (hd : 1 ≤ d) :
    ∃ CT : ℝ, 1 ≤ CT ∧ ∀ (E : Env d) (C : Choice d) (R : Root d) (b : ℕ)
      (G : ℕ → LCube d → ℝ) (Dβ β0 : LCube d → ℝ) (CS δ M A : ℝ),
      RootOK E R → Admissible E C R → Antitone E.Ω → Continuous E.f → R.I < b → 1 ≤ CS →
      (∀ j U, 0 ≤ G j U) → Monotone (E.muc CS δ) →
      (∀ h u, E.ψ h u = ∑ j ∈ Finset.Ico h b, E.fr.r h * G j (E.fr.cellCube h u)) →
      (∀ i < R.I, ∀ U ∈ E.Q C R (i + 1), ∀ j ∈ Finset.Ico i b,
        (∑ u ∈ cellsIn (5 / 2) U, G j (E.fr.cellCube i u) ^ (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
          2 * (U.n : ℝ) ^ (1 / 2 : ℝ) * G j U) →
      (∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, ¬E.Dense U →
        E.osc (E.goodSet U) ≤ CS * (1 + (E.m U : ℝ)) +
          CS * (E.fr.L (i - 1) : ℝ) ^ (1 / 2 : ℝ) * (E.fr.r (i - 1) ^ δ) ^ 3 * E.fr.side U *
            Dβ U) →
      (∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, Dβ U ≤ ∑ j ∈ Finset.Ico (i - 1) b, G j U) →
      (∀ u ∈ E.Q C R 0, E.osc (E.fr.scaled (13 / 5) u) ≤
        CS * (1 + E.fr.r 0 * β0 u + ∑ j ∈ Finset.range b, E.fr.r 0 * G j u)) →
      |E.f R.pobs| = M → |E.f R.xA| ≤ A →
      M - A ≤ CS * (∑ i ∈ range (R.I + 1), ((E.Q C R i).card : ℝ)) +
        5 ^ d * CS * (∑ h ∈ range R.I, ((E.Bset C R h).card : ℝ)) +
        ((∑ k ∈ range R.I, (((k + 1 : ℕ) : ℝ) + 1) * CT ^ (k + 1) * E.muc CS δ (k + 1) *
            E.Xc C R G (k + 1)) +
          ((R.I : ℝ) + 1) * CT ^ R.I * E.muc CS δ R.I * E.Yc C R G b R.I +
          CS * ∑ u ∈ E.Q C R 0, E.fr.r 0 * β0 u) := by
  classical
  obtain ⟨CT, hCT, htr⟩ := transfer_step hd
  refine ⟨CT, hCT, ?_⟩
  intro E C R b G Dβ β0 CS δ M A hR hA hΩ hf hb hCS hG hμmono hψ hnorm hsparse htri hleaf hM hAn
  have hμ0 : 0 ≤ E.muc CS δ 0 := by simp [muc]; linarith only [hCS]
  have hX : ∀ i ≤ R.I, 0 ≤ E.Xc C R G i := by
    intro i _
    unfold Xc
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun U _ => mul_nonneg (side_nonneg (E := E) U) (hG _ U)
  have hY : ∀ i ≤ R.I, 0 ≤ E.Yc C R G b i := by
    intro i _
    exact Finset.sum_nonneg fun U _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (side_nonneg (E := E) U) (hG _ U)
  have htransfer : ∀ i < R.I, E.Yc C R G b i ≤ CT * (E.Xc C R G (i + 1) + E.Yc C R G b (i + 1)) := by
    intro i hi
    refine Yc_le hR b G hG CT hψ ?_ hi (by omega)
    intro i' hi' U hU
    exact htr E C R (Finset.Ico i' b) (fun j h u => G j (E.fr.cellCube h u)) G hR hA
      (fun j h u => hG _ _) hG i' hi' (fun u => hψ i' u) U hU (hnorm i' hi' U hU)
  have hmarks : ∀ i < R.I, ∑ U ∈ E.Q C R (i + 1), (E.marks U).card ≤ 5 ^ d * (E.Bset C R i).card := by
    intro i hi
    refine sum_card_le_mul_of_incidence (E.Q C R (i + 1)) (E.Bset C R i) E.marks (5 ^ d)
      (fun u hu => ?_) (fun v _ => incidence_le hR hi)
    unfold Bset
    exact Finset.subset_biUnion_of_mem E.marks hu
  have hcover_bd := cover_bound hR hA hf
  have hI := hR.I_pos
  have hsp : ∀ i < R.I, ∑ U ∈ E.sparseQ C R (i + 1), E.osc (E.goodSet U) ≤
      CS * ((E.Q C R (i + 1)).card : ℝ) + CS * ∑ U ∈ E.Q C R (i + 1), (E.m U : ℝ) +
        E.muc CS δ (i + 1) * (E.Xc C R G (i + 1) + E.Yc C R G b (i + 1)) :=
    fun i hi => sparse_level_le b hb G Dβ CS δ hCS hG hμ0 hμmono hsparse htri hi
  have hlf := leaf_level_le hR b G β0 CS δ hleaf
  refine comparison_cost d R.I CS CT M A (CS * ∑ u ∈ E.Q C R 0, E.fr.r 0 * β0 u)
    (fun i => (E.Q C R i).card) (fun h => (E.Bset C R h).card)
    (fun h => ∑ U ∈ E.Q C R (h + 1), (E.marks U).card) (E.Xc C R G) (E.Yc C R G b) (E.muc CS δ)
    hCS (by linarith only [hCT]) hX hY hμ0 hμmono (Xc_zero G) htransfer
    (fun i hi => hmarks i hi) ?_
  -- the hypothesis of `comparison_cost`
  have hMA : M ≤ A + |E.f R.pobs - E.f R.xA| := by
    have := abs_sub_abs_le_abs_sub (E.f R.pobs) (E.f R.xA)
    rw [← hM]
    linarith only [this, hAn]
  have hsum1 : ∑ i ∈ range (R.I + 1), ((E.Q C R i).card : ℝ) =
      ∑ i ∈ range R.I, ((E.Q C R (i + 1)).card : ℝ) + ((E.Q C R 0).card : ℝ) :=
    Finset.sum_range_succ' _ _
  have hsum2 : ∑ i ∈ range (R.I + 1), E.muc CS δ i * (E.Xc C R G i + E.Yc C R G b i) =
      ∑ i ∈ range R.I, E.muc CS δ (i + 1) * (E.Xc C R G (i + 1) + E.Yc C R G b (i + 1)) +
        E.muc CS δ 0 * (E.Xc C R G 0 + E.Yc C R G b 0) :=
    Finset.sum_range_succ' _ _
  have hsumsp : ∑ i ∈ range R.I, ∑ U ∈ E.sparseQ C R (i + 1), E.osc (E.goodSet U) ≤
      ∑ i ∈ range R.I, (CS * ((E.Q C R (i + 1)).card : ℝ) +
        CS * ∑ U ∈ E.Q C R (i + 1), (E.m U : ℝ) +
        E.muc CS δ (i + 1) * (E.Xc C R G (i + 1) + E.Yc C R G b (i + 1))) :=
    Finset.sum_le_sum fun i hi => hsp i (Finset.mem_range.mp hi)
  have hdist : ∑ i ∈ range R.I, (CS * ((E.Q C R (i + 1)).card : ℝ) +
        CS * ∑ U ∈ E.Q C R (i + 1), (E.m U : ℝ) +
        E.muc CS δ (i + 1) * (E.Xc C R G (i + 1) + E.Yc C R G b (i + 1))) =
      CS * ∑ i ∈ range R.I, ((E.Q C R (i + 1)).card : ℝ) +
        CS * ∑ i ∈ range R.I, ∑ U ∈ E.Q C R (i + 1), (E.m U : ℝ) +
        ∑ i ∈ range R.I, E.muc CS δ (i + 1) * (E.Xc C R G (i + 1) + E.Yc C R G b (i + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmeq : ∑ h ∈ range R.I, ((∑ U ∈ E.Q C R (h + 1), (E.marks U).card : ℕ) : ℝ) =
      ∑ i ∈ range R.I, ∑ U ∈ E.Q C R (i + 1), (E.m U : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rfl
  show M ≤ A + CS * (∑ i ∈ range (R.I + 1), ((E.Q C R i).card : ℝ)) +
    CS * (∑ h ∈ range R.I, ((∑ U ∈ E.Q C R (h + 1), (E.marks U).card : ℕ) : ℝ)) +
    (∑ i ∈ range (R.I + 1), E.muc CS δ i * (E.Xc C R G i + E.Yc C R G b i)) +
    CS * ∑ u ∈ E.Q C R 0, E.fr.r 0 * β0 u
  rw [hsum1, hsum2, hmeq]
  linarith only [hMA, hcover_bd, hsumsp, hdist, hlf]

end Env

end IsotropicDrift.Proofs.Moments6

end
