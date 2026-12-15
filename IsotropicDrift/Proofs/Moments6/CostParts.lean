/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.CountInst
public import IsotropicDrift.Proofs.Moments6.CoverStep
public import IsotropicDrift.Proofs.Moments6.TransferInst
public import IsotropicDrift.Proofs.Moments6.CostLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Pieces of the cost (Section 14, Step 6)

"Put `μ₀ := C_S` and `μ_i := C_S L_{i-1}^{1/2} r_{i-1}^{3δ₁}`. Let `X_i` be the sum of
`R_U ‖Δ_{i-1}‖_{L^{2d}(4U)}` over `U ∈ 𝒬_i` (`X₀ := 0`), and `X⁺_i` the sum of
`R_U ‖Δ_j‖_{L^{2d}(4U)}` over `U ∈ 𝒬_i` and `i ≤ j ≤ b-1`."

* `Env.Xc`, `Env.Yc` (`X_i`, `X⁺_i`), `Env.muc` (`μ_i`);
* `sparse_level_le`, `leaf_level_le`: the sparse comparison (`e.mom.sparse`) and the leaf comparison
  (`e.mom.leaf`) summed over the level, in the shape of the hypothesis of `comparison_cost`;
* `transfer_level_le`: `X⁺_{i-1} ≤ C_T (X_i + X⁺_i)` from `transfer_step`.

The norms enter as the data `G j U = ‖Δ_j‖_{L^{2d}(4U)}` of the cube `U` (for a cell `u` of level `h`
with index `j'` the cube `cellCube h j'`), `Dβ U = ‖β_{m_b} - β_{m_h}‖_{L^{2d}(4U)}`.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Env

variable {E : Env d} {C : Choice d} {R : Root d}

/-- `X_i`: the sum of `R_U ‖Δ_{i-1}‖_{L^{2d}(4U)}` over `U ∈ 𝒬_i` (`X₀ := 0`). -/
@[expose] noncomputable def Xc (E : Env d) (C : Choice d) (R : Root d) (G : ℕ → LCube d → ℝ)
    (i : ℕ) : ℝ :=
  if i = 0 then 0 else ∑ U ∈ E.Q C R i, E.fr.side U * G (i - 1) U

/-- `X⁺_i`: the sum of `R_U ‖Δ_j‖_{L^{2d}(4U)}` over `U ∈ 𝒬_i` and `i ≤ j ≤ b - 1`. -/
@[expose] noncomputable def Yc (E : Env d) (C : Choice d) (R : Root d) (G : ℕ → LCube d → ℝ)
    (b i : ℕ) : ℝ :=
  ∑ U ∈ E.Q C R i, ∑ j ∈ Finset.Ico i b, E.fr.side U * G j U

/-- `μ₀ = C_S`, `μ_i = C_S L_{i-1}^{1/2} r_{i-1}^{3δ₁}`. -/
@[expose] noncomputable def muc (E : Env d) (CS δ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then CS else CS * (E.fr.L (i - 1) : ℝ) ^ (1 / 2 : ℝ) * (E.fr.r (i - 1) ^ δ) ^ 3

theorem side_nonneg (U : LCube d) : 0 ≤ E.fr.side U :=
  mul_nonneg (Nat.cast_nonneg _) (E.fr.u_pos _).le

theorem muc_succ (CS δ : ℝ) (i : ℕ) :
    E.muc CS δ (i + 1) = CS * (E.fr.L i : ℝ) ^ (1 / 2 : ℝ) * (E.fr.r i ^ δ) ^ 3 := by
  simp [muc]

theorem Xc_succ (G : ℕ → LCube d → ℝ) (i : ℕ) :
    E.Xc C R G (i + 1) = ∑ U ∈ E.Q C R (i + 1), E.fr.side U * G i U := by
  simp [Xc]

theorem Xc_zero (G : ℕ → LCube d → ℝ) : E.Xc C R G 0 = 0 := by simp [Xc]

/-- `∑_{U ∈ 𝒬_{i+1}} R_U ∑_{j=i}^{b-1} G_j(U) = X_{i+1} + X⁺_{i+1}`. -/
theorem sum_side_Ico (G : ℕ → LCube d → ℝ) {i b : ℕ} (hib : i < b) :
    ∑ U ∈ E.Q C R (i + 1), E.fr.side U * ∑ j ∈ Finset.Ico i b, G j U =
      E.Xc C R G (i + 1) + E.Yc C R G b (i + 1) := by
  rw [Xc_succ]
  unfold Yc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_eq_sum_Ico_succ_bot hib, mul_add, Finset.mul_sum]

/-- The sparse comparison (`e.mom.sparse`) summed over the sparse cubes of a level. -/
theorem sparse_level_le (b : ℕ) (hb : R.I < b) (G : ℕ → LCube d → ℝ)
    (Dβ : LCube d → ℝ) (CS δ : ℝ) (hCS : 1 ≤ CS) (hG : ∀ j U, 0 ≤ G j U)
    (hμ : 0 ≤ E.muc CS δ 0) (hmono : Monotone (E.muc CS δ))
    (hsparse : ∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, ¬E.Dense U →
      E.osc (E.goodSet U) ≤ CS * (1 + (E.m U : ℝ)) +
        CS * (E.fr.L (i - 1) : ℝ) ^ (1 / 2 : ℝ) * (E.fr.r (i - 1) ^ δ) ^ 3 * E.fr.side U * Dβ U)
    (htri : ∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, Dβ U ≤ ∑ j ∈ Finset.Ico (i - 1) b, G j U)
    {i : ℕ} (hi : i < R.I) :
    ∑ U ∈ E.sparseQ C R (i + 1), E.osc (E.goodSet U) ≤
      CS * ((E.Q C R (i + 1)).card : ℝ) + CS * ∑ U ∈ E.Q C R (i + 1), (E.m U : ℝ) +
        E.muc CS δ (i + 1) * (E.Xc C R G (i + 1) + E.Yc C R G b (i + 1)) := by
  classical
  have hmu : 0 ≤ E.muc CS δ (i + 1) := hμ.trans (hmono (Nat.zero_le _))
  have hT : ∀ U ∈ E.sparseQ C R (i + 1), E.osc (E.goodSet U) ≤
      CS * (1 + (E.m U : ℝ)) +
        E.muc CS δ (i + 1) * (E.fr.side U * ∑ j ∈ Finset.Ico i b, G j U) := by
    intro U hU
    obtain ⟨hUQ, hD⟩ := mem_sparseQ.mp hU
    have hsp := hsparse (i + 1) (by omega) (by omega) U hUQ hD
    have htr := htri (i + 1) (by omega) (by omega) U hUQ
    simp only [Nat.add_sub_cancel] at hsp htr
    rw [muc_succ]
    have hside := side_nonneg (E := E) U
    have hLr : 0 ≤ CS * (E.fr.L i : ℝ) ^ (1 / 2 : ℝ) * (E.fr.r i ^ δ) ^ 3 := by
      rw [← muc_succ]; exact hmu
    calc _ ≤ _ := hsp
      _ ≤ CS * (1 + (E.m U : ℝ)) + CS * (E.fr.L i : ℝ) ^ (1 / 2 : ℝ) * (E.fr.r i ^ δ) ^ 3 *
            (E.fr.side U * ∑ j ∈ Finset.Ico i b, G j U) := by
          have := mul_le_mul_of_nonneg_left htr (mul_nonneg hLr hside)
          nlinarith only [this]
  calc ∑ U ∈ E.sparseQ C R (i + 1), E.osc (E.goodSet U)
      ≤ ∑ U ∈ E.sparseQ C R (i + 1), (CS * (1 + (E.m U : ℝ)) +
          E.muc CS δ (i + 1) * (E.fr.side U * ∑ j ∈ Finset.Ico i b, G j U)) :=
        Finset.sum_le_sum hT
    _ ≤ ∑ U ∈ E.Q C R (i + 1), (CS * (1 + (E.m U : ℝ)) +
          E.muc CS δ (i + 1) * (E.fr.side U * ∑ j ∈ Finset.Ico i b, G j U)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun U _ _ => ?_
        · intro U hU; exact (mem_sparseQ.mp hU).1
        · exact add_nonneg (mul_nonneg (by linarith only [hCS]) (by positivity))
            (mul_nonneg hmu (mul_nonneg (side_nonneg (E := E) U) (Finset.sum_nonneg fun j _ => hG j U)))
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_side_Ico (C := C) (R := R) G (by omega : i < b), Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        ring

/-- The leaf comparison (`e.mom.leaf`) summed over the cells of level `0`. -/
theorem leaf_level_le (hR : RootOK E R) (b : ℕ) (G : ℕ → LCube d → ℝ) (β0 : LCube d → ℝ)
    (CS δ : ℝ)
    (hleaf : ∀ u ∈ E.Q C R 0, E.osc (E.fr.scaled (13 / 5) u) ≤
      CS * (1 + E.fr.r 0 * β0 u + ∑ j ∈ Finset.range b, E.fr.r 0 * G j u)) :
    ∑ u ∈ E.Q C R 0, E.osc (E.fr.scaled (13 / 5) u) ≤
      CS * ((E.Q C R 0).card : ℝ) + CS * ∑ u ∈ E.Q C R 0, E.fr.r 0 * β0 u +
        E.muc CS δ 0 * (E.Xc C R G 0 + E.Yc C R G b 0) := by
  have hI := hR.I_pos
  have hY : E.Yc C R G b 0 = ∑ u ∈ E.Q C R 0, ∑ j ∈ Finset.range b, E.fr.r 0 * G j u := by
    unfold Yc
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [side_of_mem_Q hR (by omega : 0 < R.I) hu, Finset.range_eq_Ico]
  calc ∑ u ∈ E.Q C R 0, E.osc (E.fr.scaled (13 / 5) u)
      ≤ ∑ u ∈ E.Q C R 0, CS * (1 + E.fr.r 0 * β0 u + ∑ j ∈ Finset.range b, E.fr.r 0 * G j u) :=
        Finset.sum_le_sum hleaf
    _ = _ := by
        rw [hY, Xc_zero]
        simp only [muc, ite_true, zero_add, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        ring

theorem side_succ_of_mem_Q (hR : RootOK E R) {i : ℕ} (hi : i < R.I) {V : LCube d}
    (hV : V ∈ E.Q C R (i + 1)) : E.fr.side V = E.fr.r i * V.n := by
  have hlev := (cube_lev_n hR (by omega : i + 1 ≤ R.I) hV).1
  unfold Frame.side
  rw [hlev, Frame.u_succ]
  ring

/-- `X⁺_i ≤ C_T (X_{i+1} + X⁺_{i+1})`, from the transfer estimate at level `i + 1`. -/
theorem Yc_le (hR : RootOK E R) (b : ℕ) (G : ℕ → LCube d → ℝ) (hG : ∀ j U, 0 ≤ G j U)
    (CT : ℝ) (hψ : ∀ h u, E.ψ h u = ∑ j ∈ Finset.Ico h b, E.fr.r h * G j (E.fr.cellCube h u))
    (hbound : ∀ i < R.I, ∀ U ∈ E.Q C R (i + 1),
      ∑ a : Fin 2, ∑ m ∈ range (E.legs U (E.inc C R (i + 1) U) a).len,
        E.ψ i ((E.legs U (E.inc C R (i + 1) U) a).cell m) ≤
          CT * ∑ j ∈ Finset.Ico i b, (E.fr.r i * U.n) * G j U)
    {i : ℕ} (hi : i < R.I) (hib : i < b) :
    E.Yc C R G b i ≤ CT * (E.Xc C R G (i + 1) + E.Yc C R G b (i + 1)) := by
  classical
  let g : LCube d → ℝ := fun U => ∑ j ∈ Finset.Ico i b, E.fr.side U * G j U
  have hg : ∀ U, 0 ≤ g U := fun U =>
    Finset.sum_nonneg fun j _ => mul_nonneg (side_nonneg (E := E) U) (hG j U)
  have hgcell : ∀ jc, g (E.fr.cellCube i jc) = E.ψ i jc := by
    intro jc
    simp only [g]
    rw [hψ, E.fr.side_cellCube]
  have hsub : E.Q C R i ⊆ (E.Q C R (i + 1)).biUnion (E.children C R i) := by
    intro v hv
    obtain ⟨U, hU, x, hx⟩ := (mem_Q_pred hi).mp hv
    exact Finset.mem_biUnion.mpr ⟨U, hU, mem_children.mpr ⟨x, hx⟩⟩
  have hchild : ∀ V ∈ E.Q C R (i + 1), ∑ u ∈ E.children C R i V, g u ≤
      ∑ a : Fin 2, ∑ m ∈ range (E.legs V (E.inc C R (i + 1) V) a).len,
        E.ψ i ((E.legs V (E.inc C R (i + 1) V) a).cell m) := by
    intro V hV
    have hlev := (cube_lev_n hR (by omega : i + 1 ≤ R.I) hV).1
    have hsub' : E.children C R i V ⊆ (Finset.univ : Finset (Fin 2)).biUnion fun a =>
        (Finset.range (E.legs V (E.inc C R (i + 1) V) a).len).image fun m =>
          E.fr.cellCube i ((E.legs V (E.inc C R (i + 1) V) a).cell m) := by
      intro v hv
      obtain ⟨x, hx⟩ := mem_children.mp hv
      rw [mem_recv] at hx
      obtain ⟨a, m, hm, hc, -⟩ := hx
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, ?_⟩⟩
      rw [hc, hlev, Nat.add_sub_cancel]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun u _ _ => hg u).trans ?_
    refine (sum_biUnion_le_of_nonneg _ _ g hg).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (sum_image_le_of_nonneg _ _ g hg).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun m _ => hgcell _
  calc E.Yc C R G b i = ∑ U ∈ E.Q C R i, g U := rfl
    _ ≤ ∑ U ∈ (E.Q C R (i + 1)).biUnion (E.children C R i), g U :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun U _ _ => hg U
    _ ≤ ∑ V ∈ E.Q C R (i + 1), ∑ u ∈ E.children C R i V, g u :=
        sum_biUnion_le_of_nonneg _ _ g hg
    _ ≤ ∑ V ∈ E.Q C R (i + 1), ∑ a : Fin 2, ∑ m ∈ range (E.legs V (E.inc C R (i + 1) V) a).len,
          E.ψ i ((E.legs V (E.inc C R (i + 1) V) a).cell m) :=
        Finset.sum_le_sum hchild
    _ ≤ ∑ V ∈ E.Q C R (i + 1), CT * ∑ j ∈ Finset.Ico i b, (E.fr.r i * V.n) * G j V :=
        Finset.sum_le_sum fun V hV => hbound i hi V hV
    _ = CT * ∑ V ∈ E.Q C R (i + 1), E.fr.side V * ∑ j ∈ Finset.Ico i b, G j V := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun V hV => ?_
        rw [side_succ_of_mem_Q hR hi hV, Finset.mul_sum (a := E.fr.r i * (V.n : ℝ))]
    _ = _ := by rw [sum_side_Ico (C := C) (R := R) G hib]

end Env

end IsotropicDrift.Proofs.Moments6

end
