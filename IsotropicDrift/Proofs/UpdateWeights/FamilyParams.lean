/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.Counting

/-!
# Counting the weight families (Section 11)

Every weight family is the image of finitely many parameters: for *Green differences* the triples
`(z₀, z', x)` with `z₀ ∈ ℤ^d ∩ Q_{R_ν+1.2S}`, `|z'-z₀| ≤ 2.1S`, `x ∈ 𝒩(z₀,S) ∩ B_{2S}(z₀)`; for
*smooth currents* the triples `(x, i, z₀)` with `x ∈ 𝒩(z,S) ∩ Q_{R_ν+2S}` and `z₀` an integer point
nearest to `x`. This file gives the explicit finite counts in terms of `R_ν`, `S` and the net
parameter `M = 2⌈l²⌉ + 1`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The net parameter `2⌈l²⌉ + 1` of `𝒩(x₀, ϱ)` at the ratio `l = l_ν`. -/
@[expose] noncomputable def netParam (p : ConstructionParams d) (n ν : ℕ) : ℝ :=
  2 * (⌈substepRatio p n ν ^ 2⌉₊ : ℝ) + 1

theorem netParam_pos (p : ConstructionParams d) (n ν : ℕ) : 0 < netParam p n ν := by
  unfold netParam; positivity

private theorem net_coord {c x : Vec d} {ϱ M : ℝ} {k : Fin d → ℤ}
    (hx : x = c + (ϱ / M) • latticePoint k) (i : Fin d) :
    x i - c i = ϱ / M * k i := by
  rw [hx]; simp [latticePoint]

private theorem exists_net_box {S : ℝ} (hS : 0 < S) {M : ℝ} (hM : 0 < M) (c : Vec d) (L : ℝ) (hL : 0 ≤ L) :
    ∃ t : Finset (Fin d → ℤ), (∀ (x : Vec d) (k : Fin d → ℤ),
      x = c + (S / M) • latticePoint k → (∀ i, |x i - c i| < L) → k ∈ t) ∧
      (t.card : ℝ) ≤ (2 * L / (S / M) + 1) ^ d := by
  obtain ⟨t, ht, hc⟩ := exists_finset_cells_near (H := S / M) (by positivity) hL (0 : Vec d)
  refine ⟨t, fun x k hx hxi => ht k fun i => ?_, hc⟩
  have := hxi i
  rw [net_coord hx i] at this
  simpa using this

theorem workSide_nonneg (p : ConstructionParams d) (n ν : ℕ) : 0 ≤ workSide p n ν := by
  have hr : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  unfold workSide
  split_ifs
  · linarith
  · have : 0 ≤ ∑ j ∈ Finset.Ico (ν + 1) (nSub d - 1), substepScale p n (j + 1) :=
      Finset.sum_nonneg fun j _ => (weights_substepScale_pos p n (j + 1)).le
    linarith

/-- Parameters of the Green-difference families, and their number. -/
theorem greenFamilies_finite (p : ConstructionParams d) (n ν : ℕ) (z : Fin d → ℤ) :
    {a | IsGreenWeight p n ν z a}.Finite ∧
      (({a | IsGreenWeight p n ν z a}.ncard : ℕ) : ℝ) ≤
        (workSide p n ν + 1.2 * substepScale p n (ν + 1) + 1) ^ d *
        (workSide p n ν + 1.2 * substepScale p n (ν + 1) + 4.4 * substepScale p n (ν + 1) + 1) ^ d *
        (6 * netParam p n ν + 1) ^ d := by
  classical
  have hS := weights_substepScale_pos p n (ν + 1)
  have hM := netParam_pos p n ν
  have hW := workSide_nonneg p n ν
  set S := substepScale p n (ν + 1) with hSdef
  set M := netParam p n ν with hMdef
  set L1 := workSide p n ν + 1.2 * S with hL1
  have hL1' : 0 ≤ L1 := by rw [hL1]; positivity
  obtain ⟨Z0, hZ0, hc0⟩ := exists_finset_cells_near (H := 1) one_pos (R := L1 / 2) (by positivity)
    (latticePoint z)
  obtain ⟨Z1, hZ1, hc1⟩ := exists_finset_cells_near (H := 1) one_pos (R := 2.2 * S + L1 / 2)
    (by positivity) (latticePoint z)
  obtain ⟨K, hK, hcK⟩ := exists_net_box hS hM (0 : Vec d) (3 * S) (by positivity)
  let F : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) → Vec d := fun q k' =>
    greenWeightFormula p n ν z q.1 q.2.1 k' (latticePoint q.1 + (S / M) • latticePoint q.2.2)
  have hsub : {a | IsGreenWeight p n ν z a} ⊆ ↑(Finset.image F (Z0 ×ˢ Z1 ×ˢ K)) := by
    intro a ha
    obtain ⟨z₀, z', x, h1, h2, h3, h4, hform⟩ := (show IsGreenWeight p n ν z a from ha).exists_formula p
    obtain ⟨k, hk⟩ := h3
    have hxk : x = latticePoint z₀ + (S / M) • latticePoint k := hk
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(z₀, z', k), ?_, funext fun k' => ?_⟩
    · have hz₀ : ∀ i, |1 * (z₀ i : ℝ) - (latticePoint z) i| < L1 / 2 := by
        intro i
        have := h1 i (mem_univ i)
        simp only [mem_Ioo, latticePoint] at this ⊢
        rw [abs_lt]; constructor <;> linarith [this.1, this.2]
      have hz' : ∀ i, |1 * (z' i : ℝ) - (latticePoint z) i| < 2.2 * S + L1 / 2 := by
        intro i
        have h5 := abs_apply_le_vecEuclideanNorm (latticePoint z' - latticePoint z₀) i
        have h6 := hz₀ i
        have h7 : |(z' i : ℝ) - z₀ i| ≤ 21 / 10 * S := by
          simpa [latticePoint] using h5.trans h2
        simp only [latticePoint, one_mul] at h6 ⊢
        rw [abs_lt] at h6 ⊢
        rw [abs_le] at h7
        constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
      have hkb : ∀ i, |(latticePoint z₀ + (S / M) • latticePoint k) i - (latticePoint z₀) i| < 3 * S := by
        intro i
        have h5 := abs_apply_le_vecEuclideanNorm (x - latticePoint z₀) i
        have h6 := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp h4
        rw [← hxk]
        have : |(x - latticePoint z₀) i| ≤ 2 * S := h5.trans h6
        simp only [Pi.sub_apply] at this
        linarith
      rw [Finset.mem_product, Finset.mem_product]
      exact ⟨hZ0 z₀ hz₀, hZ1 z' hz', hK _ k rfl (by simpa using hkb)⟩
    · simp only [F, hform k', hxk]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have hcard : ({a | IsGreenWeight p n ν z a}.ncard : ℝ) ≤
      (Z0.card : ℝ) * ((Z1.card : ℝ) * (K.card : ℝ)) := by
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 := h1.trans (Finset.card_image_le (f := F) (s := Z0 ×ˢ Z1 ×ˢ K))
    rw [Finset.card_product, Finset.card_product] at h2
    exact_mod_cast h2
  have e0 : (Z0.card : ℝ) ≤ (L1 + 1) ^ d := hc0.trans_eq (by congr 1; ring)
  have e1 : (Z1.card : ℝ) ≤ (L1 + 4.4 * S + 1) ^ d := hc1.trans_eq (by congr 1; ring)
  have e2 : (K.card : ℝ) ≤ (6 * M + 1) ^ d := hcK.trans_eq (by
    congr 1; field_simp; ring)
  have hL4 : 0 ≤ L1 + 4.4 * S + 1 := by positivity
  refine hcard.trans ((mul_le_mul e0 (mul_le_mul e1 e2 (Nat.cast_nonneg _)
    (by positivity)) (by positivity) (by positivity)).trans_eq (by ring))

/-- Parameters of the smooth-current families, and their number. -/
theorem currentFamilies_finite (kit : Kit d) (hΦ : MollifierSpec kit.mollifier) (hd : 3 ≤ d)
    (p : ConstructionParams d) (n ν : ℕ) (z : Fin d → ℤ)
    (hSH : 10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1)) :
    {a | IsCurrentWeight p kit n ν z a}.Finite ∧
      (({a | IsCurrentWeight p kit n ν z a}.ncard : ℕ) : ℝ) ≤
        (workSide p n ν + 2 * substepScale p n (ν + 1) + d + 1) ^ d *
        ((workSide p n ν + 2 * substepScale p n (ν + 1)) * netParam p n ν /
          substepScale p n (ν + 1) + 1) ^ d * d := by
  classical
  have hS := weights_substepScale_pos p n (ν + 1)
  have hM := netParam_pos p n ν
  have hW := workSide_nonneg p n ν
  set S := substepScale p n (ν + 1) with hSdef
  set M := netParam p n ν with hMdef
  set L2 := workSide p n ν + 2 * S with hL2
  have hL2' : 0 ≤ L2 := by rw [hL2]; positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨Z0, hZ0, hc0⟩ := exists_finset_cells_near (H := 1) one_pos (R := L2 / 2 + d / 2)
    (by positivity) (latticePoint z)
  obtain ⟨K, hK, hcK⟩ := exists_net_box hS hM (latticePoint z) (L2 / 2) (by positivity)
  let F : (Fin d → ℤ) × (Fin d → ℤ) × Fin d → (Fin d → ℤ) → Vec d := fun q k' =>
    currentWeight kit.mollifier S (latticePoint q.1)
      (cube (cellCenter p n z k') (1.5 * p.rShifted (n + 1)))
      (inSelector p n ν (latticePoint q.1) (cellCenter p n z k')) q.2.2
      (latticePoint z + (S / M) • latticePoint q.2.1)
  have hsub : {a | IsCurrentWeight p kit n ν z a} ⊆
      ↑(Finset.image F (Z0 ×ˢ K ×ˢ (Finset.univ : Finset (Fin d)))) := by
    intro a ha
    obtain ⟨z₀, x, i, hnet, hcube, hxd, -, hform⟩ :=
      (show IsCurrentWeight p kit n ν z a from ha).exists_formula p kit hΦ hd hSH
    obtain ⟨k, hk⟩ := hnet
    have hxk : x = latticePoint z + (S / M) • latticePoint k := hk
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(z₀, k, i), ?_, funext fun k' => ?_⟩
    · have hxc : ∀ j, |x j - latticePoint z j| < L2 / 2 := by
        intro j
        have := hcube j (mem_univ j)
        simp only [mem_Ioo] at this
        rw [abs_lt]; constructor <;> linarith [this.1, this.2]
      have hz₀ : ∀ j, |1 * (z₀ j : ℝ) - (latticePoint z) j| < L2 / 2 + d / 2 := by
        intro j
        have h5 := abs_apply_le_vecEuclideanNorm (x - latticePoint z₀) j
        have h6 : |x j - (z₀ j : ℝ)| ≤ d / 2 := by
          simpa [latticePoint] using h5.trans hxd
        have h7 := hxc j
        simp only [latticePoint, one_mul] at h7 ⊢
        rw [abs_lt] at h7 ⊢
        rw [abs_le] at h6
        constructor <;> linarith [h7.1, h7.2, h6.1, h6.2]
      rw [Finset.mem_product, Finset.mem_product]
      exact ⟨hZ0 z₀ hz₀, hK x k hxk hxc, Finset.mem_univ i⟩
    · simp only [F, hform k', hxk]
      rfl
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have hcard : ({a | IsCurrentWeight p kit n ν z a}.ncard : ℝ) ≤
      (Z0.card : ℝ) * ((K.card : ℝ) * d) := by
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 := h1.trans (Finset.card_image_le (f := F)
      (s := Z0 ×ˢ K ×ˢ (Finset.univ : Finset (Fin d))))
    rw [Finset.card_product, Finset.card_product] at h2
    simpa using (by exact_mod_cast h2 : ({a | IsCurrentWeight p kit n ν z a}.ncard : ℝ) ≤
      (Z0.card : ℝ) * ((K.card : ℝ) * ((Finset.univ : Finset (Fin d)).card : ℝ)))
  have e0 : (Z0.card : ℝ) ≤ (L2 + d + 1) ^ d := hc0.trans_eq (by congr 1; ring)
  have e2 : (K.card : ℝ) ≤ (L2 * M / S + 1) ^ d := hcK.trans_eq (by
    congr 1; field_simp)
  refine hcard.trans ((mul_le_mul e0 (mul_le_mul_of_nonneg_right e2 hd0) (by positivity)
    (by positivity)).trans_eq (by ring))

end IsotropicDrift.Construction

end
