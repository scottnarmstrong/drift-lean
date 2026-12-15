/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
public import IsotropicDrift.Proofs.UpdateCompetitor.Cells
public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
import IsotropicDrift.Proofs.UpdateCompetitor.Bounds
import IsotropicDrift.Proofs.UpdateStage3.Tools
import IsotropicDrift.Proofs.UpdateStage3.TwoRegion
import IsotropicDrift.Proofs.UpdateCompetitor.Remainder
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# Stage 3: the field `F - Σ_W π_W p_W` (Section 11)

For a test field `F` with `|F| ≤ K₁` and Hölder constant `K₂` on `U = B_{6S}(z₀)`:

* `stage3_slopeSum_le`: `|Σ_{W∈𝒮'} π_W(y) p_W| ≤ 2^d C_π K₁` on `U`;
* `stage3_rf_pointwise`: `|F(y) - Σ_{W∈𝒮'} π_W(y) p_W| ≤ 2^d C_π K₂ (1.5 √d H)^{1/2}` on
  `U ∖ Σ_H`, since `Σ π_W = 1` there and `|F(y) - p_W| ≤ K₂ (1.5√d H)^{1/2}` on active cells.
-/

public section

open Set MeasureTheory PDE
open scoped Classical
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- The cells of `𝒮'` have `3W/2 ⊆ U`. -/
theorem stage3_cell_cube_subset {p : ConstructionParams d} {n ν : ℕ} {z z0 : Fin d → ℤ}
    {Pm : Set (Vec d)} {k : Fin d → ℤ} (hk : k ∈ cmpCells p n ν z z0 Pm)
    (hH : 0 < p.rShifted (n + 1)) :
    cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
      eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) := by
  intro x hx
  have h := hk.1 hx
  change vecEuclideanNorm (x - latticePoint z0) < 6 * substepScale p n (ν + 1) - 4 * p.rShifted (n + 1) at h
  change vecEuclideanNorm (x - latticePoint z0) < 6 * substepScale p n (ν + 1)
  linarith only [h, hH]

/-- The slope sum at a point is a sum over the `≤ 2^d` active cells. -/
theorem stage3_cellsum_eq_near (hd : 0 < d) {π : Vec d → ℝ} (hπ : PartitionSpec π) (p : ConstructionParams d) (n ν : ℕ)
    (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (hHp : 0 < p.rShifted (n + 1))
    {y : Vec d} (hy : y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (hyS : y ∉ cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
      (p.rShifted (n + 1))) {β : Type*} [AddCommMonoid β] (g : (Fin d → ℤ) → β)
    (hg : ∀ k, cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y = 0 → g k = 0) :
    ∑ᶠ k ∈ cmpCells p n ν z z0 Pm, g k =
      ∑ k ∈ cmpNearCells (p.rShifted (n + 1)) (latticePoint z) y, g k := by
  have hsupp : Function.support g ⊆ cmpCells p n ν z z0 Pm := by
    intro k hk
    have hne : cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y ≠ 0 :=
      fun h0 => hk (hg k h0)
    have h := cmp_mem_cube.mp (mem_cube_of_cmpCellWeight_ne_zero hπ hHp hne)
    refine mem_cmpCells_of_meets hd p n ν z z0 Pm k (y := y) ?_ hy hyS
    exact cmp_mem_cube.mpr fun i => (h i).trans_le (by linarith only [hHp])
  rw [finsum_mem_def, indicator_eq_self.mpr hsupp]
  refine finsum_eq_sum_of_support_subset g fun k hk => ?_
  have hne : cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y ≠ 0 :=
    fun h0 => hk (hg k h0)
  exact Finset.mem_coe.mpr (mem_cmpNearCells_of_ne_zero hπ hHp hne)

/-- Without the strip: the sum over `𝒮'` is a sum over the active cells of `𝒮'`. -/
theorem stage3_cellsum_eq_near' {π : Vec d → ℝ} (hπ : PartitionSpec π) (p : ConstructionParams d)
    (n ν : ℕ) (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (hHp : 0 < p.rShifted (n + 1)) (y : Vec d)
    {β : Type*} [AddCommMonoid β] (g : (Fin d → ℤ) → β)
    (hg : ∀ k, cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y = 0 → g k = 0) :
    ∑ᶠ k ∈ cmpCells p n ν z z0 Pm, g k =
      ∑ k ∈ (cmpNearCells (p.rShifted (n + 1)) (latticePoint z) y).filter
        (fun k => k ∈ cmpCells p n ν z z0 Pm), g k := by
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset (s := (cmpNearCells (p.rShifted (n + 1))
    (latticePoint z) y).filter (fun k => k ∈ cmpCells p n ν z z0 Pm)) _ ?_]
  · exact Finset.sum_congr rfl fun k hk => indicator_of_mem (Finset.mem_filter.mp hk).2 _
  intro k hk
  have hk' : k ∈ cmpCells p n ν z z0 Pm ∧ g k ≠ 0 := by
    by_contra h
    refine hk ?_
    by_cases hc : k ∈ cmpCells p n ν z z0 Pm
    · rw [indicator_of_mem hc]; by_contra hg0; exact h ⟨hc, hg0⟩
    · rw [indicator_of_notMem hc]
  have hne : cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y ≠ 0 :=
    fun h0 => hk'.2 (hg k h0)
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨mem_cmpNearCells_of_ne_zero hπ hHp hne, hk'.1⟩)

/-- The slope `p_W` of a cell of `𝒮'` is bounded by the sup of `F` on `U`. -/
theorem stage3_slope_le {p : ConstructionParams d} {n ν : ℕ} {z z0 : Fin d → ℤ} {Pm : Set (Vec d)}
    {k : Fin d → ℤ} (hk : k ∈ cmpCells p n ν z z0 Pm) (hH : 0 < p.rShifted (n + 1))
    {F : Vec d → Vec d} {K1 : ℝ}
    (hFc : ContinuousOn F (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))))
    (hF1 : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      vecEuclideanNorm (F y) ≤ K1) :
    vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ≤ K1 := by
  have hsub : cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ⊆
      eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) :=
    (stage3_cube_mono (by linarith only [hH])).trans (stage3_cell_cube_subset hk hH)
  have := cmp_slope_near hFc hF1 hH hsub (a := 0) (M := K1) fun x hx => by
    rw [sub_zero]; exact hF1 x (hsub hx)
  rwa [sub_zero] at this

/-- `|Σ_{W∈𝒮'} π_W p_W| ≤ 2^d C_π K₁` on `U`. -/
theorem stage3_slopeSum_le {π : Vec d → ℝ} (hπ : PartitionSpec π) {Cπ : ℝ} (hCπ : 0 ≤ Cπ)
    (hπb : ∀ y, |π y| ≤ Cπ) (p : ConstructionParams d) (n ν : ℕ) (z z0 : Fin d → ℤ)
    (Pm : Set (Vec d)) (hH : 0 < p.rShifted (n + 1)) {F : Vec d → Vec d} {K1 : ℝ} (hK1 : 0 ≤ K1)
    (hFc : ContinuousOn F (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))))
    (hF1 : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      vecEuclideanNorm (F y) ≤ K1) (y : Vec d) :
    vecEuclideanNorm (∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
      cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
        cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ≤ 2 ^ d * (Cπ * K1) := by
  rw [stage3_cellsum_eq_near' hπ p n ν z z0 Pm hH y]
  · refine (cmp_norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ (cmpNearCells (p.rShifted (n + 1)) (latticePoint z) y).filter
        (fun k => k ∈ cmpCells p n ν z z0 Pm),
        vecEuclideanNorm (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
          cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ≤ Cπ * K1 := by
      intro k hk
      rw [vecEuclideanNorm_smul]
      exact mul_le_mul (hπb _) (stage3_slope_le (Finset.mem_filter.mp hk).2 hH hFc hF1)
        (vecEuclideanNorm_nonneg _) hCπ
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCπ hK1)
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_cmpNearCells_le _ _ _)
  · intro k hk
    rw [hk, zero_smul]

/-- **`|F - Σ_{W∈𝒮'} π_W p_W|` off the strip**: bounded by `2^d C_π K₂ (1.5 √d H)^{1/2}`. -/
theorem stage3_rf_pointwise (hd : 0 < d) {π : Vec d → ℝ} (hπ : PartitionSpec π) {Cπ : ℝ}
    (hCπ : 0 ≤ Cπ) (hπb : ∀ y, |π y| ≤ Cπ) (p : ConstructionParams d) (n ν : ℕ)
    (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (hH : 0 < p.rShifted (n + 1)) {F : Vec d → Vec d}
    {K1 K2 : ℝ} (hK2 : 0 ≤ K2)
    (hF1 : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      vecEuclideanNorm (F y) ≤ K1)
    (hF2 : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      ∀ y' ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      vecEuclideanNorm (F y - F y') ≤ K2 * Real.sqrt (vecEuclideanNorm (y - y')))
    {y : Vec d} (hy : y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (hyS : y ∉ cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
      (p.rShifted (n + 1))) :
    vecEuclideanNorm (F y - ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
      cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
        cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ≤
      2 ^ d * (Cπ * (K2 * Real.sqrt (1.5 * Real.sqrt d * p.rShifted (n + 1)))) := by
  set H := p.rShifted (n + 1) with hHdef
  have hFc : ContinuousOn F (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) :=
    cmp_continuousOn_of_sqrt hF2
  set M : ℝ := K2 * Real.sqrt (1.5 * Real.sqrt d * H) with hM
  have hM0 : 0 ≤ M := mul_nonneg hK2 (Real.sqrt_nonneg _)
  -- the near-slope bound on active cells
  have hnear : ∀ k, cmpCellWeight π H (cellCenter p n z k) y ≠ 0 →
      vecEuclideanNorm (F y - cmpSlope H F (cellCenter p n z k)) ≤ M := by
    intro k hk
    have hkc : k ∈ cmpCells p n ν z z0 Pm := by
      have h := cmp_mem_cube.mp (mem_cube_of_cmpCellWeight_ne_zero hπ hH hk)
      refine mem_cmpCells_of_meets hd p n ν z z0 Pm k (y := y) ?_ hy hyS
      exact cmp_mem_cube.mpr fun i => (h i).trans_le (by linarith only [hH])
    have hyc : y ∈ cube (cellCenter p n z k) (1.5 * H) := by
      have h := cmp_mem_cube.mp (mem_cube_of_cmpCellWeight_ne_zero hπ hH hk)
      exact cmp_mem_cube.mpr fun i => (h i).trans_le (by linarith only [hH])
    have hsub : cube (cellCenter p n z k) (1.5 * H) ⊆
        eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) :=
      (stage3_cube_mono (by linarith only [hH])).trans (stage3_cell_cube_subset hkc hH)
    have h := cmp_slope_near hFc hF1 hH hsub (a := F y) (M := M) fun x hx => by
      have h1 := hF2 x (hsub hx) y hy
      have h2 := cmp_norm_sub_le_of_mem_cube (c := cellCenter p n z k) (y := y) (w := x)
        (L := 1.5 * H) (M := 1.5 * H) hyc hx (by linarith only [hH])
      have h3 : vecEuclideanNorm (x - y) ≤ 1.5 * Real.sqrt d * H := by
        refine h2.trans (le_of_eq ?_); ring
      refine h1.trans ?_
      rw [hM]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) hK2
    rwa [vecEuclideanNorm_sub_comm] at h
  -- the partition identity on the active cells
  have hone := finsum_cmpCells_eq_one hd hπ p n ν z z0 Pm hy hyS
  rw [stage3_cellsum_eq_near hd hπ p n ν z z0 Pm hH hy hyS _ (fun k hk => by rw [hk, zero_smul])]
  rw [stage3_cellsum_eq_near hd hπ p n ν z z0 Pm hH hy hyS _ (fun k hk => by rw [hk])] at hone
  rw [← hHdef] at hone
  set N := cmpNearCells H (latticePoint z) y with hN
  have hid : F y - ∑ k ∈ N, cmpCellWeight π H (cellCenter p n z k) y •
      cmpSlope H F (cellCenter p n z k) = ∑ k ∈ N, cmpCellWeight π H (cellCenter p n z k) y •
        (F y - cmpSlope H F (cellCenter p n z k)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hone, one_smul]
  rw [hid]
  refine (cmp_norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ N, vecEuclideanNorm (cmpCellWeight π H (cellCenter p n z k) y •
      (F y - cmpSlope H F (cellCenter p n z k))) ≤ Cπ * M := by
    intro k _
    by_cases hk : cmpCellWeight π H (cellCenter p n z k) y = 0
    · rw [hk, zero_smul, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
      exact mul_nonneg hCπ hM0
    · rw [vecEuclideanNorm_smul]
      exact mul_le_mul (hπb _) (hnear k hk) (vecEuclideanNorm_nonneg _) hCπ
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cmpNearCells_le _ _ _)
    (mul_nonneg hCπ hM0)

/-- `Σ_H ⊆ Σ_H^+`. -/
theorem stage3_sigmaH_subset_plus (U P : Set (Vec d)) {H : ℝ} (hH : 0 ≤ H) :
    cmpSigmaH U P H ⊆ cmpSigmaHPlus U P H := by
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  intro x hx
  obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
  refine Set.mem_iUnion₂.mpr ⟨q, hq, ?_⟩
  have h : vecEuclideanNorm (x - q) < 6 * Real.sqrt d * H := hxq
  change vecEuclideanNorm (x - q) < 10 * Real.sqrt d * H
  nlinarith only [h, mul_nonneg hs hH]

/-- The strip `Σ_H` is open, hence measurable. -/
theorem stage3_measurableSet_sigmaH (U P : Set (Vec d)) (H : ℝ) : MeasurableSet (cmpSigmaH U P H) := by
  refine (isOpen_biUnion fun q _ => stage3_isOpen_eBall q _).measurableSet

/-- **The `L²` bound from the two regions** `U ∖ Σ_H` and `Σ_H` (Section 11). -/
theorem stage3_sq_strip {U S P : Set (Vec d)} {H : ℝ} (hH : 0 ≤ H) (hSU : S ⊆ U)
    (hS : MeasurableSet S) (hUfin : volume U ≠ ⊤) {G : Vec d → Vec d} (hG : VecMemLp 2 S G)
    {a1 a2 V W : ℝ} (h1 : ∀ x ∈ S, x ∉ cmpSigmaH U P H → vecEuclideanNorm (G x) ≤ a1)
    (h2 : ∀ x ∈ S, vecEuclideanNorm (G x) ≤ a2) (hV : volume.real U ≤ V)
    (hW0 : 0 ≤ W) (hW : volume (cmpSigmaHPlus U P H ∩ U) ≤ ENNReal.ofReal W) :
    ∫ x in S, vecNormSq (G x) ≤ a1 ^ 2 * V + a2 ^ 2 * W := by
  have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top hUfin (measure_mono hSU)
  refine stage3_sq_two_region hS (stage3_measurableSet_sigmaH U P H) hG
    (fun x hx => h1 x hx.1 hx.2) h2 hSfin ?_ ?_
  · exact (measureReal_mono (sdiff_subset.trans hSU) hUfin).trans hV
  · have hsub : S ∩ cmpSigmaH U P H ⊆ cmpSigmaHPlus U P H ∩ U := fun x hx =>
      ⟨stage3_sigmaH_subset_plus U P hH hx.2, hSU hx.1⟩
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hW)
    rwa [ENNReal.toReal_ofReal hW0] at h

/-- **The `L²` budget of `F - Σ_W π_W p_W`** (Section 11): over `S ⊆ U = B_{6S}(z₀)`,
`∫_S |F - Σπ_W p_W|² ≤ a₁² V + a₂² W` with `a₁ = 2^d C_π K₂ (1.5√d H)^{1/2}` off the strip and
`a₂ = K₁ + 2^d C_π K₁` on it, `V ≥ |U|`, `W ≥ |Σ_H^+ ∩ U|`. -/
theorem stage3_rf_budget (hd : 0 < d) {π : Vec d → ℝ} (hπ : PartitionSpec π) {Cπ : ℝ}
    (hCπ : 0 ≤ Cπ) (hπb : ∀ y, |π y| ≤ Cπ) (p : ConstructionParams d) (n ν : ℕ)
    (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (hH : 0 < p.rShifted (n + 1)) {F : Vec d → Vec d}
    {K1 K2 : ℝ} (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hF1 : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      vecEuclideanNorm (F y) ≤ K1)
    (hF2 : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      ∀ y' ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      vecEuclideanNorm (F y - F y') ≤ K2 * Real.sqrt (vecEuclideanNorm (y - y')))
    {S : Set (Vec d)} (hSU : S ⊆ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (hS : MeasurableSet S)
    (hUfin : volume (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) ≠ ⊤)
    (hG : VecMemLp 2 S (fun y => F y - ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
      cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
        cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)))
    {V W : ℝ} (hV : volume.real (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) ≤ V)
    (hW0 : 0 ≤ W)
    (hW : volume (cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
      Pm (p.rShifted (n + 1)) ∩ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) ≤
      ENNReal.ofReal W) :
    ∫ x in S, vecNormSq (F x - ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
      cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x •
        cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ≤
      (2 ^ d * (Cπ * (K2 * Real.sqrt (1.5 * Real.sqrt d * p.rShifted (n + 1))))) ^ 2 * V +
        (K1 + 2 ^ d * (Cπ * K1)) ^ 2 * W := by
  have hFc : ContinuousOn F (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) :=
    cmp_continuousOn_of_sqrt hF2
  refine stage3_sq_strip (U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (P := Pm) hH.le hSU hS hUfin hG (a1 := 2 ^ d * (Cπ * (K2 * Real.sqrt (1.5 * Real.sqrt d *
      p.rShifted (n + 1))))) (a2 := K1 + 2 ^ d * (Cπ * K1)) ?_ ?_ hV hW0 hW
  · intro x hx hxS
    exact stage3_rf_pointwise hd hπ hCπ hπb p n ν z z0 Pm hH hK2 hF1 hF2 (hSU hx) hxS
  · intro x hx
    have h1 := hF1 x (hSU hx)
    have h2 := stage3_slopeSum_le hπ hCπ hπb p n ν z z0 Pm hH hK1 hFc hF1 x
    set Sg := ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
      cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x •
        cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k) with hSg
    have h := vecEuclideanNorm_add_le (F x) (-Sg)
    rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at h
    linarith only [h, h1, h2]

/-- **`L²` bound over `S` of a field that is bounded by `a₁` a.e. off the strip and by `a₂` a.e.**
(for the remainder `ℛ₀` of `e.upd.expand`, Section 11). -/
theorem stage3_sq_strip_ae {U S P : Set (Vec d)} {H : ℝ} (hH : 0 ≤ H) (hSU : S ⊆ U)
    (hS : MeasurableSet S) (hUfin : volume U ≠ ⊤) {G : Vec d → Vec d} (hG : VecMemLp 2 S G)
    {a1 a2 V W : ℝ}
    (h1 : ∀ᵐ x ∂volume.restrict S, x ∉ cmpSigmaH U P H → vecEuclideanNorm (G x) ≤ a1)
    (h2 : ∀ᵐ x ∂volume.restrict S, vecEuclideanNorm (G x) ≤ a2) (hV : volume.real U ≤ V)
    (hW0 : 0 ≤ W) (hW : volume (cmpSigmaHPlus U P H ∩ U) ≤ ENNReal.ofReal W) :
    ∫ x in S, vecNormSq (G x) ≤ a1 ^ 2 * V + a2 ^ 2 * W := by
  have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top hUfin (measure_mono hSU)
  refine stage3_sq_two_region_ae hS (stage3_measurableSet_sigmaH U P H) hG h1 h2 hSfin ?_ ?_
  · exact (measureReal_mono (sdiff_subset.trans hSU) hUfin).trans hV
  · have hsub : S ∩ cmpSigmaH U P H ⊆ cmpSigmaHPlus U P H ∩ U := fun x hx =>
      ⟨stage3_sigmaH_subset_plus U P hH hx.2, hSU hx.1⟩
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hW)
    rwa [ENNReal.toReal_ofReal hW0] at h

end IsotropicDrift.UpdateStage3
