/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Proofs.UpdateCompetitor.Cells
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import PDEFoundation.Geometry.ConvexDomain

/-!
# The strip (Section 11)

`U = B_{6S}(z_0)`, `H = r_{n-1}`, `𝒫 = 𝒫_n^-`; `Σ_H`, `Σ_H^+` are the open `6√d H`- and
`10√d H`-neighbourhoods of `∂U ∪ ∂𝒫` and `𝒮'` is the set of cells of `𝒮_{z_0}` that are clean
(`2W ∩ 𝒫 = ∅`) or have `2W ⊆ 𝒫`.

* `mem_cmpCells_of_meets`: a cell whose `3W/2` meets `U ∖ Σ_H` lies in `𝒮'` (Section 11);
* `finsum_cmpCells_eq_one`: `Σ_{W ∈ 𝒮'} π_W = 1` on `U ∖ Σ_H` (Section 11);
* `cmp_component_*`: the position of the components of `H(3.6)` relative to the strip and the
  cells (Section 11).
-/

public section

open Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

/-- The open `ρ`-neighbourhood of `∂U ∪ ∂P`. -/
@[expose] def cmpStrip (U P : Set (Vec d)) (ρ : ℝ) : Set (Vec d) :=
  ⋃ q ∈ frontier U ∪ frontier P, eBall q ρ

/-- `Σ_H`, the `6√d H`-neighbourhood of `∂U ∪ ∂P` (Section 11). -/
@[expose] noncomputable def cmpSigmaH (U P : Set (Vec d)) (H : ℝ) : Set (Vec d) :=
  cmpStrip U P (6 * Real.sqrt d * H)

/-- `Σ_H^+`, the `10√d H`-neighbourhood of `∂U ∪ ∂P` (Section 11). -/
@[expose] noncomputable def cmpSigmaHPlus (U P : Set (Vec d)) (H : ℝ) : Set (Vec d) :=
  cmpStrip U P (10 * Real.sqrt d * H)

/-- `𝒮'`: the cells of `𝒮_{z_0}` (indexed by `k`, centre `cellCenter p n z k`) that are clean or
have `2W ⊆ P` (Section 11). -/
@[expose] def cmpCells (p : ConstructionParams d) (n ν : ℕ) (z z0 : Fin d → ℤ)
    (Pm : Set (Vec d)) : Set (Fin d → ℤ) :=
  {k | inSelector p n ν (latticePoint z0) (cellCenter p n z k) ∧
    (Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm ∨
      cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm)}

private theorem cmp_isPreconnected_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (eBall x r) := by
  have h : eBall x r = euclideanBall x r := by
    ext y
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm
  rw [h]
  exact (isOpenBoundedConvexDomain_euclideanBall x hr).convex.isPreconnected

private theorem cmp_self_mem_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) : x ∈ eBall x r := by
  change vecEuclideanNorm (x - x) < r
  rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  exact hr

/-- A preconnected set which does not meet `∂t` lies in `t` or misses it. -/
private theorem cmp_subset_or_disjoint {s t : Set (Vec d)} (hs : IsPreconnected s)
    (h : Disjoint s (frontier t)) : s ⊆ t ∨ Disjoint s t := by
  have hcover : s ⊆ interior t ∪ (closure t)ᶜ := by
    intro x hx
    by_cases h1 : x ∈ interior t
    · exact Or.inl h1
    · exact Or.inr fun h2 => disjoint_left.mp h hx ⟨h2, h1⟩
  rcases hs.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset_closure) hcover with h1 | h1
  · exact Or.inl (h1.trans interior_subset)
  · exact Or.inr (disjoint_left.mpr fun x hx hxt => h1 hx (subset_closure hxt))

/-- Away from the neighbourhood, the whole `ρ`-ball lies in `U` and is in `P` or out of it. -/
theorem cmp_ball_of_notMem_strip {U P : Set (Vec d)} {ρ : ℝ} (hρ : 0 < ρ) {y : Vec d}
    (hyU : y ∈ U) (hy : y ∉ cmpStrip U P ρ) :
    eBall y ρ ⊆ U ∧ (eBall y ρ ⊆ P ∨ Disjoint (eBall y ρ) P) := by
  have hdisj : Disjoint (eBall y ρ) (frontier U ∪ frontier P) := by
    refine disjoint_left.mpr fun q hq hqf => hy (mem_iUnion₂.mpr ⟨q, hqf, ?_⟩)
    change vecEuclideanNorm (y - q) < ρ
    rw [vecEuclideanNorm_sub_comm]
    exact hq
  have hpre := cmp_isPreconnected_eBall y hρ
  refine ⟨?_, cmp_subset_or_disjoint hpre (hdisj.mono_right subset_union_right)⟩
  rcases cmp_subset_or_disjoint hpre (hdisj.mono_right subset_union_left) with h | h
  · exact h
  · exact absurd hyU (disjoint_left.mp h (cmp_self_mem_eBall y hρ))

/-- If `B_ρ(q) ⊆ B_R(c)` then `|q - c| + ρ ≤ R`. -/
theorem cmp_norm_add_le_of_eBall_subset (hd : 0 < d) {q c : Vec d} {ρ R : ℝ} (hρ : 0 < ρ)
    (h : eBall q ρ ⊆ eBall c R) : vecEuclideanNorm (q - c) + ρ ≤ R := by
  obtain ⟨e, he, hqe⟩ : ∃ e : Vec d, vecEuclideanNorm e = 1 ∧
      vecEuclideanNorm (q - c) • e = q - c := by
    by_cases h0 : vecEuclideanNorm (q - c) = 0
    · refine ⟨basisVec ⟨0, hd⟩, vecEuclideanNorm_basisVec _, ?_⟩
      rw [h0, zero_smul, vecEuclideanNorm_eq_zero_iff.mp h0]
    · refine ⟨(vecEuclideanNorm (q - c))⁻¹ • (q - c), ?_, ?_⟩
      · rw [vecEuclideanNorm_smul, abs_inv, abs_of_nonneg (vecEuclideanNorm_nonneg _),
          inv_mul_cancel₀ h0]
      · rw [smul_inv_smul₀ h0]
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  have hkey : ∀ t, 0 ≤ t → t < ρ → vecEuclideanNorm (q - c) + t < R := by
    intro t ht htρ
    have hm : q + t • e ∈ eBall q ρ := by
      change vecEuclideanNorm (q + t • e - q) < ρ
      rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_nonneg ht, he, mul_one]
      exact htρ
    have h' : vecEuclideanNorm (q + t • e - c) < R := h hm
    have heq : q + t • e - c = (vecEuclideanNorm (q - c) + t) • e := by
      rw [add_smul, hqe]
      abel
    rwa [heq, vecEuclideanNorm_smul, he, mul_one,
      abs_of_nonneg (add_nonneg (vecEuclideanNorm_nonneg _) ht)] at h'
  rcases le_or_gt (a - vecEuclideanNorm (q - c)) 0 with h1 | h1
  · have := hkey 0 le_rfl hρ
    linarith only [this, h1]
  · have := hkey _ h1.le (by linarith only [ha])
    linarith only [this]

/-- Points of `x_W + L □₀` are within `√d (L/2 + M/2)` of points of `x_W + M □₀`. -/
theorem cmp_norm_sub_le_of_mem_cube {c y w : Vec d} {L M : ℝ} (hy : y ∈ cube c L)
    (hw : w ∈ cube c M) (hLM : 0 ≤ L / 2 + M / 2) :
    vecEuclideanNorm (w - y) ≤ Real.sqrt d * (L / 2 + M / 2) := by
  refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine (pi_norm_le_iff_of_nonneg hLM).mpr fun i => ?_
  have h1 := cmp_mem_cube.mp hy i
  have h2 := cmp_mem_cube.mp hw i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have h3 := abs_sub_le (w i) (c i) (y i)
  rw [abs_sub_comm (c i) (y i)] at h3
  linarith only [h1, h2, h3]

private theorem cmp_one_le_sqrt (hd : 0 < d) : 1 ≤ Real.sqrt d := by
  rw [Real.one_le_sqrt]
  exact_mod_cast hd

/-- **A cell whose `3W/2` meets `U ∖ Σ_H` lies in `𝒮'`** (Section 11). -/
theorem mem_cmpCells_of_meets (hd : 0 < d) (p : ConstructionParams d) (n ν : ℕ)
    (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (k : Fin d → ℤ) {y : Vec d}
    (hyW : y ∈ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))
    (hyU : y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (hy : y ∉ cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
      (p.rShifted (n + 1))) :
    k ∈ cmpCells p n ν z z0 Pm := by
  set H := p.rShifted (n + 1) with hH
  set S := substepScale p n (ν + 1) with hS
  have hHpos : 0 < H := by
    rw [hH]
    unfold ConstructionParams.rShifted
    positivity
  have hs := cmp_one_le_sqrt hd
  have hsH : H ≤ Real.sqrt d * H := le_mul_of_one_le_left hHpos.le hs
  have hρ : 0 < 6 * Real.sqrt d * H := by
    have : 0 < Real.sqrt d := zero_lt_one.trans_le hs
    positivity
  obtain ⟨hU, hP⟩ := cmp_ball_of_notMem_strip hρ hyU hy
  have hq : ∀ q ∈ cube (cellCenter p n z k) (2 * H),
      vecEuclideanNorm (q - y) ≤ 1.75 * (Real.sqrt d * H) := by
    intro q hq
    refine (cmp_norm_sub_le_of_mem_cube hyW hq (by linarith only [hHpos])).trans_eq ?_
    ring
  have hsub : cube (cellCenter p n z k) (2 * H) ⊆ eBall y (6 * Real.sqrt d * H) := by
    intro q hqc
    exact (hq q hqc).trans_lt (by linarith only [hsH, hHpos])
  refine ⟨?_, hP.elim (fun h => Or.inr (hsub.trans h)) (fun h => Or.inl (h.mono_left hsub))⟩
  intro q hqc
  have hqy := hq q hqc
  have hrad : 0 < 6 * Real.sqrt d * H - vecEuclideanNorm (q - y) := by
    linarith only [hqy, hsH, hHpos]
  have hball : eBall q (6 * Real.sqrt d * H - vecEuclideanNorm (q - y)) ⊆
      eBall (latticePoint z0) (6 * S) := by
    refine Subset.trans (fun w hw => ?_) hU
    have h := vecEuclideanNorm_add_le (w - q) (q - y)
    rw [sub_add_sub_cancel] at h
    have hw' : vecEuclideanNorm (w - q) <
        6 * Real.sqrt d * H - vecEuclideanNorm (q - y) := hw
    change vecEuclideanNorm (w - y) < 6 * Real.sqrt d * H
    linarith only [h, hw']
  have h := cmp_norm_add_le_of_eBall_subset hd hrad hball
  change vecEuclideanNorm (q - latticePoint z0) < 6 * S - 4 * H
  linarith only [h, hqy, hsH, hHpos]

/-- **`Σ_{W ∈ 𝒮'} π_W = 1` on `U ∖ Σ_H`** (Section 11). -/
theorem finsum_cmpCells_eq_one (hd : 0 < d) {π : Vec d → ℝ} (hπ : PartitionSpec π)
    (p : ConstructionParams d) (n ν : ℕ) (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) {y : Vec d}
    (hyU : y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (hy : y ∉ cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
      (p.rShifted (n + 1))) :
    ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
      cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y = 1 := by
  have hHpos : 0 < p.rShifted (n + 1) := by
    unfold ConstructionParams.rShifted
    positivity
  have hsupp : Function.support (fun k => cmpCellWeight π (p.rShifted (n + 1))
      (cellCenter p n z k) y) ⊆ cmpCells p n ν z z0 Pm := by
    intro k hk
    have h := cmp_mem_cube.mp (mem_cube_of_cmpCellWeight_ne_zero hπ hHpos hk)
    refine mem_cmpCells_of_meets hd p n ν z z0 Pm k (y := y) ?_ hyU hy
    exact cmp_mem_cube.mpr fun i => (h i).trans_le (by linarith only [hHpos])
  rw [finsum_mem_def, indicator_eq_self.mpr hsupp]
  exact finsum_cmpCellWeight_eq_one hπ hHpos (latticePoint z) y

/-! ### The components of `H(3.6)` (Section 11) -/

/-- A component of `H(3.6)` has diameter at most `8 ρ` when every `r̂_β ≤ ρ`. -/
theorem cmp_component_diam {p : ConstructionParams d} {n : ℕ} {L : Set (Label d)}
    (hL : IsAdmissibleHierarchy p.S n L) {g ρ : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ L, ∀ γ ∈ L, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    (hρ : 0 ≤ ρ) (hrad : ∀ β ∈ L, cRad d * β.radius ≤ ρ)
    {x : Vec d} (hx : x ∈ fillBalls L 3.6) :
    ∀ y ∈ connectedComponentIn (fillBalls L 3.6) x,
      ∀ w ∈ connectedComponentIn (fillBalls L 3.6) x, vecEuclideanNorm (y - w) ≤ 8 * ρ := by
  intro y hy w hw
  have h := Foundations.ConstitutiveCore.diameter_component_fill_le (U := univ) hL hg hg' hgap
    hx ⟨x, mem_connectedComponentIn hx, mem_univ _⟩ y hy w hw
  have hu : uStar L univ ≤ ρ := by
    refine Real.sSup_le ?_ hρ
    rintro r ⟨β, hβ, rfl, -⟩
    exact hrad β hβ
  exact h.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

/-- **A component `D_i = U ∩ D̂_i` missing `Σ_H` is whole** (Section 11). -/
theorem cmp_component_whole (hd : 0 < d) {U P C : Set (Vec d)} {H : ℝ} (hH : 0 < H)
    (hdiam : ∀ y ∈ C, ∀ w ∈ C, vecEuclideanNorm (y - w) ≤ H / 10 ^ 4)
    (hmeet : (U ∩ C).Nonempty) (hmiss : Disjoint (U ∩ C) (cmpSigmaH U P H)) : C ⊆ U := by
  obtain ⟨y, hyU, hyC⟩ := hmeet
  have hs := cmp_one_le_sqrt hd
  have hsH : H ≤ Real.sqrt d * H := le_mul_of_one_le_left hH.le hs
  have hρ : 0 < 6 * Real.sqrt d * H := by
    have : 0 < Real.sqrt d := zero_lt_one.trans_le hs
    positivity
  obtain ⟨hU, -⟩ := cmp_ball_of_notMem_strip hρ hyU
    (disjoint_left.mp hmiss ⟨hyU, hyC⟩)
  intro w hw
  refine hU ?_
  change vecEuclideanNorm (w - y) < 6 * Real.sqrt d * H
  exact (hdiam w hw y hyC).trans_lt (by linarith only [hsH, hH])

/-- **A component missing `Σ_H` lies in `3W/2` for every cell with `π_W ≠ 0` somewhere on it,
and all these cells are in `𝒮'`** (Section 11). -/
theorem cmp_component_in_cells (hd : 0 < d) {π : Vec d → ℝ} (hπ : PartitionSpec π)
    (p : ConstructionParams d) (n ν : ℕ) (z z0 : Fin d → ℤ) (Pm : Set (Vec d))
    {C : Set (Vec d)}
    (hdiam : ∀ y ∈ C, ∀ w ∈ C, vecEuclideanNorm (y - w) ≤ p.rShifted (n + 1) / 10 ^ 4)
    (hmeet : (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) ∩ C).Nonempty)
    (hmiss : Disjoint (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) ∩ C)
      (cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
        (p.rShifted (n + 1))))
    (k : Fin d → ℤ) {y : Vec d} (hyC : y ∈ C)
    (hπy : cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y ≠ 0) :
    C ⊆ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ∧
      k ∈ cmpCells p n ν z z0 Pm := by
  have hH : 0 < p.rShifted (n + 1) := by
    unfold ConstructionParams.rShifted
    positivity
  have hCU := cmp_component_whole hd hH hdiam hmeet hmiss
  have hy := cmp_mem_cube.mp (mem_cube_of_cmpCellWeight_ne_zero hπ hH hπy)
  have hsub : C ⊆ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) := by
    intro w hw
    refine cmp_mem_cube.mpr fun i => ?_
    have h1 : |w i - y i| ≤ p.rShifted (n + 1) / 10 ^ 4 := by
      have h := (abs_apply_le_vecEuclideanNorm (w - y) i).trans (hdiam w hw y hyC)
      rwa [Pi.sub_apply] at h
    have h2 := abs_sub_le (w i) (y i) (cellCenter p n z k i)
    linarith only [h1, h2, hy i, hH]
  exact ⟨hsub, mem_cmpCells_of_meets hd p n ν z z0 Pm k (hsub hyC) (hCU hyC)
    (disjoint_left.mp hmiss ⟨hCU hyC, hyC⟩)⟩

/-- **A component meeting `Σ_H` lies in `Σ_H^+`, together with the cells meeting it**
(Section 11); here a cell *meets* the component if already `2W` does. -/
theorem cmp_component_in_strip (hd : 0 < d) {U P C : Set (Vec d)} {H : ℝ} (hH : 0 < H)
    (hdiam : ∀ y ∈ C, ∀ w ∈ C, vecEuclideanNorm (y - w) ≤ H / 10 ^ 4)
    (hmeet : (C ∩ cmpSigmaH U P H).Nonempty) :
    C ⊆ cmpSigmaHPlus U P H ∧
      ∀ xW : Vec d, (cube xW (2 * H) ∩ C).Nonempty →
        cube xW (2 * H) ⊆ cmpSigmaHPlus U P H := by
  obtain ⟨y, hyC, hyS⟩ := hmeet
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp hyS
  have hyq' : vecEuclideanNorm (y - q) < 6 * Real.sqrt d * H := hyq
  have hs := cmp_one_le_sqrt hd
  have hsH : H ≤ Real.sqrt d * H := le_mul_of_one_le_left hH.le hs
  have hC : ∀ w ∈ C, vecEuclideanNorm (w - q) < 6 * Real.sqrt d * H + H / 10 ^ 4 := by
    intro w hw
    have h := vecEuclideanNorm_add_le (w - y) (y - q)
    rw [sub_add_sub_cancel] at h
    linarith only [h, hdiam w hw y hyC, hyq']
  refine ⟨fun w hw => mem_iUnion₂.mpr ⟨q, hq, ?_⟩, ?_⟩
  · change vecEuclideanNorm (w - q) < 10 * Real.sqrt d * H
    exact (hC w hw).trans_le (by linarith only [hsH, hH])
  · rintro xW ⟨w, hwW, hwC⟩ v hv
    refine mem_iUnion₂.mpr ⟨q, hq, ?_⟩
    change vecEuclideanNorm (v - q) < 10 * Real.sqrt d * H
    have h := vecEuclideanNorm_add_le (v - w) (w - q)
    rw [sub_add_sub_cancel] at h
    have hvw := cmp_norm_sub_le_of_mem_cube hwW hv (by linarith only [hH])
    have h2 : Real.sqrt d * (2 * H / 2 + 2 * H / 2) = 2 * (Real.sqrt d * H) := by ring
    linarith only [h, hvw, h2, hC w hwC, hsH, hH]

end IsotropicDrift.UpdateCompetitor
