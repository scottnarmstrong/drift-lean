/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Cover.Moments
public import IsotropicDrift.Proofs.Cover.ScaleFacts
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
import IsotropicDrift.Foundations.CoverProb.Marks
import IsotropicDrift.Foundations.CoverProb.BoxTail
import IsotropicDrift.Foundations.CoverProb.LocalColours
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The marked boxes of the cover events

The boxes `H_D y + H_D □̄₀` and their marks (Section 15), and the probability that too
many boxes of one color are marked (Section 15).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
variable {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {run : Run d} {bad : Set Ω}

/-- `H_D = D^{1-τ/8}` (Section 15). -/
noncomputable def boxSide (τ D : ℝ) : ℝ := D ^ (1 - τ / 8)

/-- `T_D = ¼ (D/2)^δ` (Section 15). -/
noncomputable def markLevel (δ D : ℝ) : ℝ := (1 / 4 : ℝ) * (D / 2) ^ δ

/-- The center `H y` of the box of index `y`. -/
def boxCenter (H : ℝ) (y : Fin d → ℤ) : PDE.Vec d := fun j => H * (y j : ℝ)

/-- The box `y` is marked: `ρ_n ∨ ρ_n⁻¹ > T` somewhere in it for some `n ∈ [N₀, N₁]`
(Section 15). -/
def Marked (bad : Set Ω) (run : Run d) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (H T : ℝ) (N₀ N₁ : ℕ) (y : Fin d → ℤ) (ω : Ω) :
    Prop :=
  ∃ n ∈ Finset.Icc N₀ N₁, ∃ x ∈ cube (boxCenter H y) H,
    T < max (regRho bad run a bs n ω x) (regRho bad run a bs n ω x)⁻¹

/-- The color representative: the box `4i + c`. -/
def colored (c : Fin d → Fin 4) (i : Fin d → ℤ) : Fin d → ℤ := fun j => 4 * i j + (c j : ℕ)

/-- The range of the indices `i` of the boxes meeting `4D□₀`. -/
noncomputable def boxIdx (d : ℕ) (τ D : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ =>
    Finset.Icc (-⌊D ^ (τ / 8) / 2 + 1⌋) ⌊D ^ (τ / 8) / 2 + 1⌋

open Classical in
/-- More than `k` boxes of some color are marked (Section 15). -/
def manyMarks (bad : Set Ω) (run : Run d) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (τ δ D : ℝ) (N₀ N₁ k : ℕ) : Set Ω :=
  {ω | ∃ c : Fin d → Fin 4, k < ((boxIdx d τ D).filter fun i =>
    Marked bad run a bs (boxSide τ D) (markLevel δ D) N₀ N₁ (colored c i) ω).card}

/-- A mark is witnessed along a dense sequence. -/
private theorem marked_iff (D : IsCoverData p kit P run a bs bad) (H T : ℝ) (N₀ N₁ : ℕ)
    (y : Fin d → ℤ) (ω : Ω) :
    Marked bad run a bs H T N₀ N₁ y ω ↔
      ∃ n ∈ Finset.Icc N₀ N₁, ∃ k : ℕ, denseSeq (PDE.Vec d) k ∈ cube (boxCenter H y) H ∧
        T < max (regRho bad run a bs n ω (denseSeq (PDE.Vec d) k))
          (regRho bad run a bs n ω (denseSeq (PDE.Vec d) k))⁻¹ := by
  constructor
  · rintro ⟨n, hn, x, hx, hT⟩
    have hc := continuous_regRho D n ω
    have hopen : IsOpen (cube (boxCenter H y) H ∩
        {z | T < max (regRho bad run a bs n ω z) (regRho bad run a bs n ω z)⁻¹}) :=
      (Foundations.PoincareForms.isOpen_cube _ _).inter
        (isOpen_lt continuous_const (hc.max (hc.inv₀ fun z => (regRho_pos D n ω z).ne')))
    obtain ⟨z, hz, k, rfl⟩ : ∃ z ∈ cube (boxCenter H y) H ∩
        {z | T < max (regRho bad run a bs n ω z) (regRho bad run a bs n ω z)⁻¹},
        z ∈ range (denseSeq (PDE.Vec d)) := by
      obtain ⟨z, hz⟩ := (denseRange_denseSeq (PDE.Vec d)).exists_mem_open hopen ⟨x, hx, hT⟩
      exact ⟨_, hz, z, rfl⟩
    exact ⟨n, hn, k, hz.1, hz.2⟩
  · rintro ⟨n, hn, k, hk, hT⟩
    exact ⟨n, hn, _, hk, hT⟩

theorem measurableSet_marked (D : IsCoverData p kit P run a bs bad) (H T : ℝ) (N₀ N₁ : ℕ)
    (y : Fin d → ℤ) : MeasurableSet {ω | Marked bad run a bs H T N₀ N₁ y ω} := by
  have heq : {ω | Marked bad run a bs H T N₀ N₁ y ω} =
      ⋃ n ∈ Finset.Icc N₀ N₁, ⋃ (k : ℕ)
        (_ : denseSeq (PDE.Vec d) k ∈ cube (boxCenter H y) H),
        {ω | T < max (regRho bad run a bs n ω (denseSeq (PDE.Vec d) k))
          (regRho bad run a bs n ω (denseSeq (PDE.Vec d) k))⁻¹} := by
    ext ω
    rw [mem_ofPred_eq, marked_iff D]
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [heq]
  refine MeasurableSet.biUnion (Finset.Icc N₀ N₁).countable_toSet fun n _ => ?_
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ?_
  have hm := measurable_regRho_point D n (denseSeq (PDE.Vec d) k)
  exact measurableSet_lt measurable_const (hm.max hm.inv)

theorem measurableSet_manyMarks (D : IsCoverData p kit P run a bs bad) (τ δ R : ℝ)
    (N₀ N₁ k : ℕ) : MeasurableSet (manyMarks bad run a bs τ δ R N₀ N₁ k) := by
  classical
  have hcount (c : Fin d → Fin 4) : Measurable fun ω => ((boxIdx d τ R).filter fun i =>
      Marked bad run a bs (boxSide τ R) (markLevel δ R) N₀ N₁ (colored c i) ω).card := by
    have heq : (fun ω => ((boxIdx d τ R).filter fun i =>
        Marked bad run a bs (boxSide τ R) (markLevel δ R) N₀ N₁ (colored c i) ω).card) =
        fun ω => ∑ i ∈ boxIdx d τ R, if Marked bad run a bs (boxSide τ R) (markLevel δ R)
          N₀ N₁ (colored c i) ω then 1 else 0 :=
      funext fun ω => by rw [Finset.card_filter]
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (measurableSet_marked D _ _ _ _ _) measurable_const measurable_const
  have heq : manyMarks bad run a bs τ δ R N₀ N₁ k =
      ⋃ c : Fin d → Fin 4, {ω | k < ((boxIdx d τ R).filter fun i =>
        Marked bad run a bs (boxSide τ R) (markLevel δ R) N₀ N₁ (colored c i) ω).card} := by
    ext ω
    simp only [manyMarks, mem_ofPred_eq, mem_iUnion]
  rw [heq]
  exact MeasurableSet.iUnion fun c => measurableSet_lt measurable_const (hcount c)

/-- A mark depends only on the environment near the box, up to the exceptional set
(Section 15). -/
private theorem exists_local_mark (D : IsCoverData p kit P run a bs bad) {H : ℝ}
    (hH : 0 < H) (T : ℝ) (N₀ N₁ : ℕ) (y : Fin d → ℤ) :
    ∃ S : Set Ω, MeasurableSet[fieldSigma a bs (p.S.m N₁)
        (Metric.ball (fun j => H * (y j : ℝ)) (H / 2 + 13 * (3 : ℝ) ^ p.S.m N₁))] S ∧
      ∀ ω ∉ bad, (ω ∈ S ↔ Marked bad run a bs H T N₀ N₁ y ω) := by
  classical
  have key (n k : ℕ) (hk : denseSeq (PDE.Vec d) k ∈ cube (boxCenter H y) H)
      (hn : n ∈ Finset.Icc N₀ N₁) : ∃ g : Ω → ℝ, Measurable[fieldSigma a bs (p.S.m N₁)
        (Metric.ball (fun j => H * (y j : ℝ)) (H / 2 + 13 * (3 : ℝ) ^ p.S.m N₁))] g ∧
        ∀ ω ∉ bad, g ω = regRho bad run a bs n ω (denseSeq (PDE.Vec d) k) := by
    have hball : cube (boxCenter H y) H = Metric.ball (boxCenter H y) (H / 2) :=
      Foundations.PoincareForms.cube_eq_metric_ball _ hH
    have hUb : Bornology.IsBounded (cube (boxCenter H y) H) := by
      rw [hball]
      exact Metric.isBounded_ball
    obtain ⟨g, hg, hgf⟩ := exists_local_point D n
      (Foundations.PoincareForms.isOpen_cube _ _) hUb hk
    have hnN : n ≤ N₁ := (Finset.mem_Icc.mp hn).2
    have hr : p.S.r n ≤ (3 : ℝ) ^ p.S.m N₁ := r_mono p.S hnN
    have hr0 : 0 < (3 : ℝ) ^ p.S.m N₁ := by positivity
    have hsub : thicken (12 * p.S.r n) (cube (boxCenter H y) H) ⊆
        Metric.ball (fun j => H * (y j : ℝ)) (H / 2 + 13 * (3 : ℝ) ^ p.S.m N₁) := by
      rintro x (hx | ⟨z, hz, hxz⟩)
      · rw [hball, Metric.mem_ball] at hx
        change dist x (boxCenter H y) < _
        linarith only [hx, hr0]
      · rw [hball, Metric.mem_ball] at hz
        change dist x (boxCenter H y) < _
        linarith only [hz, hxz, hr, hr0, dist_triangle x z (boxCenter H y)]
    exact ⟨g, hg.mono (le_trans (Foundations.fieldSigma_mono_scale a bs (m_mono p.S hnN) _)
      (Foundations.fieldSigma_mono_set a bs _ hsub)) le_rfl, hgf⟩
  choose g hg hgf using key
  refine ⟨⋃ (n : ℕ) (hn : n ∈ Finset.Icc N₀ N₁) (k : ℕ)
    (hk : denseSeq (PDE.Vec d) k ∈ cube (boxCenter H y) H),
      {ω | T < max (g n k hk hn ω) (g n k hk hn ω)⁻¹}, ?_, fun ω hω => ?_⟩
  · refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hn =>
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => ?_
    exact measurableSet_lt measurable_const ((hg n k hk hn).max (hg n k hk hn).inv)
  · rw [marked_iff D]
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn, k, hk, h⟩
      rw [hgf n k hk hn ω hω] at h
      exact ⟨n, hn, k, hk, h⟩
    · rintro ⟨n, hn, k, hk, h⟩
      refine ⟨n, hn, k, hk, ?_⟩
      rwa [hgf n k hk hn ω hω]

/-- A box whose closure meets `4D□₀` has its index among the colored indices. -/
theorem exists_colored_mem {τ D : ℝ} (hD : 1 ≤ D) (hτ : 0 ≤ τ) {y : Fin d → ℤ}
    {x : PDE.Vec d} (hx : ∀ j, |x j - boxSide τ D * (y j : ℝ)| ≤ boxSide τ D / 2)
    (hxD : x ∈ cube 0 (4 * D)) :
    ∃ c : Fin d → Fin 4, ∃ i ∈ boxIdx d τ D, y = colored c i := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  set H := boxSide τ D with hH
  set E := D ^ (τ / 8) with hE
  have hH0 : 0 < H := Real.rpow_pos_of_pos hD0 _
  have hHE : H * E = D := by
    rw [hH, hE, boxSide, ← Real.rpow_add hD0, show 1 - τ / 8 + τ / 8 = 1 by ring,
      Real.rpow_one]
  have hE1 : 1 ≤ E := Real.one_le_rpow hD (div_nonneg hτ (by norm_num))
  let c : Fin d → Fin 4 := fun j => ⟨(y j % 4).toNat, by
    have h1 := Int.emod_nonneg (y j) (show (4 : ℤ) ≠ 0 by norm_num)
    have h2 := Int.emod_lt_of_pos (y j) (show (0 : ℤ) < 4 by norm_num)
    omega⟩
  let i : Fin d → ℤ := fun j => y j / 4
  have hy : y = colored c i := by
    funext j
    have h1 := Int.emod_nonneg (y j) (show (4 : ℤ) ≠ 0 by norm_num)
    simp only [colored, c, i]
    omega
  refine ⟨c, i, Fintype.mem_piFinset.mpr fun j => ?_, hy⟩
  change i j ∈ Finset.Icc (-⌊E / 2 + 1⌋) ⌊E / 2 + 1⌋
  have h1 := abs_le.mp (hx j)
  have h2 := hxD j (mem_univ _)
  simp only [Pi.zero_apply, zero_sub, zero_add] at h2
  have hyj : |(y j : ℝ)| ≤ 2 * E + 1 / 2 := by
    have h3 : H * |(y j : ℝ)| ≤ H * (2 * E + 1 / 2) := by
      have h4 : |H * (y j : ℝ)| ≤ 2 * D + H / 2 := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · linarith only [h1.2, h2.1]
        · linarith only [h1.1, h2.2]
      rw [abs_mul, abs_of_pos hH0] at h4
      calc
        _ ≤ 2 * D + H / 2 := h4
        _ = _ := by rw [← hHE]; ring
    exact le_of_mul_le_mul_left h3 hH0
  have hc : y j = 4 * i j + ((c j : ℕ) : ℤ) := congrFun hy j
  have hcj : ((c j : ℕ) : ℝ) ≤ 3 := by
    have : (c j : ℕ) ≤ 3 := Nat.le_of_lt_succ (c j).isLt
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ((c j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcR : (y j : ℝ) = 4 * (i j : ℝ) + ((c j : ℕ) : ℝ) := by exact_mod_cast hc
  have h5 := abs_le.mp hyj
  have hupper : (i j : ℝ) ≤ E / 2 + 1 := by linarith only [h5.2, hcR, hc0, hE1]
  have hlower : -(E / 2 + 1) ≤ (i j : ℝ) := by linarith only [h5.1, hcR, hcj, hE1]
  refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr hupper⟩
  have h6 : -i j ≤ ⌊E / 2 + 1⌋ := Int.le_floor.mpr (by
    push_cast
    linarith only [hlower])
  omega

private theorem card_boxIdx_le {τ D : ℝ} (hD : 1 ≤ D) (hτ : 0 ≤ τ) :
    ((boxIdx d τ D).card : ℝ) ≤ (4 : ℝ) ^ d * D ^ ((d : ℝ) * τ / 8) := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  set E := D ^ (τ / 8) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow hD (div_nonneg hτ (by norm_num))
  have hM : 0 ≤ ⌊E / 2 + 1⌋ := Int.floor_nonneg.mpr (by linarith only [hE1])
  have hcard : ((Finset.Icc (-⌊E / 2 + 1⌋) ⌊E / 2 + 1⌋).card : ℝ) ≤ 4 * E := by
    have h : ((Finset.Icc (-⌊E / 2 + 1⌋) ⌊E / 2 + 1⌋).card : ℤ) = 2 * ⌊E / 2 + 1⌋ + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      ring
    have h' : ((Finset.Icc (-⌊E / 2 + 1⌋) ⌊E / 2 + 1⌋).card : ℝ) =
        2 * (⌊E / 2 + 1⌋ : ℝ) + 1 := by exact_mod_cast h
    have hf := Int.floor_le (E / 2 + 1)
    rw [h']
    linarith only [hf, hE1]
  have hpow : E ^ d = D ^ ((d : ℝ) * τ / 8) := by
    rw [hE, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
    congr 1
    ring
  unfold boxIdx
  rw [Fintype.card_piFinset, Finset.prod_const, card_univ, Fintype.card_fin, Nat.cast_pow,
    ← hpow, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard d

/-- The integer points of an open interval of length `H + 1`. -/
private theorem exists_cells {H : ℝ} (hH : 0 ≤ H) (y : PDE.Vec d) :
    ∃ s : Finset (Fin d → ℤ), (s.card : ℝ) ≤ (H + 2) ^ d ∧
      ∀ w : Fin d → ℤ, (∀ j, |(w j : ℝ) - y j| ≤ (H + 1) / 2) → w ∈ s := by
  let I : Fin d → Finset ℤ := fun j =>
    Finset.Icc ⌈y j - (H + 1) / 2⌉ ⌊y j + (H + 1) / 2⌋
  refine ⟨Fintype.piFinset I, ?_, fun w hw => Fintype.mem_piFinset.mpr fun j => ?_⟩
  · have hI (j : Fin d) : ((I j).card : ℝ) ≤ H + 2 := by
      have h1 := Int.floor_le (y j + (H + 1) / 2)
      have h2 := Int.le_ceil (y j - (H + 1) / 2)
      rcases le_or_gt 0 (⌊y j + (H + 1) / 2⌋ + 1 - ⌈y j - (H + 1) / 2⌉) with h | h
      · have hc : ((I j).card : ℤ) =
            ⌊y j + (H + 1) / 2⌋ + 1 - ⌈y j - (H + 1) / 2⌉ := by
          simp only [I, Int.card_Icc, Int.toNat_of_nonneg h]
        have hc' : ((I j).card : ℝ) =
            (⌊y j + (H + 1) / 2⌋ : ℝ) + 1 - (⌈y j - (H + 1) / 2⌉ : ℝ) := by
          exact_mod_cast hc
        rw [hc']
        linarith only [h1, h2]
      · have hc : (I j).card = 0 := by
          simp only [I, Int.card_Icc, Int.toNat_of_nonpos h.le]
        rw [hc, Nat.cast_zero]
        linarith only [hH]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => hI j).trans ?_
    rw [Finset.prod_const, card_univ, Fintype.card_fin]
  · have h := abs_le.mp (hw j)
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith only [h.1]),
      Int.le_floor.mpr (by linarith only [h.2])⟩

/-- A marked box has a unit cell where the supremum exceeds the mark level
(Section 15). -/
private theorem marked_subset_cells (D : IsCoverData p kit P run a bs bad) {H T : ℝ}
    (N₀ N₁ : ℕ) (y : Fin d → ℤ) (s : Finset (Fin d → ℤ))
    (hs : ∀ w : Fin d → ℤ, (∀ j, |(w j : ℝ) - H * (y j : ℝ)| ≤ (H + 1) / 2) → w ∈ s) :
    {ω | Marked bad run a bs H T N₀ N₁ y ω} ⊆
      ⋃ i ∈ (Finset.Icc N₀ N₁) ×ˢ s, {ω | ENNReal.ofReal T < markSup bad run a bs i.1 i.2 ω} := by
  rintro ω ⟨n, hn, x, hx, hT⟩
  let w : Fin d → ℤ := fun j => round (x j)
  have hxw (j : Fin d) : |x j - (w j : ℝ)| ≤ 1 / 2 := abs_sub_round (x j)
  have hws : w ∈ s := by
    refine hs w fun j => ?_
    have h1 := abs_le.mp (hxw j)
    have h2 := hx j (mem_univ _)
    simp only [boxCenter, Set.mem_Ioo] at h2
    exact abs_le.mpr ⟨by linarith only [h1.2, h2.1], by linarith only [h1.1, h2.2]⟩
  refine mem_iUnion₂.mpr ⟨(n, w), Finset.mem_product.mpr ⟨hn, hws⟩, ?_⟩
  change ENNReal.ofReal T < markSup bad run a bs n w ω
  have hc := continuous_regRho D n ω
  have hcm : Continuous fun z => ENNReal.ofReal
      (max (regRho bad run a bs n ω z) (regRho bad run a bs n ω z)⁻¹) :=
    ENNReal.continuous_ofReal.comp (hc.max (hc.inv₀ fun z => (regRho_pos D n ω z).ne'))
  have hcl : x ∈ closure (cube (latticePoint w) (1 : ℝ)) := by
    rw [Foundations.PoincareForms.cube_eq_metric_ball _ zero_lt_one,
      closure_ball _ (by norm_num : (1 : ℝ) / 2 ≠ 0), Metric.mem_closedBall,
      dist_pi_le_iff (by norm_num)]
    exact fun j => by
      rw [Real.dist_eq]
      exact hxw j
  have hle : ENNReal.ofReal
      (max (regRho bad run a bs n ω x) (regRho bad run a bs n ω x)⁻¹) ≤
        markSup bad run a bs n w ω := by
    refine le_on_closure (f := fun z => ENNReal.ofReal
      (max (regRho bad run a bs n ω z) (regRho bad run a bs n ω z)⁻¹))
      (g := fun _ => markSup bad run a bs n w ω) (fun z hz => ?_) hcm.continuousOn
      continuousOn_const hcl
    exact le_iSup₂ (f := fun z (_ : z ∈ cube (latticePoint w) (1 : ℝ)) => ENNReal.ofReal
      (max (regRho bad run a bs n ω z) (regRho bad run a bs n ω z)⁻¹)) z hz
  refine lt_of_lt_of_le ?_ hle
  have hpos : 0 < max (regRho bad run a bs n ω x) (regRho bad run a bs n ω x)⁻¹ :=
    lt_max_of_lt_left (regRho_pos D n ω x)
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hT

/-- The probabilities that clause (b) of the events fails, at the thresholds `⌈(log D)²⌉` and
zero (Section 15). -/
theorem measure_manyMarks_le (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
        {p : ConstructionParams d} {kit : Kit d} {run : Run d} {bad : Set Ω},
        IsCoverData p kit P run a bs bad → ScaleDecomposition P 1 p.η p.α a bs →
        p.K = K → p.α = α →
        ∀ D : ℝ, D₀ ≤ D → ∀ N₀ N₁ : ℕ, N₁ ≤ N₀ + 9 →
          27 * (3 : ℝ) ^ p.S.m N₁ < 3 * boxSide (K.tau α) D →
          P (manyMarks bad run a bs (K.tau α) (K.delta α) D N₀ N₁ ⌈(Real.log D) ^ 2⌉₊) ≤
              ENNReal.ofReal ((4 : ℝ) ^ d * Real.exp (-(Real.log D) ^ 3)) ∧
            P (manyMarks bad run a bs (K.tau α) (K.delta α) D N₀ N₁ 0) ≤
              ENNReal.ofReal ((4 : ℝ) ^ d * D ^ (-(99999 * d : ℝ))) := by
  have hτ : 0 < K.tau α := K.tau_pos hα
  have hτ1 : K.tau α ≤ 1 := K.tau_bounds.1.trans (by norm_num)
  obtain ⟨C, hC, hbox⟩ := CoverProb.measure_box_marked K hd hα
  obtain ⟨D₀, hD₀, hcol⟩ := CoverProb.measure_marked_colours (d := d) hd hτ1
    ((4 : ℝ) ^ d) C hC.le
  refine ⟨D₀, hD₀, ?_⟩
  intro Ω _ P _ a bs p kit run bad Dat hscale hK hα' D hD N₀ N₁ hN hsep
  subst hK hα'
  classical
  have hD1 : 1 ≤ D := hD₀.trans hD
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  set τ := p.K.tau p.α with hτdef
  set δ := p.K.delta p.α with hδdef
  set H := boxSide τ D with hHdef
  set T := markLevel δ D with hTdef
  have hH : 0 < H := Real.rpow_pos_of_pos hD0 _
  choose S hS hSM using fun y : Fin d → ℤ => exists_local_mark Dat hH T N₀ N₁ y
  have hcolor (c : Fin d → Fin 4) : Function.Injective (colored c) := by
    intro i j h
    funext k
    have := congrFun h k
    simp only [colored] at this
    omega
  have hind (c : Fin d → Fin 4) : iIndepSet (fun i => S (colored c i)) P := by
    refine CoverProb.iIndepSet_box_marks Dat.env hscale (p.S.m N₁) H hsep (colored c)
      (hcolor c) (fun i j k => ?_) _ (fun i => hS (colored c i))
    rw [Int.modEq_iff_dvd]
    refine ⟨j k - i k, ?_⟩
    simp only [colored]
    ring
  have hprob (c : Fin d → Fin 4) (i : Fin d → ℤ) :
      P (S (colored c i)) ≤ ENNReal.ofReal (C * D ^ (-(100000 * d : ℝ))) := by
    let y := colored c i
    obtain ⟨s, hsc, hs⟩ := exists_cells hH.le (fun j => H * (y j : ℝ))
    have hcard : (((Finset.Icc N₀ N₁) ×ˢ s).card : ℝ) ≤ 10 * (H + 2) ^ d := by
      have hc : (Finset.Icc N₀ N₁).card ≤ 10 := by
        rw [Nat.card_Icc]
        omega
      rw [Finset.card_product, Nat.cast_mul]
      exact mul_le_mul (by exact_mod_cast hc) hsc (Nat.cast_nonneg _) (by norm_num)
    have h := (hbox (P := P) D hD1 ((Finset.Icc N₀ N₁) ×ˢ s)
      (fun i => markSup bad run a bs i.1 i.2) hcard
      (fun i _ => (measurable_markSup Dat i.1 i.2).aemeasurable)
      (fun i _ => lintegral_markSup_le Dat hd i.1 i.2)).2
    have hae : S y ≤ᵐ[P] ({ω | Marked bad run a bs H T N₀ N₁ y ω} : Set Ω) := by
      filter_upwards [Dat.ae_notMem] with ω hω hmem
      exact (hSM y ω hω).mp hmem
    exact (measure_mono_ae hae).trans
      ((measure_mono (marked_subset_cells Dat N₀ N₁ y s hs)).trans h)
  have h := hcol (P := P) D hD (Finset.univ : Finset (Fin d → Fin 4))
    (fun _ => boxIdx d τ D) (fun c i => S (colored c i)) (by simp)
    (fun c _ => card_boxIdx_le hD1 hτ.le) (fun c _ => hind c) (fun c _ i _ => hprob c i)
  have htrans (k : ℕ) : P (manyMarks bad run a bs τ δ D N₀ N₁ k) ≤
      P (⋃ c ∈ (Finset.univ : Finset (Fin d → Fin 4)),
        {ω | k < ((boxIdx d τ D).filter fun i => ω ∈ S (colored c i)).card}) := by
    refine measure_mono_ae ?_
    filter_upwards [Dat.ae_notMem] with ω hω hmem
    obtain ⟨c, hc⟩ := hmem
    refine mem_iUnion₂.mpr ⟨c, Finset.mem_univ _, ?_⟩
    change k < ((boxIdx d τ D).filter fun i => ω ∈ S (colored c i)).card
    have heq : ((boxIdx d τ D).filter fun i => ω ∈ S (colored c i)) =
        (boxIdx d τ D).filter fun i =>
          Marked bad run a bs H T N₀ N₁ (colored c i) ω :=
      Finset.filter_congr fun i _ => hSM (colored c i) ω hω
    rw [heq]
    exact hc
  exact ⟨(htrans _).trans h.1, (htrans 0).trans h.2⟩

end IsotropicDrift.Cover

end
