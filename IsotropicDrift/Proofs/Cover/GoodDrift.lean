/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Cover.Density
public import IsotropicDrift.Proofs.Cover.ScaleFacts
public import IsotropicDrift.Foundations.DriftLimit.IncrementBounds
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
import IsotropicDrift.Foundations.CoverProb.CoverEvents
import IsotropicDrift.Foundations.DriftLimit.MomentCubes
import IsotropicDrift.Foundations.Gamma.Moments
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The good events and the drift increments of the cover events

Clause (a) of the events of Section 15 and its failure probability
(Section 15).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction IsotropicDrift.DriftLimit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
variable {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {run : Run d} {bad : Set Ω}

/-- The integer points of `8D□₀`. -/
noncomputable def points (d : ℕ) (D : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-⌊4 * D⌋) ⌊4 * D⌋

/-- The indices `k` of the cubes `3^l k + □_l` which can meet `2D□₀`. -/
noncomputable def levelIdx (d : ℕ) (D : ℝ) (l : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-⌊D / 3 ^ l + 1 / 2⌋) ⌊D / 3 ^ l + 1 / 2⌋

/-- The lattice point `3^l k`. -/
def levelPoint (l : ℕ) (k : Fin d → ℤ) : Fin d → ℤ := fun i => 3 ^ l * k i

/-- The threshold of the drift increments at level `l` (Section 15, with the factor
`6 ≥ 2e` from the conversion of the moments into the tail). -/
noncomputable def incLevel (η α D : ℝ) (l : ℕ) : ℝ :=
  6 * ((l : ℝ) + 1) * (Real.log D) ^ 2 * η * (3 : ℝ) ^ (-(α * l))

/-- The failure of clause (a) (Section 15). -/
def goodBad (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (bad : Set Ω)
    (D : ℝ) (Nm Np : ℕ) : Set Ω :=
  {ω | (∃ n ∈ Finset.Icc (Nm - 8) Np, ∃ z ∈ points d D,
      ω ∉ bad ∧ ¬ good p kit run n z (realize a bs ω)) ∨
    ∃ l : ℕ, p.S.m Nm ≤ l ∧ ∃ k ∈ levelIdx d D l,
      ENNReal.ofReal (incLevel p.η p.α D l) <
        driftCubeNorm (levelPoint l k) l (increment bs (l + 1) ω)}

private theorem measurableSet_notGood (D : IsCoverData p kit P run a bs bad) (n : ℕ)
    (z : Fin d → ℤ) :
    MeasurableSet {ω | ω ∉ bad ∧ ¬ good p kit run n z (realize a bs ω)} := by
  have h := (D.induction_spec n).h1_events.1 z
  obtain ⟨S, hS, hSE⟩ := exists_fieldSet (a := a) (bs := bs) h
  have heq : {ω | ω ∉ bad ∧ ¬ good p kit run n z (realize a bs ω)} = badᶜ ∩ Sᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    refine and_congr_right fun hω => not_congr ?_
    exact (hSE ω (D.good_space ω hω)).symm
  rw [heq]
  exact D.bad_meas.compl.inter (Foundations.fieldSigma_le D.env _ _ _ hS).compl

theorem measurableSet_goodBad (hd : 0 < d) (D : IsCoverData p kit P run a bs bad) (R : ℝ)
    (Nm Np : ℕ) : MeasurableSet (goodBad p kit run a bs bad R Nm Np) := by
  have heq : goodBad p kit run a bs bad R Nm Np =
      (⋃ n ∈ Finset.Icc (Nm - 8) Np, ⋃ z ∈ points d R,
        {ω | ω ∉ bad ∧ ¬ good p kit run n z (realize a bs ω)}) ∪
      ⋃ (l : ℕ) (_ : p.S.m Nm ≤ l), ⋃ k ∈ levelIdx d R l,
        {ω | ENNReal.ofReal (incLevel p.η p.α R l) <
          driftCubeNorm (levelPoint l k) l (increment bs (l + 1) ω)} := by
    ext ω
    simp only [goodBad, mem_ofPred_eq, mem_union, mem_iUnion, exists_prop]
  rw [heq]
  refine MeasurableSet.union ?_ ?_
  · exact MeasurableSet.biUnion (Finset.Icc (Nm - 8) Np).countable_toSet fun n _ =>
      MeasurableSet.biUnion (points d R).countable_toSet fun z _ =>
        measurableSet_notGood D n z
  · refine MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => ?_
    refine MeasurableSet.biUnion (levelIdx d R l).countable_toSet fun k _ => ?_
    exact measurableSet_lt measurable_const
      (measurable_driftCubeNorm hd (measurable_increment D.env.2 (l + 1)) _ l)

theorem mem_points {D : ℝ} {z : Fin d → ℤ} (h : latticePoint z ∈ cube 0 (8 * D)) :
    z ∈ points d D := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  have hi := h i (mem_univ _)
  simp only [Pi.zero_apply, zero_sub, zero_add, latticePoint, Set.mem_Ioo] at hi
  refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr (by linarith only [hi.2])⟩
  have h' : -z i ≤ ⌊4 * D⌋ := Int.le_floor.mpr (by
    push_cast
    linarith only [hi.1])
  omega

theorem mem_levelIdx {D : ℝ} {l : ℕ} {k : Fin d → ℤ}
    (h : (cube (latticePoint (levelPoint l k)) ((3 : ℝ) ^ l) ∩ cube 0 (2 * D)).Nonempty) :
    k ∈ levelIdx d D l := by
  obtain ⟨x, hx, hxD⟩ := h
  refine Fintype.mem_piFinset.mpr fun i => ?_
  have h1 := hx i (mem_univ _)
  have h2 := hxD i (mem_univ _)
  simp only [Pi.zero_apply, zero_sub, zero_add, latticePoint, levelPoint, Set.mem_Ioo,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h1 h2
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
  have h4 : |(k i : ℝ)| ≤ D / 3 ^ l + 1 / 2 := by
    have h5 : (3 : ℝ) ^ l * |(k i : ℝ)| ≤ D + (3 : ℝ) ^ l / 2 := by
      have h6 : |(3 : ℝ) ^ l * (k i : ℝ)| ≤ D + (3 : ℝ) ^ l / 2 :=
        abs_le.mpr ⟨by linarith only [h1.2, h2.1], by linarith only [h1.1, h2.2]⟩
      rwa [abs_mul, abs_of_pos h3] at h6
    refine le_of_mul_le_mul_left (h5.trans_eq ?_) h3
    field_simp
  have h7 := abs_le.mp h4
  refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr h7.2⟩
  have h' : -k i ≤ ⌊D / 3 ^ l + 1 / 2⌋ := Int.le_floor.mpr (by
    push_cast
    linarith only [h7.1])
  omega

private theorem card_piIcc_le (M : ℝ) (hM : 0 ≤ M) {B : ℝ} (hB : 2 * M + 1 ≤ B) :
    (((Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌊M⌋) ⌊M⌋).card : ℕ) : ℝ) ≤ B ^ d := by
  have h0 : 0 ≤ ⌊M⌋ := Int.floor_nonneg.mpr hM
  have h : ((Finset.Icc (-⌊M⌋) ⌊M⌋).card : ℤ) = 2 * ⌊M⌋ + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    ring
  have h' : ((Finset.Icc (-⌊M⌋) ⌊M⌋).card : ℝ) = 2 * (⌊M⌋ : ℝ) + 1 := by exact_mod_cast h
  have hf := Int.floor_le M
  rw [Fintype.card_piFinset, Finset.prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
  rw [h']
  linarith only [hf, hB]

/-- The tail of one drift increment at level `l` (Section 15, `e.increments.m`). -/
private theorem measure_increment_gt [IsProbabilityMeasure P] (hd : 0 < d)
    (henv : IsRandomEnvironment a bs) {η α : ℝ} (hη : 0 < η)
    (hscale : ScaleDecomposition P 1 η α a bs) (hα : 1 < α) {D : ℝ} (hD : Real.exp 1 ≤ D)
    (l : ℕ) (z : Fin d → ℤ) :
    P {ω | ENNReal.ofReal (incLevel η α D l) <
        driftCubeNorm z l (increment bs (l + 1) ω)} ≤
      ENNReal.ofReal (Real.exp (-((l : ℝ) + 1) * (Real.log D) ^ 2)) := by
  let X : Ω → ℝ≥0∞ := fun ω => driftCubeNorm z l (increment bs (l + 1) ω)
  set A : ℝ := 2 * (η * (3 : ℝ) ^ (-(α * l))) with hAdef
  have h3 : 0 < (3 : ℝ) ^ (-(α * l)) := Real.rpow_pos_of_pos (by norm_num) _
  have hA : 0 < A := by positivity
  have hX : AEMeasurable X P :=
    (measurable_driftCubeNorm hd (measurable_increment henv.2 (l + 1)) z l).aemeasurable
  have hmom (q : ℝ) (hq : 1 ≤ q) :
      (∫⁻ ω, X ω ^ q ∂P) ^ q⁻¹ ≤ ENNReal.ofReal (q * A) := by
    have h := moment_increment_le_of_add (P := P) (α := α) (η := η) (lam := 1) hd henv hscale
      (by linarith only [hη]) hq z l 1
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h31 : (3 : ℝ) ^ ((1 / 2 - α) * ((1 : ℕ) : ℝ)) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
      rw [Nat.cast_one, mul_one]
      linarith only [hα]
    have h0 : 0 ≤ 2 * q * (η * 1 * (3 : ℝ) ^ (-(α * l))) := by
      have : 0 ≤ q := zero_le_one.trans hq
      positivity
    refine (mul_le_of_le_one_right h0 h31).trans_eq ?_
    rw [hAdef]
    ring
  have hlog : 1 ≤ Real.log D :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hD)).mpr hD
  set t : ℝ := ((l : ℝ) + 1) * (Real.log D) ^ 2 with ht
  have ht1 : 1 ≤ t := by
    have h1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      linarith only [this]
    have h2 : 1 ≤ (Real.log D) ^ 2 := one_le_pow₀ hlog
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have htail := Foundations.tail_of_lintegral_rpow_le hX hA le_rfl hmom t ht1
  have hle : t * (Real.exp 1 * 1 * A) ≤ incLevel η α D l := by
    have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h0 : 0 ≤ t * A := mul_nonneg (zero_le_one.trans ht1) hA.le
    have h := mul_le_mul_of_nonneg_left he h0
    unfold incLevel
    calc
      t * (Real.exp 1 * 1 * A) = t * A * Real.exp 1 := by ring
      _ ≤ t * A * 3 := h
      _ = _ := by rw [ht, hAdef]; ring
  rw [neg_mul, ← ht]
  refine le_trans (measure_mono fun ω hω => ?_) htail
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) hω

/-- The probability that clause (a) fails (Section 15). -/
theorem measure_goodBad_le (hd : 3 ≤ d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
        {p : ConstructionParams d} {kit : Kit d} {run : Run d} {bad : Set Ω},
        IsCoverData p kit P run a bs bad → ScaleDecomposition P 1 p.η p.α a bs → 0 < p.η →
        (∀ n, 1 ≤ n → ∀ z, P {ω | ¬ good p kit run n z (realize a bs ω)} ≤
          ENNReal.ofReal (Real.exp (-((p.S.m n : ℝ) ^ 2)))) →
        ∀ D : ℝ, LargeRadius p.S D →
          P (goodBad p kit run a bs bad D (stageOf p.S (D / 2)) (stageOf p.S D)) ≤
            ENNReal.ofReal (C * Real.exp (-c * (Real.log D) ^ 2)) := by
  obtain ⟨C, c, hC, hc, h⟩ := CoverProb.measure_cover_good_fail (d := d)
  refine ⟨C, c, hC, hc, ?_⟩
  intro Ω _ P _ a bs p kit run bad Dat hscale hη hprob D hD
  classical
  set Nm := stageOf p.S (D / 2) with hNm
  set Np := stageOf p.S D with hNp
  have hD1 : 1 ≤ D := (Real.one_le_exp zero_le_one).trans hD.exp_le
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  let s : Finset (ℕ × (Fin d → ℤ)) := (Finset.Icc (Nm - 8) Np) ×ˢ points d D
  have hcard : (s.card : ℝ) ≤ 10 * (8 * D + 1) ^ d := by
    have h1 : (Finset.Icc (Nm - 8) Np).card ≤ 10 := by
      have := hD.step
      have := hD.mono
      have := hD.nine
      rw [Nat.card_Icc]
      omega
    have h2 : ((points d D).card : ℝ) ≤ (8 * D + 1) ^ d :=
      card_piIcc_le (4 * D) (by linarith only [hD0]) (by linarith only)
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast h1) h2 (Nat.cast_nonneg _) (by norm_num)
  let t : ℕ → Finset (Fin d → ℤ) := fun l => if p.S.m Nm ≤ l then levelIdx d D l else ∅
  have ht (l : ℕ) : ((t l).card : ℝ) ≤ (4 * D) ^ d := by
    dsimp only [t]
    split
    · have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ l := one_le_pow₀ (by norm_num)
      have hdiv : D / 3 ^ l ≤ D := div_le_self hD0.le h3
      exact card_piIcc_le (D / 3 ^ l + 1 / 2) (by positivity)
        (by linarith only [hdiv, hD1])
    · rw [Finset.card_empty, Nat.cast_zero]
      exact pow_nonneg (by linarith only [hD0]) _
  have hmain := h (P := P) D hD.exp_le s t
    (fun i => {ω | ω ∉ bad ∧ ¬ good p kit run i.1 i.2 (realize a bs ω)})
    (fun l k => {ω | ENNReal.ofReal (incLevel p.η p.α D l) <
      driftCubeNorm (levelPoint l k) l (increment bs (l + 1) ω)})
    (fun i => p.S.m i.1) hcard
    (fun i hi => hD.levels i.1 (Finset.mem_Icc.mp (Finset.mem_product.mp hi).1).1)
    (fun i hi => by
      have h1 : 1 ≤ i.1 := by
        have h2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hi).1).1
        have h3 := hD.nine
        omega
      exact le_trans (measure_mono fun ω hω => hω.2) (hprob i.1 h1 i.2))
    ht
    (fun l k _ => measure_increment_gt (by omega) Dat.env hη hscale p.S.one_lt_alpha
      hD.exp_le l (levelPoint l k))
  refine le_trans (measure_mono fun ω hω => ?_) hmain
  rcases hω with ⟨n, hn, z, hz, hω⟩ | ⟨l, hl, k, hk, hω⟩
  · exact Or.inl (mem_iUnion₂.mpr ⟨(n, z), Finset.mem_product.mpr ⟨hn, hz⟩, hω⟩)
  · refine Or.inr (mem_iUnion.mpr ⟨l, mem_iUnion₂.mpr ⟨k, ?_, hω⟩⟩)
    simp only [t, ite_eq_left hl]
    exact hk

end IsotropicDrift.Cover

end
