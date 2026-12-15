/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrMean.TileData
public import IsotropicDrift.Proofs.ContrMean.Step4Matrix
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.ContractionStep.Deviation
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # `p.contraction.step`, Step 4: the deviation of the tile averages (Section 10)

The stopped tile matrix `Ã(V)` is measurable in `F_{m_n}(V^{(H/2+30r_n)})`; the tiles of one
residue class modulo `4` are independent, and Hoeffding's inequality bounds the deviation of each
entry of the class averages. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal

namespace IsotropicDrift.Construction.ContrMean

variable {d : ℕ}

/-- The integer centre of the tile `y + H j`, `H = r_n 3^h`. -/
@[expose] noncomputable def tileSite (p : ConstructionParams d) (n : ℕ) (y j : Fin d → ℤ) :
    Fin d → ℤ :=
  y + ((3 : ℤ) ^ (p.S.m n + contrExp p n)) • j

theorem latticePoint_tileSite (p : ConstructionParams d) (n : ℕ) (y j : Fin d → ℤ) :
    latticePoint (tileSite p n y j) =
      latticePoint y + contrSide p n • latticePoint j := by
  funext i
  simp only [latticePoint, tileSite, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  unfold contrSide ScaleParameters.r
  rw [pow_add]

section

variable {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → PDE.Vec d → PDE.Mat d}
  {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {run : Run d} {n : ℕ}

open scoped Classical in
omit [IsProbabilityMeasure P] in
/-- The matrix `Ã(V)` of the contraction test, as a random matrix measurable in the window of
reach `H/2 + 30 r_n` of `V` (Section 10). -/
theorem exists_tilde_field (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hmeas : ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ hData : (∀ ω : RealSpace d p.Lam, IsCGData (cube x R) (stageCoeff p run n x R ω.val)),
      Measurable[realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube x R))]
        (fun ω : RealSpace d p.Lam => coarseGrainedMatrix (cube x R)
          (stageCoeff p run n x R ω.val) (hData ω)))
    (x : PDE.Vec d) :
    ∃ Z : Ω → Mat2 d,
      (∀ i j, Measurable[fieldSigma a bs (p.S.m n)
        (thicken (contrSide p n / 2 + 30 * p.S.r n) (cube x (contrSide p n)))]
          fun ω => Z ω i j) ∧
      (∀ ω, InRealizationSpace p.Lam (realize a bs ω) →
        (IsStopped p run n (good p kit run n) x (realize a bs ω) →
          Z ω = Construction.bSigma (run.sigma n)) ∧
        (¬ IsStopped p run n (good p kit run n) x (realize a bs ω) →
          IsCoarseGrainedMatrix (cube x (contrSide p n))
            (stageCoeff p run n x (contrSide p n) (realize a bs ω)) (Z ω))) := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  have hData (ω : RealSpace d p.Lam) : IsCGData (cube x (contrSide p n))
      (stageCoeff p run n x (contrSide p n) ω.val) :=
    isCGData_cubeCoeff_of_induction hRun hInd hLam ω.property x _
  have hsub : thicken (15 * p.S.r n) (cube x (contrSide p n)) ⊆
      thicken (contrSide p n / 2 + 30 * p.S.r n) (cube x (contrSide p n)) := by
    rintro u (hu | ⟨v, hv, huv⟩)
    · exact Or.inl hu
    · exact Or.inr ⟨v, hv, huv.trans_le (by linarith only [hr, hH])⟩
  obtain ⟨g, hgm, hg⟩ : ∃ g : RealSpace d p.Lam → Mat2 d,
      (∀ i j, Measurable[realSigmaOn p.Lam (p.S.m n)
        (thicken (contrSide p n / 2 + 30 * p.S.r n) (cube x (contrSide p n)))]
        fun ω => g ω i j) ∧
      ∀ ω : RealSpace d p.Lam, IsCoarseGrainedMatrix (cube x (contrSide p n))
        (stageCoeff p run n x (contrSide p n) ω.val) (g ω) := by
    refine ⟨fun ω => coarseGrainedMatrix (cube x (contrSide p n))
      (stageCoeff p run n x (contrSide p n) ω.val) (hData ω), fun i j => ?_,
      fun ω => (coarseGrainedMatrix_spec (hData ω)).1⟩
    have hm := (hmeas x _ hH hData).mono (realSigmaOn_mono_region hsub) le_rfl
    let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n)
      (thicken (contrSide p n / 2 + 30 * p.S.r n) (cube x (contrSide p n)))
    exact hm.eval_matrix (i := i) (j := j)
  let f (ω : RealSpace d p.Lam) : Mat2 d :=
    if IsStopped p run n (good p kit run n) x ω.val then Construction.bSigma (run.sigma n)
    else g ω
  have hf (i j : Fin d ⊕ Fin d) : Measurable[realSigmaOn p.Lam (p.S.m n)
      (thicken (contrSide p n / 2 + 30 * p.S.r n) (cube x (contrSide p n)))]
      fun ω => f ω i j := by
    have hstop := measurableSet_isStopped_of_induction hRun hInd x
    have hm := hgm i j
    let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n)
      (thicken (contrSide p n / 2 + 30 * p.S.r n) (cube x (contrSide p n)))
    have h : (fun ω => f ω i j) = fun ω =>
        if IsStopped p run n (good p kit run n) x ω.val
          then Construction.bSigma (run.sigma n) i j else g ω i j := by
      funext ω
      exact apply_ite (fun M : Mat2 d => M i j) _ _ _
    rw [h]
    exact Measurable.ite hstop measurable_const hm
  obtain ⟨Z, hZ, hZf⟩ := exists_fieldSigma_matrix (a := a) (bs := bs) hf
  refine ⟨Z, hZ, fun ω hω => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · rw [hZf ω hω]
    exact ite_eq_left hs
  · have e : Z ω = g ⟨_, hω⟩ := (hZf ω hω).trans (ite_eq_right hs)
    rw [e]
    exact hg ⟨_, hω⟩

end

/-- Hoeffding for the average over one cube `Q = y + T□₀` (Section 10): if the entrywise
deviations of `B^{-1/2} Ã(V) B^{-1/2}` from `I` are at most `7ε`, then outside an event of
probability `≤ 4^d (2d)² 2 exp(-N s²/(2(14ε)²))` every entry of the scaled average over the tiling
deviates from its mean by at most `s`. -/
theorem measure_average_deviation_le (p : ConstructionParams d) (n : ℕ) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {lam η α : ℝ}
    (hEnv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs)
    (hgap : (3 : ℝ) ^ p.S.m n < 2 * contrSide p n - 60 * p.S.r n)
    (hsize : 20 ≤ p.S.r (n + 1) / contrSide p n)
    (y : Fin d → ℤ) (Z : (Fin d → ℤ) → Ω → Mat2 d)
    (hZ : ∀ j i k, Measurable[fieldSigma a bs (p.S.m n)
      (thicken (contrSide p n / 2 + 30 * p.S.r n)
        (cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)))]
        fun ω => Z j ω i k)
    {σ ε s N : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) (hN : 0 < N)
    (hcard : N ≤ ((p.S.r (n + 1) / contrSide p n) / 5) ^ d)
    (hb : ∀ j, ∀ᵐ ω ∂P, ∀ k l, |sM σ (Z j ω) k l - (1 : Mat2 d) k l| ≤ 7 * ε) :
    P {ω | ¬ ∀ k l : Fin d ⊕ Fin d,
        |(∑ j ∈ contrTiles p n, (sM σ (Z j ω) k l - ∫ ω', sM σ (Z j ω') k l ∂P)) /
          ((contrTiles p n).card : ℝ)| ≤ s} ≤
      ENNReal.ofReal ((4 : ℝ) ^ d * (2 * d) ^ 2 *
        (2 * Real.exp (-(N * s ^ 2) / (2 * (14 * ε) ^ 2)))) := by
  classical
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  obtain ⟨q0, hq0⟩ : ∃ q0 : ℝ, q0 = 2 * Real.exp (-(N * s ^ 2) / (2 * (14 * ε) ^ 2)) :=
    ⟨_, rfl⟩
  have hq00 : 0 ≤ q0 := by rw [hq0]; positivity
  -- the residue classes
  let cls (c : Fin d → Fin 4) : Finset (Fin d → ℤ) :=
    (contrTiles p n).filter fun j => ∀ i, j i % 4 = ((c i : ℕ) : ℤ)
  let X (k l : Fin d ⊕ Fin d) (j : Fin d → ℤ) (ω : Ω) : ℝ :=
    sM σ (Z j ω) k l - ∫ ω', sM σ (Z j ω') k l ∂P
  have hsMm (k l : Fin d ⊕ Fin d) (j : Fin d → ℤ) :
      Measurable[fieldSigma a bs (p.S.m n)
        (thicken (contrSide p n / 2 + 30 * p.S.r n)
          (cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)))]
        fun ω => sM σ (Z j ω) k l := by
    have h : (fun ω => sM σ (Z j ω) k l) =
        fun ω => bscale σ k * Z j ω k l * bscale σ l := by
      funext ω
      rfl
    rw [h]
    exact ((hZ j k l).const_mul _).mul_const _
  have hamb (k l : Fin d ⊕ Fin d) (j : Fin d → ℤ) : Measurable fun ω => sM σ (Z j ω) k l :=
    (hsMm k l j).mono (Foundations.fieldSigma_le hEnv _ _) le_rfl
  have hint (k l : Fin d ⊕ Fin d) (j : Fin d → ℤ) :
      Integrable (fun ω => sM σ (Z j ω) k l) P := by
    refine Integrable.of_bound (hamb k l j).aestronglyMeasurable (1 + 7 * ε) ?_
    filter_upwards [hb j] with ω h
    have h1 : |(1 : Mat2 d) k l| ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    rw [Real.norm_eq_abs]
    have h2 := abs_sub_abs_le_abs_sub (sM σ (Z j ω) k l) ((1 : Mat2 d) k l)
    linarith only [h k l, h1, h2]
  have hmean (k l : Fin d ⊕ Fin d) (j : Fin d → ℤ) :
      |(∫ ω', sM σ (Z j ω') k l ∂P) - (1 : Mat2 d) k l| ≤ 7 * ε := by
    have h : ∫ ω', (sM σ (Z j ω') k l - (1 : Mat2 d) k l) ∂P =
        (∫ ω', sM σ (Z j ω') k l ∂P) - (1 : Mat2 d) k l := by
      rw [integral_sub (hint k l j) (integrable_const _), integral_const, probReal_univ,
        one_smul]
    rw [← h]
    have hn := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω' => sM σ (Z j ω') k l - (1 : Mat2 d) k l) (C := 7 * ε)
      ((hb j).mono fun ω h => by rw [Real.norm_eq_abs]; exact h k l)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at hn
  have hXb (k l : Fin d ⊕ Fin d) (j : Fin d → ℤ) : ∀ᵐ ω ∂P, |X k l j ω| ≤ 14 * ε := by
    filter_upwards [hb j] with ω h
    have h1 := abs_sub_le (sM σ (Z j ω) k l) ((1 : Mat2 d) k l)
      (∫ ω', sM σ (Z j ω') k l ∂P)
    rw [abs_sub_comm ((1 : Mat2 d) k l)] at h1
    change |sM σ (Z j ω) k l - _| ≤ 14 * ε
    linarith only [h1, h k l, hmean k l j]
  have hXc (k l : Fin d ⊕ Fin d) (j : Fin d → ℤ) : (∫ ω, X k l j ω ∂P) = 0 := by
    change (∫ ω, (sM σ (Z j ω) k l - ∫ ω', sM σ (Z j ω') k l ∂P) ∂P) = 0
    rw [integral_sub (hint k l j) (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  -- each class and each entry
  have hclass (c : Fin d → Fin 4) (k l : Fin d ⊕ Fin d) :
      P {ω | s < |(∑ j ∈ cls c, X k l j ω) / ((cls c).card : ℝ)|} ≤ ENNReal.ofReal q0 := by
    have hc := contr_residue_class_card_ge p n hsize c
    have hNc : N ≤ ((cls c).card : ℝ) := hcard.trans hc
    have hne : (cls c).Nonempty := by
      have h : (0 : ℝ) < (cls c).card := hN.trans_le hNc
      exact Finset.card_pos.mp (Nat.cast_pos.mp h)
    have : Nonempty (cls c) := hne.coe_sort
    have hind : iIndepFun (fun (j : cls c) => X k l j.1) P := by
      refine iIndepFun_contr_residue_class hscale (p.S.m n) hH hr hgap (latticePoint y)
        (fun j : cls c => j.1) Subtype.val_injective (fun i j m => ?_) _ (fun j => ?_)
      · rw [(Finset.mem_filter.mp i.2).2 m, (Finset.mem_filter.mp j.2).2 m]
      · exact (hsMm k l j.1).sub_const _
    have h := contr_class_entry_tail P (fun (j : cls c) => X k l j.1) hε hs (N := N)
      (by rwa [Fintype.card_coe]) hind
      (fun j => ((hamb k l j.1).sub_const _).aemeasurable) (fun j => hXb k l j.1)
      (fun j => hXc k l j.1)
    rw [← hq0] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    ext ω
    simp only [mem_ofPred_eq, Fintype.card_coe]
    rw [Finset.sum_coe_sort (cls c) fun j => X k l j ω]
  have hsub : {ω | ¬ ∀ k l : Fin d ⊕ Fin d,
        |(∑ j ∈ contrTiles p n, X k l j ω) / ((contrTiles p n).card : ℝ)| ≤ s} ⊆
      ⋃ t : (Fin d → Fin 4) × (Fin d ⊕ Fin d) × (Fin d ⊕ Fin d),
        {ω | s < |(∑ j ∈ cls t.1, X t.2.1 t.2.2 j ω) / ((cls t.1).card : ℝ)|} := by
    intro ω hω
    by_contra hn
    apply hω
    intro k l
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hn
    have hpart : ∑ c : Fin d → Fin 4, ∑ j ∈ cls c, X k l j ω =
        ∑ j ∈ contrTiles p n, X k l j ω ∧
        ∑ c : Fin d → Fin 4, (cls c).card = (contrTiles p n).card := by
      let g (j : Fin d → ℤ) : Fin d → Fin 4 := fun i =>
        ⟨(j i % 4).toNat, by omega⟩
      have hg (c : Fin d → Fin 4) : cls c = (contrTiles p n).filter fun j => g j = c := by
        refine Finset.filter_congr fun j _ => ?_
        rw [funext_iff]
        refine forall_congr' fun i => ?_
        simp only [g, Fin.ext_iff]
        omega
      refine ⟨?_, ?_⟩
      · simp only [hg]
        exact Finset.sum_fiberwise (contrTiles p n) g fun j => X k l j ω
      · simp only [hg]
        exact (Finset.card_eq_sum_card_fiberwise (f := g) (s := contrTiles p n)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hbound (c : Fin d → Fin 4) :
        |∑ j ∈ cls c, X k l j ω| ≤ s * ((cls c).card : ℝ) := by
      rcases (cls c).eq_empty_or_nonempty with h | h
      · rw [h, Finset.sum_empty, abs_zero, Finset.card_empty, Nat.cast_zero, mul_zero]
      · have hc : (0 : ℝ) < (cls c).card := Nat.cast_pos.mpr h.card_pos
        have h2 := hn (c, k, l)
        rwa [abs_div, abs_of_pos hc, div_le_iff₀ hc] at h2
    have htot : |∑ j ∈ contrTiles p n, X k l j ω| ≤ s * ((contrTiles p n).card : ℝ) := by
      rw [← hpart.1, ← hpart.2, Nat.cast_sum, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => hbound c)
    rw [abs_div, Nat.abs_cast]
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) hs htot
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le P _).trans ?_)
  refine (Finset.sum_le_sum fun t _ => hclass t.1 t.2.1 t.2.2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hq0,
    ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← ENNReal.ofReal_natCast]
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum]
  push_cast
  ring

end IsotropicDrift.Construction.ContrMean

end
