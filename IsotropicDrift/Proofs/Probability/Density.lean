/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Probability.Realizations
import IsotropicDrift.Foundations.CoarseGrainedMeas.Reconstruction
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Prod

/-! # Local density excursions (Section 14) -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.PoincareForms
variable {d : ℕ}

private theorem lt_inv_iff_of_pos {t v : ℝ} (ht : 0 < t) :
    t < v⁻¹ ↔ 0 < v ∧ v < t⁻¹ := by
  constructor
  · intro h
    have hv := inv_pos.mp (ht.trans h)
    exact ⟨hv, (lt_inv_comm₀ ht hv).mp h⟩
  · exact fun ⟨hv, h⟩ => (lt_inv_comm₀ ht hv).mpr h

private theorem isOpen_excursion {ρ : PDE.Vec d → ℝ} (hρ : Continuous ρ) {t : ℝ} (ht : 0 < t) :
    IsOpen {x | t < max (ρ x) (ρ x)⁻¹} := by
  simp only [lt_max_iff, lt_inv_iff_of_pos ht]
  exact (isOpen_lt continuous_const hρ).union
    ((isOpen_lt continuous_const hρ).inter (isOpen_lt hρ continuous_const))

private theorem measurableSet_excursion {Ω : Type*} [MeasurableSpace Ω]
    {U : Set (PDE.Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (ρ : Ω → PDE.Vec d → ℝ) (hcont : ∀ ω, Continuous (ρ ω))
    {t : ℝ} (ht : 0 < t)
    (hdata : Measurable fun ω (E : BoundedBorel U) => ∫ x in E.val, ρ ω x) :
    MeasurableSet {ω | ∃ x ∈ U, t < max (ρ ω x) (ρ ω x)⁻¹} := by
  let f (ω : Ω) (x : PDE.Vec d) :=
    Foundations.recoverScalar hU.measurableSet (fun E => ∫ y in E.val, ρ ω y) x
  have hf : Measurable fun s : Ω × PDE.Vec d => f s.1 s.2 :=
    (Foundations.measurable_recoverScalar hU.measurableSet).comp
      ((hdata.comp measurable_fst).prodMk measurable_snd)
  let A : Set (Ω × PDE.Vec d) := {s | t < max (f s.1 s.2) (f s.1 s.2)⁻¹}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (hf.max hf.inv)
  let μ := (volume : Measure (PDE.Vec d)).restrict U
  have hF : Measurable fun ω => μ (Prod.mk ω ⁻¹' A) := measurable_measure_prodMk_left hA
  have hEq ω : (∃ x ∈ U, t < max (ρ ω x) (ρ ω x)⁻¹) ↔ 0 < μ (Prod.mk ω ⁻¹' A) := by
    let B : Set (PDE.Vec d) := {x | t < max (ρ ω x) (ρ ω x)⁻¹}
    have hB := isOpen_excursion (hcont ω) ht
    have hInt : IntegrableOn (ρ ω) U :=
      ((hcont ω).continuousOn.integrableOn_compact hUb.isCompact_closure).mono_set subset_closure
    have hrec : f ω =ᵐ[μ] ρ ω := Foundations.recoverScalar_integrals_ae hU hInt
    have hAe : Prod.mk ω ⁻¹' A =ᵐ[μ] B := by
      filter_upwards [hrec] with x hx
      change (t < max (f ω x) (f ω x)⁻¹) = (t < max (ρ ω x) (ρ ω x)⁻¹)
      rw [hx]
    rw [measure_congr hAe, Measure.restrict_apply hB.measurableSet, (hB.inter hU).measure_pos_iff _]
    exact ⟨fun ⟨x, hx, hb⟩ => ⟨x, hb, hx⟩, fun ⟨x, hb, hx⟩ => ⟨x, hx, hb⟩⟩
  rw [show {ω | ∃ x ∈ U, t < max (ρ ω x) (ρ ω x)⁻¹} = {ω | 0 < μ (Prod.mk ω ⁻¹' A)}
    from Set.ext hEq]
  exact measurableSet_lt measurable_const hF

private theorem measurableSet_excursion_of_local {p : ConstructionParams d} {run : Run d}
    {h : ℕ} (hLocal : IsLocalState p.Lam (p.S.m h) (12 * p.S.r h) (run.state h))
    (hcont : ∀ ω, Continuous (run.state h ω).fields.rho)
    {U : Set (PDE.Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) {t : ℝ} (ht : 0 < t) :
    MeasurableSet[realSigmaOn p.Lam (p.S.m h) (thicken (12 * p.S.r h) U)]
      {ω : RealSpace d p.Lam | ∃ x ∈ U, t <
        max ((run.state h ω.1).fields.rho x) ((run.state h ω.1).fields.rho x)⁻¹} := by
  let inst : MeasurableSpace (RealSpace d p.Lam) :=
    realSigmaOn p.Lam (p.S.m h) (thicken (12 * p.S.r h) U)
  refine measurableSet_excursion hU hUb (fun (ω : RealSpace d p.Lam) => (run.state h ω.1).fields.rho)
    (fun ω => hcont ω.1) ht (measurable_pi_iff.mpr fun E => ?_)
  exact (measurable_pi_apply none).comp
    ((measurable_pi_apply E).comp (hLocal U hU hUb).1)

private theorem thicken_cube_subset {m : ℕ} {Lam : ℝ} {c : PDE.Vec d} {r : ℝ} (hr : 0 < r) :
    realSigmaOn Lam m (thicken (12 * r) (cube c (2 * r))) ≤
      realSigmaOn Lam m (cube c (60 * r)) := by
  apply MeasurableSpace.comap_mono
  apply Foundations.fieldSigma_mono_set (fun (ω : Realization d) => ω.a) (fun k ω => ω.b k) m
  rw [cube_eq_metric_ball _ (by positivity : 0 < 2 * r),
    cube_eq_metric_ball _ (by positivity : 0 < 60 * r)]
  intro x hx
  rw [Metric.mem_ball]
  rcases hx with hx | ⟨y, hy, hxy⟩
  · rw [Metric.mem_ball] at hx
    linarith only [hx, hr]
  · rw [Metric.mem_ball] at hy
    linarith only [hy, hxy, dist_triangle x y c, hr]

/-- The window in part (i) of the separated-failures lemma. -/
theorem measurableSet_failure_of_local {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {h : ℕ} (hLocal : IsLocalState p.Lam (p.S.m h) (12 * p.S.r h) (run.state h))
    (hcont : ∀ ω, Continuous (run.state h ω).fields.rho)
    (hGood : IsLocalEvents p.Lam (p.S.m h) (30 * p.S.r h) (good p kit run h)) (w : Fin d → ℤ) :
    MeasurableSet[realSigmaOn p.Lam (p.S.m h) (cube (latticePoint w) (60 * p.S.r h))]
      {ω : RealSpace d p.Lam | failure p run h (good p kit run h) w ω.1} := by
  have hr : 0 < p.S.r h := by unfold ScaleParameters.r; positivity
  have hg := hGood w
  rw [show 2 * (30 * p.S.r h) = 60 * p.S.r h by ring] at hg
  have he := measurableSet_excursion_of_local hLocal hcont
    (isOpen_cube (latticePoint w) (2 * p.S.r h))
    (by rw [cube_eq_metric_ball _ (by positivity)]; exact Metric.isBounded_ball)
    (Real.rpow_pos_of_pos hr (p.K.delta1 p.α))
  exact hg.compl.union (thicken_cube_subset hr _ he)

private theorem unit_excursion_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : Ω → PDE.Vec d → ℝ} {t : ℝ} (ht : 0 < t) {q : ℕ} (y : Fin d → ℤ)
    (hM : densityMomentAt P ρ q y ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ q))
    (hE : NullMeasurableSet {ω | ∃ x ∈ cube (latticePoint y) 1, t < max (ρ ω x) (ρ ω x)⁻¹} P) :
    P {ω | ∃ x ∈ cube (latticePoint y) 1, t < max (ρ ω x) (ρ ω x)⁻¹} ≤
      ENNReal.ofReal (4 * (2 : ℝ) ^ q / t ^ q) := by
  let E := {ω | ∃ x ∈ cube (latticePoint y) 1, t < max (ρ ω x) (ρ ω x)⁻¹}
  let T := ENNReal.ofReal (t ^ q)
  have hT : T ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos ht _)).ne'
  have hMark : T * P E ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ q) := by
    rw [← lintegral_indicator_const₀ hE]
    refine (lintegral_mono fun ω => ?_).trans hM
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw]
      obtain ⟨x, hx, h⟩ := hw
      rcases lt_max_iff.mp h with h | h
      · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le h.le q)).trans
          ((le_iSup_of_le x (le_iSup (fun _ : x ∈ cube (latticePoint y) 1 =>
            ENNReal.ofReal (ρ ω x ^ q)) hx)).trans le_self_add)
      · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le h.le q)).trans
          ((le_iSup_of_le x (le_iSup (fun _ : x ∈ cube (latticePoint y) 1 =>
            ENNReal.ofReal ((ρ ω x)⁻¹ ^ q)) hx)).trans le_add_self)
    · rw [indicator_of_notMem hw]
      exact bot_le
  rw [ENNReal.ofReal_div_of_pos (pow_pos ht _), ENNReal.le_div_iff_mul_le (Or.inl hT)
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hMark

private theorem near_lattice_cover (w : Fin d → ℤ) {R : ℕ} (hR : 0 < R) :
    ∃ B : Finset (Fin d → ℤ), B.card ≤ (3 * R) ^ d ∧
      cube (latticePoint w) (2 * (R : ℝ)) ⊆ ⋃ y ∈ B, closure (cube (latticePoint y) 1) := by
  classical
  let B := Fintype.piFinset fun i : Fin d => Finset.Icc (w i - R) (w i + R)
  refine ⟨B, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _ : Fin d, 3 * R := by
        apply Finset.prod_le_prod
        intro i _
        rw [Int.card_Icc]
        omega
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    let y : Fin d → ℤ := fun i => round (x i)
    have hNear (i : Fin d) : |x i - (y i : ℝ)| ≤ 1 / 2 := abs_sub_round (x i)
    refine mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      have hi := hx i (mem_univ i)
      change (w i : ℝ) - 2 * R / 2 < x i ∧ x i < (w i : ℝ) + 2 * R / 2 at hi
      have h := abs_le.mp (hNear i)
      apply Finset.mem_Icc.mpr
      have hlo : (w i : ℝ) - (R : ℝ) - 1 < y i := by linarith only [hi.1, h.2]
      have hhi : (y i : ℝ) < (w i : ℝ) + (R : ℝ) + 1 := by linarith only [hi.2, h.1]
      have hlow : w i - (R : ℤ) - 1 < y i := by exact_mod_cast hlo
      have hhigh : y i < w i + (R : ℤ) + 1 := by exact_mod_cast hhi
      omega
    · rw [Foundations.ConstitutiveCore.closure_cube_eq_pi _ one_pos]
      intro i _
      have h := abs_le.mp (hNear i)
      change (y i : ℝ) - 1 / 2 ≤ x i ∧ x i ≤ (y i : ℝ) + 1 / 2
      constructor <;> linarith only [h.1, h.2]

/-- The one-site bound in part (i), with the unit-cube cover counted explicitly. -/
theorem measure_failure_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {p : ConstructionParams d} {kit : Kit d} {run : Run d} {h : ℕ}
    (henv : IsRandomEnvironment a bs)
    (hX : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    (hLocal : IsLocalState p.Lam (p.S.m h) (12 * p.S.r h) (run.state h))
    (hcont : ∀ ω, Continuous (run.state h ω).fields.rho)
    (hGood : ∀ z, P {ω | ¬ good p kit run h z (realize a bs ω)} ≤
      ENNReal.ofReal (Real.exp (-((p.S.m h : ℝ) ^ 2))))
    (hMoment : ∀ z, densityMomentAt P (fun ω => (run.state h (realize a bs ω)).fields.rho)
      (p.K.upsilon p.α) z ≤ ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α)) (w : Fin d → ℤ) :
    P {ω | failure p run h (good p kit run h) w (realize a bs ω)} ≤
      ENNReal.ofReal (failureBound (4 * (3 : ℝ) ^ d) p h) := by
  classical
  let R : ℕ := 3 ^ p.S.m h
  let r := p.S.r h
  let δ := p.K.delta1 p.α
  let q := p.K.upsilon p.α
  let ρ := fun ω => (run.state h (realize a bs ω)).fields.rho
  have hR : 0 < R := by dsimp [R]; positivity
  have hcast : (R : ℝ) = r := by simp only [R, r, ScaleParameters.r, Nat.cast_pow, Nat.cast_ofNat]
  have hr : 0 < r := hcast ▸ Nat.cast_pos.mpr hR
  let t := r ^ δ
  have ht : 0 < t := Real.rpow_pos_of_pos hr _
  let E := fun y : Fin d → ℤ => {ω | ∃ x ∈ cube (latticePoint y) 1, t < max (ρ ω x) (ρ ω x)⁻¹}
  have htail (y : Fin d → ℤ) : P (E y) ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ q / t ^ q) := by
    apply unit_excursion_tail ht y (hMoment y)
    let U := cube (latticePoint y) 1
    have hm := measurableSet_excursion_of_local hLocal hcont (isOpen_cube (latticePoint y) 1)
      (by rw [cube_eq_metric_ball _ one_pos]; exact Metric.isBounded_ball) ht
    obtain ⟨B, hB, he⟩ := exists_fieldSigma_event (p.S.m h) (thicken (12 * r) U) hX
      (E := {ω | ∃ x ∈ U, t < max ((run.state h ω).fields.rho x)
        ((run.state h ω).fields.rho x)⁻¹}) hm
    exact ⟨B, Foundations.fieldSigma_le henv _ _ _ hB, he⟩
  obtain ⟨B, hB, hcover⟩ := near_lattice_cover w hR
  rw [hcast] at hcover
  have hsub : {ω | failure p run h (good p kit run h) w (realize a bs ω)} ⊆
      {ω | ¬ good p kit run h w (realize a bs ω)} ∪ ⋃ y ∈ B, E y := by
    intro ω hω
    rcases hω with hg | ⟨x, hx, he⟩
    · exact Or.inl hg
    · obtain ⟨y, hy, hc⟩ := mem_iUnion₂.mp (hcover hx)
      have hopen := isOpen_excursion (hcont (realize a bs ω)) ht
      obtain ⟨v, hv, hV⟩ := mem_closure_iff.mp hc _ hopen he
      exact Or.inr (mem_iUnion₂.mpr ⟨y, hy, v, hV, hv⟩)
  calc
    _ ≤ P {ω | ¬ good p kit run h w (realize a bs ω)} + ∑ y ∈ B, P (E y) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add_right (measure_biUnion_finset_le B E) _))
    _ ≤ ENNReal.ofReal (Real.exp (-((p.S.m h : ℝ) ^ 2))) +
        ∑ _ ∈ B, ENNReal.ofReal (4 * (2 : ℝ) ^ q / t ^ q) :=
      add_le_add (hGood w) (Finset.sum_le_sum fun y _ => htail y)
    _ ≤ _ := by
      have hterm : 0 ≤ 4 * (2 : ℝ) ^ q / t ^ q := by positivity
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hterm),
        ← ENNReal.ofReal_add (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ => hterm),
        Finset.sum_const, nsmul_eq_mul, failureBound]
      apply ENNReal.ofReal_le_ofReal
      apply add_le_add_right
      have hcard : (B.card : ℝ) ≤ (3 * r) ^ d := by
        rw [← hcast]
        exact_mod_cast hB
      refine (mul_le_mul_of_nonneg_right hcard hterm).trans_eq ?_
      dsimp only [t, q, δ]
      rw [mul_pow, ← Real.rpow_mul_natCast hr.le, div_eq_mul_inv,
        ← Real.rpow_neg hr.le, ← Real.rpow_natCast r d]
      ring_nf
      rw [← Real.rpow_add hr, add_comm (d : ℝ), show r = p.S.r h from rfl]

end IsotropicDrift.Construction
