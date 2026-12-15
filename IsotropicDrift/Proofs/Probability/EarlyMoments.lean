/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import Mathlib.MeasureTheory.Measure.OpenPos
import PDEFoundation.Ambient.Basis

/-! # Density moments before admission (Section 14) -/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem removedSet_empty_labels (p : ConstructionParams d) (n : ℕ) :
    removedSet p n ∅ = ∅ := by
  have hr (m N : ℕ) : rebuildPhase m N (∅ : Set (LBall d)) ∅ = ∅ := by
    have hs (k : ℕ) : rebuildSteps m N (∅ : Set (LBall d)) ∅ k = ∅ := by
      induction k with
      | zero => rfl
      | succ k ih =>
          simp only [rebuildSteps, ih, Set.mem_empty_iff_false, false_and, exists_false,
            Set.ofPred_false, Set.union_empty]
    exact hs N
  have hdil (m : ℕ) : dilateTop m (∅ : Set (LBall d)) = ∅ := by
    simp only [dilateTop, Set.mem_empty_iff_false, false_and, Set.ofPred_false, Set.image_empty]
  have htop (m : ℕ) (u : ℝ) : newTop m (∅ : Set (Label d)) u = ∅ := by
    simp only [newTop, Set.mem_empty_iff_false, false_and, Set.ofPred_false, Set.image_empty]
  have hrem : removedBalls (∅ : Set (Label d)) n = ∅ := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [removedBalls, ih, enlargementPhases]
        simp only [hdil, hr, htop]
        rfl
  rw [removedSet, hrem, ballsUnion]
  simp only [Set.mem_empty_iff_false, Set.iUnion_false, Set.iUnion_empty]

private theorem density_close_off_removed {r c : ℝ} {F : FieldPair d} {U : Set (Vec d)}
    (hd : 0 < d) (hU : IsOpen U) (hcont : Continuous F.rho) (hr : r ≤ c)
    (h : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (F.h x) ξ) ≤ (r - |F.rho x - 1|) * vecEuclideanNorm ξ) :
    ∀ x ∈ U, |F.rho x - 1| ≤ c := by
  let e : Vec d := basisVec ⟨0, hd⟩
  have he : vecEuclideanNorm e = 1 := vecEuclideanNorm_basisVec _
  have hb : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U → |F.rho x - 1| ≤ c := by
    filter_upwards [h] with x hx hxU
    have h := hx hxU e
    rw [he, mul_one] at h
    linarith only [h, hr, vecEuclideanNorm_nonneg (matVecMul (F.h x) e)]
  have hBad : IsOpen (U ∩ {x | c < |F.rho x - 1|}) := hU.inter
    (isOpen_lt continuous_const ((hcont.sub continuous_const).abs))
  have hz : (volume : Measure (Vec d)) (U ∩ {x | c < |F.rho x - 1|}) = 0 := by
    change (volume : Measure (Vec d)) {x | x ∈ U ∧ c < |F.rho x - 1|} = 0
    simpa only [ae_iff, not_imp, not_le] using hb
  intro x hx
  by_contra! hlt
  have he := hBad.eq_empty_of_measure_zero hz
  exact notMem_empty x (he ▸ (show x ∈ U ∩ {x | c < |F.rho x - 1|} from ⟨hx, hlt⟩))

/-- Before output nine the hierarchy is empty. The exterior bound then controls the density
and its reciprocal everywhere. -/
theorem early_density_bounds {p : ConstructionParams d} {run : Run d} {n : ℕ}
    (hd : 0 < d) (hn : n ≤ 8) (hEff : p.K.cEff ≤ 1) {ω : Realization d}
    (hH : IsAdmissibleHierarchy p.S n (run.state n ω).labels)
    (hcont : Continuous (run.state n ω).fields.rho)
    (h3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n (run.state n ω).labels →
      ∀ ξ : Vec d, vecEuclideanNorm (matVecMul ((run.state n ω).fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) -
          |(run.state n ω).fields.rho x - 1|) * vecEuclideanNorm ξ) :
    ∀ x, (1 / 2 : ℝ) ≤ (run.state n ω).fields.rho x ∧ (run.state n ω).fields.rho x ≤ 2 := by
  have hL : (run.state n ω).labels = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro β hβ
    have hb := (hH.1.1 β hβ).2
    omega
  rw [hL, removedSet_empty_labels] at h3
  have hcoef : p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) ≤ 1 / 2 := by
    refine le_trans (mul_le_of_le_one_right (div_nonneg p.K.cEff_pos.le (by norm_num)) ?_) ?_
    · linarith only [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((n : ℝ) + 1))]
    · linarith only [hEff]
  intro x
  have h := density_close_off_removed hd (U := univ) isOpen_univ hcont hcoef
    (h3.mono fun y hy _ => hy (notMem_empty y)) x (mem_univ x)
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- A pointwise bound on a positive density and its reciprocal bounds both terms of the
observation-cube moment, also when the bound is only almost sure. -/
theorem densityMomentAt_le_of_ae_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : Ω → Vec d → ℝ} (z : Fin d → ℤ) (q : ℕ) (G : Ω → ℝ) (hG : ∀ᵐ ω ∂P, 0 ≤ G ω)
    (h : ∀ᵐ ω ∂P, ∀ x ∈ cube (latticePoint z) 1, ρ ω x ≤ G ω ∧ (ρ ω x)⁻¹ ≤ G ω)
    (hρ : ∀ᵐ ω ∂P, ∀ x ∈ cube (latticePoint z) 1, 0 ≤ ρ ω x) :
    densityMomentAt P ρ q z ≤ ∫⁻ ω, ENNReal.ofReal (2 * G ω ^ q) ∂P := by
  unfold densityMomentAt
  apply lintegral_mono_ae
  filter_upwards [h, hρ, hG] with ω hb hp hGω
  have h₁ : (⨆ x ∈ cube (latticePoint z) 1, ENNReal.ofReal (ρ ω x ^ q)) ≤
      ENNReal.ofReal (G ω ^ q) :=
    iSup_le fun x => iSup_le fun hx => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hp x hx) (hb x hx).1 _)
  have h₂ : (⨆ x ∈ cube (latticePoint z) 1, ENNReal.ofReal ((ρ ω x)⁻¹ ^ q)) ≤
      ENNReal.ofReal (G ω ^ q) :=
    iSup_le fun x => iSup_le fun hx => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (inv_nonneg.mpr (hp x hx)) (hb x hx).2 _)
  rw [two_mul, ENNReal.ofReal_add (pow_nonneg hGω _) (pow_nonneg hGω _)]
  exact add_le_add h₁ h₂

/-- (H6) through output eight, using the (H2)–(H3) clauses at that output. -/
theorem early_densityMomentAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ConstructionParams d} {kit : Kit d} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hd : 0 < d) (hn : n ≤ 8) (hEff : p.K.cEff ≤ 1)
    (hX : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (X ω)) (hr : IsRunUpTo p kit P X run n)
    (hH : ∀ ω, InRealizationSpace p.Lam ω → IsAdmissibleHierarchy p.S n (run.state n ω).labels)
    (h3 : ∀ ω, InRealizationSpace p.Lam ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n (run.state n ω).labels →
        ∀ ξ : Vec d, vecEuclideanNorm (matVecMul ((run.state n ω).fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) -
            |(run.state n ω).fields.rho x - 1|) * vecEuclideanNorm ξ)
    (z : Fin d → ℤ) :
    densityMomentAt P (fun ω => (run.state n (X ω)).fields.rho) (p.K.upsilon p.α) z ≤
      ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α) := by
  have hb : ∀ᵐ ω ∂P, ∀ x, (1 / 2 : ℝ) ≤ (run.state n (X ω)).fields.rho x ∧
      (run.state n (X ω)).fields.rho x ≤ 2 :=
    hX.mono fun ω hω => early_density_bounds hd hn hEff (hH _ hω)
      (hr.state_representative n le_rfl _).1 (h3 _ hω)
  refine (densityMomentAt_le_of_ae_bound z _ (fun _ => 2)
    (Eventually.of_forall fun _ => by norm_num) (hb.mono fun ω hω x _ => ?_)
    (hb.mono fun ω hω x _ => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hω x).1)).trans ?_
  · refine ⟨(hω x).2, ?_⟩
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (hω x).1).trans_eq (by norm_num)
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end IsotropicDrift.Construction
