/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStep7.Exterior
public import IsotropicDrift.Proofs.UpdateStep7.Minkowski
public import IsotropicDrift.Proofs.UpdateStep7.Holes
public import IsotropicDrift.Proofs.UpdateStep7.Thresholds
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.Params.Exponents

/-!
# `p.update`, Step 7: the exterior display (Section 11)

`T ‖1_{E'} e'_{n+1}‖_{L̲^{2d}(W)} ≤ 12 ε_n L^{-1.7} + 12 Λ_n M ε_n L^{-1/4} + C Λ_n² η L r^{1-α+5δ₁}`
from the pointwise decomposition of `e'_{n+1}` on `E'` (`e.upd.final`, `e.upd.lin`, the bounds on
the multipliers `𝔥`, `χ_lin`, `ρ_n` and the cost of the sum of the corrections `𝓔`, Section 11),
the bound on `f_{n_sub}` (Step 6 iterated), the bound on `f_0` and the increment event.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.UpdateStep7

open IsotropicDrift.Construction UpdateRecords

variable {d : ℕ}

/-- The real-number bookkeeping of the exterior display. -/
theorem display_real {N r δ α ε Λ M η cD Cs Lm Lq : ℝ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hδ : 0 ≤ δ)
    (hΛ : 1 ≤ Λ) (hM : 0 ≤ M) (hη : 0 ≤ η) (hcD : 0 ≤ cD) (hCs : 0 ≤ Cs) (hε : 0 ≤ ε)
    (hLm : 0 ≤ Lm) (hLq : 0 ≤ Lq) :
    2 * (2 * ε * Lm) + (Λ * M / 2) * (3 * ε * Lq) +
        8 * ((N + 1) * r * (cD * η * r ^ (-α + 2 * δ))) +
        Cs * Λ ^ 2 * r ^ (3 * δ) * (((N + 4 : ℝ) + 1) * r * (cD * η * r ^ (-α + 2 * δ))) ≤
      12 * ε * Lm + 12 * Λ * M * ε * Lq + ((16 + 6 * Cs) * cD) * Λ ^ 2 * η * N *
        r ^ (1 - α + 5 * δ) := by
  have hr0 : 0 < r := by linarith only [hr]
  have hB2 : r * r ^ (-α + 2 * δ) = r ^ (1 - α + 2 * δ) := by
    calc r * r ^ (-α + 2 * δ) = r ^ (1 : ℝ) * r ^ (-α + 2 * δ) := by rw [Real.rpow_one]
      _ = r ^ (1 + (-α + 2 * δ)) := (Real.rpow_add hr0 _ _).symm
      _ = r ^ (1 - α + 2 * δ) := by congr 1; ring
  have hB5 : r ^ (3 * δ) * r ^ (1 - α + 2 * δ) = r ^ (1 - α + 5 * δ) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  have hB25 : r ^ (1 - α + 2 * δ) ≤ r ^ (1 - α + 5 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hδ])
  set X := r ^ (-α + 2 * δ) with hX
  set B2 := r ^ (1 - α + 2 * δ) with hB2d
  set B5 := r ^ (1 - α + 5 * δ) with hB5d
  set a3 := r ^ (3 * δ) with ha3
  have hB20 : 0 ≤ B2 := Real.rpow_nonneg hr0.le _
  have hB50 : 0 ≤ B5 := Real.rpow_nonneg hr0.le _
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have e3 : 8 * ((N + 1) * r * (cD * η * X)) = 8 * (N + 1) * cD * η * B2 := by
    rw [← hB2]; ring
  have e4 : Cs * Λ ^ 2 * a3 * (((N + 4 : ℝ) + 1) * r * (cD * η * X)) =
      Cs * Λ ^ 2 * (N + 5) * cD * η * B5 := by
    rw [← hB5, ← hB2]; ring
  have i3 : 8 * (N + 1) * cD * η * B2 ≤ 16 * N * cD * η * Λ ^ 2 * B5 := by
    have h1 : B2 ≤ Λ ^ 2 * B5 := hB25.trans (le_mul_of_one_le_left hB50 hΛ2)
    calc 8 * (N + 1) * cD * η * B2 ≤ 8 * (2 * N) * cD * η * B2 := by
          gcongr; linarith only [hN]
      _ = 16 * N * cD * η * B2 := by ring
      _ ≤ 16 * N * cD * η * (Λ ^ 2 * B5) := by gcongr
      _ = _ := by ring
  have i4 : Cs * Λ ^ 2 * (N + 5) * cD * η * B5 ≤ 6 * Cs * N * cD * η * Λ ^ 2 * B5 := by
    calc Cs * Λ ^ 2 * (N + 5) * cD * η * B5 ≤ Cs * Λ ^ 2 * (6 * N) * cD * η * B5 := by
          gcongr; linarith only [hN]
      _ = _ := by ring
  have h1 : 0 ≤ ε * Lm := mul_nonneg hε hLm
  have h2 : 0 ≤ Λ * M * ε * Lq := by
    have : 0 ≤ Λ := by linarith only [hΛ]
    positivity
  have f1 : 2 * (2 * ε * Lm) ≤ 12 * ε * Lm := by nlinarith only [h1]
  have f2 : (Λ * M / 2) * (3 * ε * Lq) ≤ 12 * Λ * M * ε * Lq := by nlinarith only [h2]
  have f3 : ((16 + 6 * Cs) * cD) * Λ ^ 2 * η * N * B5 =
      16 * N * cD * η * Λ ^ 2 * B5 + 6 * Cs * N * cD * η * Λ ^ 2 * B5 := by ring
  linarith only [e3, e4, i3, i4, f1, f2, f3]

/-- **The exterior display** (Section 11) from the decomposition `hS` of `e'_{n+1}` on `E'`. -/
theorem step7_display {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ} (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hF : Facts p) (hRun : IsRunUpTo p kit P X run n)
    (hInd : InductionHypothesis p kit P X run n) (hη0 : 0 < p.η)
    (hR1 : 20 * (nSub d : ℝ) ≤ (3 : ℝ) ^ ((p.S.m (n + 1) - p.S.m n) / nSub d))
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω)
    (hupd : updateStepRel p kit (good p kit run) run n ω) {z : Fin d → ℤ}
    (hG : good p kit run (n + 1) z ω)
    (h6 : ∀ ν < nSub d,
      (∀ y : PDE.Vec d, cube y (substepScale p n ν) ⊆
          cube (latticePoint z) (step7IncomingSide p n ν) →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (run.subResid n ω ν) ≤
          ENNReal.ofReal (substepD p n ν)) →
        ∀ y : PDE.Vec d, cube y (substepScale p n (ν + 1)) ⊆
            cube (latticePoint z) (workSide p n ν) →
          ENNReal.ofReal (substepScale p n (ν + 1)) *
              vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n (ν + 1)))
                (run.subResid n ω (ν + 1)) ≤
            ENNReal.ofReal (substepD p n (ν + 1)))
    (S : Vec d → ℝ)
    (hSa : ∀ᵐ y ∂(volume : Measure (Vec d)), 0 ≤ S y ∧
      (y ∉ (RepairCtx.ofRun p (good p kit run) run ω).mask n ∪ holeUnion p (run.state n ω) →
        vecEuclideanNorm (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho
            (run.upd n ω).drho (run.upd n ω).dh y) ≤
          2 * vecEuclideanNorm (run.subResid n ω (nSub d) y) +
            (p.E.cDepth ^ (n + 1) * Mraw p.S n / 2) * vecEuclideanNorm (run.subResid n ω 0 y) +
            8 * vecEuclideanNorm (deltaB p n ω y) + S y))
    (hSb : ∀ x : Vec d, cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) →
      ENNReal.ofReal (p.S.r (n + 1)) * avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1))) S ≤
        ENNReal.ofReal (Cs * (p.E.cDepth ^ (n + 1)) ^ 2 * p.S.r n ^ (3 * p.K.delta1 p.α)) *
          (ENNReal.ofReal (p.S.r (n + 1)) *
            avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1) + 4 * p.S.r n))
              (fun y => vecEuclideanNorm (deltaB p n ω y))))
    {x : Vec d} (hx : cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1))) :
    ENNReal.ofReal (p.S.r (n + 1)) *
        avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1)))
          (((RepairCtx.ofRun p (good p kit run) run ω).mask n ∪
              holeUnion p (run.state n ω))ᶜ.indicator fun y => vecEuclideanNorm
            (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
              (run.upd n ω).dh y)) ≤
      ENNReal.ofReal (12 * p.S.eps n * p.S.bigL n ^ (-(17 / 10 : ℝ)) +
        12 * p.E.cDepth ^ (n + 1) * Mraw p.S n * p.S.eps n * p.S.bigL n ^ (-(1 / 4 : ℝ)) +
        ((16 + 6 * Cs) * p.E.cDrift) * (p.E.cDepth ^ (n + 1)) ^ 2 * p.η * p.S.bigL n *
          p.S.r n ^ (1 - p.α + 5 * p.K.delta1 p.α)) := by
  have hd : 3 ≤ d := hF.dim
  have hd0 : 0 < d := by omega
  obtain ⟨hrep, dat, hdat, hfdat, -, -, -⟩ := hupd
  have hr3 : 3 ≤ p.S.r n := three_le_r p.S n
  have hr : 0 < p.S.r n := by linarith only [hr3]
  obtain ⟨N, hN, hT, hL⟩ := bigL_eq_nat p n
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT0 : 0 < p.S.r (n + 1) := by rw [hT]; positivity
  have hrT : p.S.r n ≤ p.S.r (n + 1) := by rw [hT]; nlinarith only [hNr, hr]
  have hR' := incomingSide_zero_le hd0 p n hR1
  have hinc : incrementEvent p n z ω := ((good_succ p kit run n z ω).mp hG).2.1
  -- local `L^{2d}` of the residuals
  have hfl : ∀ ν ≤ nSub d, ∀ K : Set (Vec d), IsCompact K →
      VecMemLp (2 * d : ℕ) K (run.subResid n ω ν) := by
    intro ν hν K hK i
    refine (hdat.2.1 ν hν K hK i).ae_eq ?_
    exact ae_restrict_of_ae (by filter_upwards [hfdat ν hν] with y hy; rw [hy])
  have f0eq : run.subResid n ω 0 =ᵐ[volume] vecIndicator
      (((RepairCtx.ofRun p (good p kit run) run ω).mask n ∪ holeUnion p (run.state n ω)))ᶜ
      ((run.state n ω).residual ω (p.S.m n)) := (hfdat 0 (Nat.zero_le _)).trans hdat.1
  -- the three bounds
  have hN1 := incoming_final hd0 p n z (run.subResid n ω)
    (fun y hy => incoming_zero hF hRun hInd hω hG hR' (hfl 0 (Nat.zero_le _)) f0eq y hy) h6
    x hx
  have hN2 := f0_bound hF hRun hInd hω hG hR' (hfl 0 (Nat.zero_le _)) f0eq hx
  have hx59 : cube x ((N : ℝ) * p.S.r n) ⊆ cube (latticePoint z) (59.5 * p.S.r (n + 1)) := by
    rw [← hT]
    exact hx.trans (DriftLimit.cube_subset_cube _ (by linarith only [hT0]))
  have hxplus : cube x (((N + 4 : ℕ) : ℝ) * p.S.r n) ⊆
      cube (latticePoint z) (59.5 * p.S.r (n + 1)) := by
    intro y hy
    have hxx : x ∈ cube x (p.S.r (n + 1)) := (mem_cube_iff_dist hT0).mpr (by
      rw [dist_self]; linarith only [hT0])
    have hxz := hx hxx
    have hpos : 0 < ((N + 4 : ℕ) : ℝ) * p.S.r n := by positivity
    rw [mem_cube_iff_dist hpos] at hy
    rw [mem_cube_iff_dist (by linarith only [hT0])] at hxz ⊢
    have h1 := dist_triangle y x (latticePoint z)
    push_cast at hy
    nlinarith only [hy, hxz, h1, hT, hrT, hr, hNr, hT0]
  have hN3 := deltaB_bound hd0 hω hinc hr hη0.le hN hx59
  have hN4 := deltaB_bound hd0 hω hinc hr hη0.le (N := N + 4) (by omega) hxplus
  rw [← hT] at hN3
  have hW4 : cube x (p.S.r (n + 1) + 4 * p.S.r n) = cube x (((N + 4 : ℕ) : ℝ) * p.S.r n) := by
    congr 1; rw [hT]; push_cast; ring
  have hSb' := hSb x hx
  rw [hW4] at hSb'
  -- measurability
  have hHF := holes_at hF hRun hInd ω (le_refl n)
  have hopen : ∀ D ∈ (RepairCtx.ofRun p (good p kit run) run ω).holes n, IsOpen D.carrier :=
    fun D hD => (hHF.hole D hD).1
  have hmaskO := isOpen_mask (RepairCtx.ofRun p (good p kit run) run ω) n hopen
  have hholeO : IsOpen (holeUnion p (run.state n ω)) :=
    isOpen_biUnion fun D hD => (hHF.hole D hD).1
  have hE'm : MeasurableSet (((RepairCtx.ofRun p (good p kit run) run ω).mask n ∪
      holeUnion p (run.state n ω))ᶜ) := (hmaskO.union hholeO).measurableSet.compl
  have hAmeas : AEStronglyMeasurable (((RepairCtx.ofRun p (good p kit run) run ω).mask n ∪
      holeUnion p (run.state n ω))ᶜ.indicator fun y => vecEuclideanNorm
        (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
          (run.upd n ω).dh y)) (volume.restrict (cube x (p.S.r (n + 1)))) :=
    (gaugedDrift_norm_aestronglyMeasurable hω.1 (b_aestronglyMeasurable hω _) hrep
      (isBounded_cube'' _ _)).indicator hE'm
  have hΛ0 : 0 ≤ p.E.cDepth ^ (n + 1) := pow_nonneg (zero_le_one.trans p.E.one_le_cDepth) _
  have hM0 : 0 ≤ Mraw p.S n := (ScaleParameters.Mraw_bounds p.K hd p.S n (one_le_bigL p n)).1.le
  -- the pointwise bound
  set U := cube x (p.S.r (n + 1)) with hU
  set cM : ℝ := p.E.cDepth ^ (n + 1) * Mraw p.S n / 2 with hcM
  have hcM0 : 0 ≤ cM := by positivity
  have hmono : avgLpNorm (2 * d : ℕ) U (((RepairCtx.ofRun p (good p kit run) run ω).mask n ∪
      holeUnion p (run.state n ω))ᶜ.indicator fun y => vecEuclideanNorm
        (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
          (run.upd n ω).dh y)) ≤
      avgLpNorm (2 * d : ℕ) U (fun y => 2 * vecEuclideanNorm (run.subResid n ω (nSub d) y) +
        cM * vecEuclideanNorm (run.subResid n ω 0 y) + 8 * vecEuclideanNorm (deltaB p n ω y) +
        S y) := by
    unfold avgLpNorm
    refine eLpNorm_mono_ae (hAmeas.smul_measure _) ?_
    have hpt : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖((RepairCtx.ofRun p (good p kit run) run ω).mask n ∪
        holeUnion p (run.state n ω))ᶜ.indicator (fun y => vecEuclideanNorm
          (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
            (run.upd n ω).dh y)) y‖ ≤
        ‖2 * vecEuclideanNorm (run.subResid n ω (nSub d) y) +
          cM * vecEuclideanNorm (run.subResid n ω 0 y) + 8 * vecEuclideanNorm (deltaB p n ω y) +
          S y‖ := by
      filter_upwards [hSa] with y ⟨hS0, hS1⟩
      have hg0 : 0 ≤ 2 * vecEuclideanNorm (run.subResid n ω (nSub d) y) +
          cM * vecEuclideanNorm (run.subResid n ω 0 y) + 8 * vecEuclideanNorm (deltaB p n ω y) +
          S y := by
        have := vecEuclideanNorm_nonneg (run.subResid n ω (nSub d) y)
        have := vecEuclideanNorm_nonneg (run.subResid n ω 0 y)
        have := vecEuclideanNorm_nonneg (deltaB p n ω y)
        have := mul_nonneg hcM0 (vecEuclideanNorm_nonneg (run.subResid n ω 0 y))
        linarith only [this, hS0, ‹0 ≤ vecEuclideanNorm (run.subResid n ω (nSub d) y)›,
          ‹0 ≤ vecEuclideanNorm (deltaB p n ω y)›]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg0]
      by_cases hy : y ∈ (((RepairCtx.ofRun p (good p kit run) run ω).mask n ∪
          holeUnion p (run.state n ω))ᶜ)
      · rw [indicator_of_mem hy, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
        exact hS1 hy
      · rw [indicator_of_notMem hy, abs_zero]; exact hg0
    exact Measure.ae_smul_measure (ae_restrict_of_ae hpt) _
  -- Minkowski
  have hq1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hmink : avgLpNorm (2 * d : ℕ) U (fun y => 2 * vecEuclideanNorm (run.subResid n ω (nSub d) y) +
        cM * vecEuclideanNorm (run.subResid n ω 0 y) + 8 * vecEuclideanNorm (deltaB p n ω y) +
        S y) ≤
      ENNReal.ofReal 2 * avgLpNorm (2 * d : ℕ) U
          (fun y => vecEuclideanNorm (run.subResid n ω (nSub d) y)) +
        ENNReal.ofReal cM * avgLpNorm (2 * d : ℕ) U
          (fun y => vecEuclideanNorm (run.subResid n ω 0 y)) +
        ENNReal.ofReal 8 * avgLpNorm (2 * d : ℕ) U (fun y => vecEuclideanNorm (deltaB p n ω y)) +
        avgLpNorm (2 * d : ℕ) U S := by
    rw [← avgLpNorm_const_mul (U := U) (by norm_num : (0 : ℝ) ≤ 2),
      ← avgLpNorm_const_mul (U := U) hcM0, ← avgLpNorm_const_mul (U := U) (by norm_num : (0 : ℝ) ≤ 8)]
    exact (avgLpNorm_add_le' hq1).trans (add_le_add
      ((avgLpNorm_add_le' hq1).trans (add_le_add (avgLpNorm_add_le' hq1) le_rfl)) le_rfl)
  -- the four terms
  have hT4 : ENNReal.ofReal (p.S.r (n + 1)) ≤ ENNReal.ofReal (((N + 4 : ℕ) : ℝ) * p.S.r n) := by
    apply ENNReal.ofReal_le_ofReal
    rw [hT]; push_cast; nlinarith only [hr]
  have b4 : ENNReal.ofReal (p.S.r (n + 1)) * avgLpNorm (2 * d : ℕ)
      (cube x (((N + 4 : ℕ) : ℝ) * p.S.r n)) (fun y => vecEuclideanNorm (deltaB p n ω y)) ≤
      ENNReal.ofReal ((((N + 4 : ℕ) : ℝ) + 1) * p.S.r n *
        (p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α))) :=
    (mul_le_mul' hT4 le_rfl).trans hN4
  have hsum : ENNReal.ofReal (p.S.r (n + 1)) * avgLpNorm (2 * d : ℕ) U (fun y =>
      2 * vecEuclideanNorm (run.subResid n ω (nSub d) y) +
        cM * vecEuclideanNorm (run.subResid n ω 0 y) + 8 * vecEuclideanNorm (deltaB p n ω y) +
        S y) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (2 * p.S.eps n * p.S.bigL n ^ (-(17 / 10 : ℝ))) +
        ENNReal.ofReal cM * ENNReal.ofReal (3 * p.S.eps n * p.S.bigL n ^ (-(1 / 4 : ℝ))) +
        ENNReal.ofReal 8 * ENNReal.ofReal (((N : ℝ) + 1) * p.S.r n *
          (p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α))) +
        ENNReal.ofReal (Cs * (p.E.cDepth ^ (n + 1)) ^ 2 * p.S.r n ^ (3 * p.K.delta1 p.α)) *
          ENNReal.ofReal ((((N + 4 : ℕ) : ℝ) + 1) * p.S.r n *
            (p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α))) := by
    calc _ ≤ ENNReal.ofReal (p.S.r (n + 1)) * (ENNReal.ofReal 2 * avgLpNorm (2 * d : ℕ) U
          (fun y => vecEuclideanNorm (run.subResid n ω (nSub d) y)) +
        ENNReal.ofReal cM * avgLpNorm (2 * d : ℕ) U
          (fun y => vecEuclideanNorm (run.subResid n ω 0 y)) +
        ENNReal.ofReal 8 * avgLpNorm (2 * d : ℕ) U (fun y => vecEuclideanNorm (deltaB p n ω y)) +
        avgLpNorm (2 * d : ℕ) U S) := mul_le_mul' le_rfl hmink
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal (p.S.r (n + 1)) * avgLpNorm (2 * d : ℕ) U
          (fun y => vecEuclideanNorm (run.subResid n ω (nSub d) y))) +
        ENNReal.ofReal cM * (ENNReal.ofReal (p.S.r (n + 1)) * avgLpNorm (2 * d : ℕ) U
          (fun y => vecEuclideanNorm (run.subResid n ω 0 y))) +
        ENNReal.ofReal 8 * (ENNReal.ofReal (p.S.r (n + 1)) * avgLpNorm (2 * d : ℕ) U
          (fun y => vecEuclideanNorm (deltaB p n ω y))) +
        ENNReal.ofReal (p.S.r (n + 1)) * avgLpNorm (2 * d : ℕ) U S := by ring
      _ ≤ _ := by
        refine add_le_add (add_le_add (add_le_add (mul_le_mul' le_rfl hN1) (mul_le_mul' le_rfl hN2))
          (mul_le_mul' le_rfl hN3)) (hSb'.trans (mul_le_mul' le_rfl b4))
  refine (mul_le_mul' le_rfl hmono).trans (hsum.trans ?_)
  have hε : 0 ≤ p.S.eps n := by
    unfold ScaleParameters.eps; exact div_nonneg (Real.rpow_nonneg hr.le _) (by norm_num)
  have hLp : 0 < p.S.bigL n := by rw [hL]; positivity
  have hA0 : 0 ≤ p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α) :=
    mul_nonneg (mul_nonneg p.E.cDrift_pos.le hη0.le) (Real.rpow_nonneg hr.le _)
  have hδ0 : 0 ≤ p.K.delta1 p.α := by
    rw [DimensionalConstants.delta1]; have := p.K.tau_pos p.S.one_lt_alpha; unfold nSub; positivity
  have hr1 : 1 ≤ p.S.r n := by linarith only [hr3]
  have hΛ1 : 1 ≤ p.E.cDepth ^ (n + 1) := one_le_pow₀ p.E.one_le_cDepth
  have hreal := display_real (N := (N : ℝ)) (r := p.S.r n) (δ := p.K.delta1 p.α) (α := p.α)
    (ε := p.S.eps n) (Λ := p.E.cDepth ^ (n + 1)) (M := Mraw p.S n) (η := p.η)
    (cD := p.E.cDrift) (Cs := Cs) (Lm := p.S.bigL n ^ (-(17 / 10 : ℝ)))
    (Lq := p.S.bigL n ^ (-(1 / 4 : ℝ))) hNr hr1 hδ0 hΛ1 hM0 hη0.le p.E.cDrift_pos.le hCs hε
    (Real.rpow_nonneg hLp.le _) (Real.rpow_nonneg hLp.le _)
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hcM0, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hLN : p.S.bigL n = (N : ℝ) := hL
  rw [hLN]
  have e5 : ((N : ℝ) + 4 + 1) = (((N + 4 : ℕ) : ℝ) + 1) := by push_cast; ring
  rw [hcM, ← e5]
  rw [hLN] at hreal
  exact hreal.trans_eq (by ring_nf)

end IsotropicDrift.Construction.UpdateStep7

end
