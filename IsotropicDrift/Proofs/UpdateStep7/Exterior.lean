/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStep7.GridCover
public import IsotropicDrift.Proofs.UpdateStep7.Start
public import IsotropicDrift.Proofs.UpdateStep7.Chain
public import IsotropicDrift.Proofs.UpdateStep7.Measurability
public import IsotropicDrift.Proofs.UpdateBoundsA.Arith
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.UpdateRecords.Witness

/-!
# `p.update`, Step 7: the exterior (Section 11)

For a cube `W = x + T □₀ ⊆ z + 34 T □₀`, `T = N r`, covered by `(N+1)^d` grid cubes of side `r`:
`T ‖f_0‖_{L̲^{2d}(W)} ≤ 3 ε_n L^{-1/4}` (from the bound at `ν = 0`) and
`T ‖Δb_n‖_{L̲^{2d}(W)}`, `T ‖Δb_n‖_{L̲^{2d}(W^+)} ≤ 3 C_b η L r^{1-α+2δ₁}` (from `ℐ_n(z)`).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction.UpdateStep7

open IsotropicDrift.Construction UpdateRecords

variable {d : ℕ}

/-- `r_{n+1} = N r_n` and `L_n = N` for a natural number `N ≥ 1`. -/
theorem bigL_eq_nat (p : ConstructionParams d) (n : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ p.S.r (n + 1) = (N : ℝ) * p.S.r n ∧ p.S.bigL n = N := by
  have hm := exponent_mono p.S (Nat.le_succ n)
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  refine ⟨3 ^ (p.S.m (n + 1) - p.S.m n), Nat.one_le_pow _ _ (by norm_num), ?_, ?_⟩
  · unfold ScaleParameters.r
    push_cast
    rw [← pow_add, Nat.sub_add_cancel hm]
  · unfold ScaleParameters.bigL ScaleParameters.r
    push_cast
    rw [pow_sub₀ _ (by norm_num) hm, div_eq_mul_inv]

/-- `53 T ≤ R_{-1}`. -/
theorem incomingSide_zero_ge (hd : 0 < d) (p : ConstructionParams d) (n : ℕ) :
    53 * p.S.r (n + 1) ≤ step7IncomingSide p n 0 := by
  have hN : 10 ≤ nSub d := by unfold nSub; omega
  have hpos : ∀ j, 0 ≤ substepScale p n j := fun j => by
    unfold substepScale ScaleParameters.r; positivity
  have e1 : (1 : ℕ) ≠ nSub d := by omega
  have hsum : 0 ≤ ∑ j ∈ Finset.Ico 1 (nSub d - 1), substepScale p n (j + 1) :=
    Finset.sum_nonneg fun j _ => hpos _
  unfold step7IncomingSide workSide
  simp only [↓reduceIte, zero_add, e1]
  linarith only [hsum, hpos 1]

/-- The real inequality behind `T ‖f_0‖_{L̲^{2d}(W)} ≤ 3 ε_n L^{-1/4}`. -/
theorem f0_real {N r ε : ℝ} (hN : 1 ≤ N) (hr : 0 < r) (hε : 0 ≤ ε) :
    Real.sqrt (N * r) * (Real.sqrt (N + 1) * (Real.sqrt r * ((2 * ε * N ^ (-(5 / 4 : ℝ))) / r))) ≤
      3 * ε * N ^ (-(1 / 4 : ℝ)) := by
  have hN0 : 0 < N := by linarith only [hN]
  have h1 : Real.sqrt (N * r) = Real.sqrt N * Real.sqrt r := Real.sqrt_mul hN0.le r
  have h2 : Real.sqrt (N + 1) ≤ Real.sqrt 2 * Real.sqrt N := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith only [hN])
  have hrr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have h3 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have h4 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h5 : N * N ^ (-(5 / 4 : ℝ)) = N ^ (-(1 / 4 : ℝ)) := by
    rw [show N * N ^ (-(5 / 4 : ℝ)) = N ^ (1 : ℝ) * N ^ (-(5 / 4 : ℝ)) by rw [Real.rpow_one],
      ← Real.rpow_add hN0]
    norm_num
  have h6 : 0 ≤ ε * N ^ (-(5 / 4 : ℝ)) := mul_nonneg hε (Real.rpow_nonneg hN0.le _)
  calc Real.sqrt (N * r) * (Real.sqrt (N + 1) * (Real.sqrt r * ((2 * ε * N ^ (-(5 / 4 : ℝ))) / r)))
      = (Real.sqrt N * Real.sqrt (N + 1)) * ((Real.sqrt r * Real.sqrt r / r) *
          (2 * ε * N ^ (-(5 / 4 : ℝ)))) := by rw [h1]; field_simp
    _ = (Real.sqrt N * Real.sqrt (N + 1)) * (2 * ε * N ^ (-(5 / 4 : ℝ))) := by
        rw [hrr, div_self hr.ne', one_mul]
    _ ≤ (Real.sqrt N * (Real.sqrt 2 * Real.sqrt N)) * (2 * ε * N ^ (-(5 / 4 : ℝ))) := by
        gcongr
    _ = Real.sqrt 2 * (2 * ε * (N * N ^ (-(5 / 4 : ℝ)))) := by
        rw [show Real.sqrt N * (Real.sqrt 2 * Real.sqrt N) = Real.sqrt 2 * (Real.sqrt N * Real.sqrt N)
          by ring, h3]; ring
    _ = Real.sqrt 2 * (2 * ε * N ^ (-(1 / 4 : ℝ))) := by rw [h5]
    _ ≤ (3 / 2) * (2 * ε * N ^ (-(1 / 4 : ℝ))) := by
        gcongr
    _ = 3 * ε * N ^ (-(1 / 4 : ℝ)) := by ring

/-- **`T ‖f_0‖_{L̲^{2d}(W)} ≤ 3 ε_n L^{-1/4}`** (Section 11): covering `W ⊆ Q_{34T}` by the `(L+1)^d`
cubes of side `r`, each of which lies in `Q_{R_{-1}}`, where `r ‖f_0‖ ≤ d_0 = 2 ε_n L^{-5/4}`. -/
theorem f0_bound {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ} (hF : Facts p)
    (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) {z : Fin d → ℤ}
    (hG : good p kit run (n + 1) z ω) (hR' : step7IncomingSide p n 0 ≤ 54 * p.S.r (n + 1))
    {f : Vec d → Vec d} (hfloc : ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K f)
    (hf : f =ᵐ[volume] vecIndicator
      (((RepairCtx.ofRun p (good p kit run) run ω).mask n ∪ holeUnion p (run.state n ω)))ᶜ
      ((run.state n ω).residual ω (p.S.m n))) {x : Vec d}
    (hx : cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1))) :
    ENNReal.ofReal (p.S.r (n + 1)) *
        avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1))) (fun y => vecEuclideanNorm (f y)) ≤
      ENNReal.ofReal (3 * p.S.eps n * p.S.bigL n ^ (-(1 / 4 : ℝ))) := by
  have hd : 3 ≤ d := hF.dim
  have hd0 : 0 < d := by omega
  have hr3 : 3 ≤ p.S.r n := three_le_r p.S n
  have hr : 0 < p.S.r n := by linarith only [hr3]
  obtain ⟨N, hN, hT, hL⟩ := bigL_eq_nat p n
  have hT0 : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h53 := incomingSide_zero_ge hd0 p n
  have hrT : p.S.r n ≤ p.S.r (n + 1) := by rw [hT]; nlinarith only [hNr, hr]
  have hε : 0 ≤ p.S.eps n := by
    unfold ScaleParameters.eps; exact div_nonneg (Real.rpow_nonneg hr.le _) (by norm_num)
  -- the piece bound
  have hpiece : ∀ k : Fin d → ℤ,
      (cube x ((N : ℝ) * p.S.r n) ∩ cube (latticePoint z + p.S.r n • latticePoint k)
        (p.S.r n)).Nonempty →
      eLpNorm (fun y => vecEuclideanNorm (f y)) (2 * d : ℕ)
        (volume.restrict (cube (latticePoint z + p.S.r n • latticePoint k) (p.S.r n))) ≤
      ENNReal.ofReal (Real.sqrt (p.S.r n)) *
        ENNReal.ofReal ((2 * p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ))) / p.S.r n) := by
    intro k ⟨u, huW, huQ⟩
    rw [eLpNorm_cube_eq hd0 _ hr]
    refine mul_le_mul' le_rfl ?_
    have hsub : cube (latticePoint z + p.S.r n • latticePoint k) (p.S.r n) ⊆
        cube (latticePoint z) (step7IncomingSide p n 0) := by
      intro v hv
      rw [mem_cube_iff_dist hr] at hv huQ
      have hu34 := hx (hT ▸ huW)
      rw [mem_cube_iff_dist (by linarith only [hT0])] at hu34
      rw [mem_cube_iff_dist (by linarith only [h53, hT0])]
      have h1 := dist_triangle v (latticePoint z + p.S.r n • latticePoint k) u
      have h2 := dist_triangle v u (latticePoint z)
      rw [dist_comm (latticePoint z + p.S.r n • latticePoint k) u] at h1
      linarith only [hv, huQ, hu34, h1, h2, h53, hrT, hT0]
    have h0 := incoming_zero hF hRun hInd hω hG hR' hfloc hf
      (latticePoint z + p.S.r n • latticePoint k) (by rwa [step7_substepScale_zero])
    rw [step7_substepScale_zero] at h0
    have hd0' : substepD p n 0 = 2 * p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ)) := rfl
    rw [hd0'] at h0
    unfold vecAvgLpNorm at h0
    rw [ENNReal.ofReal_div_of_pos hr, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hr))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h0
  have hmeas : AEStronglyMeasurable (fun y => vecEuclideanNorm (f y))
      (volume.restrict (cube x ((N : ℝ) * p.S.r n))) := by
    have hc : ∀ i, AEStronglyMeasurable (fun y => f y i)
        (volume.restrict (cube x ((N : ℝ) * p.S.r n))) := fun i =>
      ((hfloc (closure (cube x ((N : ℝ) * p.S.r n)))
        (isBounded_cube'' _ _).isCompact_closure i).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)).aestronglyMeasurable
    exact continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun i => (hc i).aemeasurable).aestronglyMeasurable
  have hmain := avg_cube_le_of_grid hd0 hr x (latticePoint z) hmeas hpiece hN
  rw [← hT] at hmain
  refine hmain.trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hL]
  have := f0_real (N := (N : ℝ)) (r := p.S.r n) (ε := p.S.eps n) hNr hr hε
  rw [hT] 
  exact this

theorem db_real {M r A : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hA : 0 ≤ A) :
    Real.sqrt (M * r) * (Real.sqrt (M + 1) * (Real.sqrt r * A)) ≤ (M + 1) * r * A := by
  have h1 : Real.sqrt (M * r) = Real.sqrt M * Real.sqrt r := Real.sqrt_mul hM r
  have hrr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have h2 : Real.sqrt M * Real.sqrt (M + 1) ≤ M + 1 := by
    have h3 : Real.sqrt M ≤ Real.sqrt (M + 1) := Real.sqrt_le_sqrt (by linarith only)
    have h4 : Real.sqrt (M + 1) * Real.sqrt (M + 1) = M + 1 := Real.mul_self_sqrt (by linarith only [hM])
    calc Real.sqrt M * Real.sqrt (M + 1) ≤ Real.sqrt (M + 1) * Real.sqrt (M + 1) :=
          mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      _ = M + 1 := h4
  calc Real.sqrt (M * r) * (Real.sqrt (M + 1) * (Real.sqrt r * A))
      = (Real.sqrt M * Real.sqrt (M + 1)) * (Real.sqrt r * Real.sqrt r) * A := by rw [h1]; ring
    _ = (Real.sqrt M * Real.sqrt (M + 1)) * r * A := by rw [hrr]
    _ ≤ (M + 1) * r * A := by gcongr

/-- **`T ‖Δb_n‖` on a cube of side `N r`** (`ℐ_n(z)`): `N r ‖Δb_n‖_{L̲^{2d}(W)} ≤ (N+1) r C_b η
r^{-α+2δ₁}`, for a cube inside `z + 59.5 T □₀`. -/
theorem deltaB_bound (hd : 0 < d) {p : ConstructionParams d} {n : ℕ} {z : Fin d → ℤ}
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (hinc : incrementEvent p n z ω)
    (hr : 0 < p.S.r n) (hη : 0 ≤ p.η) {N : ℕ} (hN : 1 ≤ N) {x : Vec d}
    (hx : cube x ((N : ℝ) * p.S.r n) ⊆ cube (latticePoint z) (59.5 * p.S.r (n + 1))) :
    ENNReal.ofReal ((N : ℝ) * p.S.r n) *
        avgLpNorm (2 * d : ℕ) (cube x ((N : ℝ) * p.S.r n))
          (fun y => vecEuclideanNorm (deltaB p n ω y)) ≤
      ENNReal.ofReal (((N : ℝ) + 1) * p.S.r n *
        (p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α))) := by
  have hmeas : AEStronglyMeasurable (fun y => vecEuclideanNorm (deltaB p n ω y))
      (volume.restrict (cube x ((N : ℝ) * p.S.r n))) :=
    (deltaB_norm_aestronglyMeasurable (n := n) hω).restrict
  have hpiece : ∀ k : Fin d → ℤ,
      (cube x ((N : ℝ) * p.S.r n) ∩ cube (latticePoint z + p.S.r n • latticePoint k)
        (p.S.r n)).Nonempty →
      eLpNorm (fun y => vecEuclideanNorm (deltaB p n ω y)) (2 * d : ℕ)
        (volume.restrict (cube (latticePoint z + p.S.r n • latticePoint k) (p.S.r n))) ≤
      ENNReal.ofReal (Real.sqrt (p.S.r n)) *
        ENNReal.ofReal (p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α)) :=
    fun k ⟨u, huW, huQ⟩ => piece_eLpNorm_le hd hinc hr ⟨u, huQ, hx huW⟩
  refine (avg_cube_le_of_grid hd hr x (latticePoint z) hmeas hpiece hN).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : 0 ≤ p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α) :=
    mul_nonneg (mul_nonneg p.E.cDrift_pos.le hη) (Real.rpow_nonneg hr.le _)
  exact db_real (Nat.cast_nonneg N) hr hA

end IsotropicDrift.Construction.UpdateStep7

end
