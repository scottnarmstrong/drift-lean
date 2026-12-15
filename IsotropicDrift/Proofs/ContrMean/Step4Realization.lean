/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.ContrMean.TileData
public import IsotropicDrift.Proofs.ContrMean.Step4Matrix
import IsotropicDrift.Proofs.ContractionStep.Counting
import IsotropicDrift.Proofs.ContractionStep.Tiles
import IsotropicDrift.Proofs.ContractionStep2.MeanBounds
import IsotropicDrift.Proofs.ContractionStep2.TileGlue
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
public import IsotropicDrift.Foundations.ContractionClaim.ChildGrid
public import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # `p.contraction.step`, Step 4: the bound on every realization (Section 10)

For a non-stopped tile `V` of side `H`, the number of cubes of side `r_n` in its tiling whose
good event fails is at most `261^d N_{n+8}` (`Counting.lean`); gluing by the comparison `e.glue`,
the bound `(H4)(a)` on good cubes and the faces estimate on the others give
`A(V) ≤ (1 + ε_n + C N_{n+8} (r_n/H)^d + δ) B_{σ_n}`. With `l.cg`(c) and the change of the
reference scalar, `|B_{σ_{n+1}}^{-1/2} Ã(V) B_{σ_{n+1}}^{-1/2} - I| ≤ 7 ε_n` entrywise on every
realization. -/

public section

open PDE Set MeasureTheory Matrix

namespace IsotropicDrift.Construction.ContrMean

open Foundations.ContractionClaim

variable {d : ℕ}

/-- The tiling of the cube of side `H = r_n 3^h` centered at an integer point by the `(2q+1)^d`
cubes of side `r_n`, with integer centers. -/
theorem exists_hTiles (p : ConstructionParams d) (n : ℕ) (w0 : Fin d → ℤ) :
    ∃ q : ℕ, ((2 * q + 1 : ℕ) : ℝ) * p.S.r n = contrSide p n ∧
      ∀ i, childCenter (latticePoint w0) (p.S.r n) q i =
        latticePoint (DriftLimit.tileCenter w0 (p.S.m n) q i) := by
  obtain ⟨q, hq⟩ : ∃ q, (3 : ℕ) ^ contrExp p n = 2 * q + 1 :=
    (show Odd ((3 : ℕ) ^ contrExp p n) from (show Odd (3 : ℕ) by decide).pow)
  refine ⟨q, ?_, fun i => ?_⟩
  · unfold contrSide
    rw [← hq, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
  · funext j
    rw [childCenter_apply]
    simp only [latticePoint, DriftLimit.tileCenter, Int.cast_add, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    unfold ScaleParameters.r
    ring

theorem tileCenter_zero_injective (q : ℕ) :
    Function.Injective (fun i : Fin d → Fin (2 * q + 1) => DriftLimit.tileCenter 0 0 q i) := by
  intro i i' h
  funext a
  have := congrFun h a
  simp only [DriftLimit.tileCenter] at this
  apply Fin.ext
  omega

open scoped Classical in
/-- The number of cubes of the `r_n`-tiling of a non-stopped tile whose good event fails is at
most `261^d N_{n+8}` (Section 10). -/
theorem card_bad_tiles_le {p : ConstructionParams d} {kit : Kit d} {run : Run d} {n : ℕ}
    {ω : Realization d} (w0 : Fin d → ℤ) (q : ℕ)
    (hqH : ((2 * q + 1 : ℕ) : ℝ) * p.S.r n = contrSide p n)
    (hqc : ∀ i, childCenter (latticePoint w0) (p.S.r n) q i =
      latticePoint (DriftLimit.tileCenter w0 (p.S.m n) q i))
    (hstop : ¬ IsStopped p run n (good p kit run n) (latticePoint w0) ω) :
    (Finset.univ.filter fun i : Fin d → Fin (2 * q + 1) =>
        ¬ good p kit run n (DriftLimit.tileCenter w0 (p.S.m n) q i) ω).card ≤
      261 ^ d * p.S.capN (n + 8) := by
  classical
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  obtain ⟨hsub, -, -⟩ := child_grid_tiles (latticePoint w0) hr q
  simp only [hqH] at hsub
  let F := Finset.univ.filter fun i : Fin d → Fin (2 * q + 1) =>
    ¬ good p kit run n (DriftLimit.tileCenter w0 (p.S.m n) q i) ω
  let w : (Fin d → ℤ) → Fin d → ℤ := fun j => w0 + ((3 : ℤ) ^ p.S.m n) • j
  have hwj : ∀ i, w (DriftLimit.tileCenter 0 0 q i) = DriftLimit.tileCenter w0 (p.S.m n) q i := by
    intro i
    funext a
    simp only [w, DriftLimit.tileCenter, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hcard := bad_grid_centers_le_of_not_isStopped hstop (latticePoint w0)
    (F.image fun i => DriftLimit.tileCenter 0 0 q i) w
    (by
      intro j hj
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
      rw [hwj, ← hqc i]
      funext a
      simp only [childCenter_apply, latticePoint, DriftLimit.tileCenter, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sub,
        Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
      unfold ScaleParameters.r
      ring)
    (by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rw [hwj]
      refine ⟨?_, (Finset.mem_filter.mp hi).2⟩
      rw [← hqc i]
      exact DriftLimit.cube_subset_cube _ (by
        have : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
        linarith only [this]) (hsub i (Foundations.PoincareForms.center_mem_cube _ hr)))
  rwa [Finset.card_image_of_injective _ (tileCenter_zero_injective q)] at hcard

/-- On a non-stopped tile `V` of side `H`,
`A(V) ≤ (1 + ε_n + B 261^d N_{n+8} (r_n/H)^d + r_n^{-1.6τ}) B_{σ_n}` (Section 10). -/
theorem realization_upper {p : ConstructionParams d} {kit : Kit d} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
    (hLam : 1 ≤ p.Lam) {ω : Realization d} (hω : InRealizationSpace p.Lam ω)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (x : Vec d) (R : ℝ), 0 < R →
      ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R) (stageCoeff p run n x R ω) A →
        LoewnerLE A (B • Construction.bSigma (run.sigma n)))
    (hglue : ∀ (y : Vec d) (L R : ℝ), 0 < L →
      p.S.r n ≤ R → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → Vec d),
      (∀ i, cube (z i) R ⊆ cube y L) →
      Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)) →
      volume (cube y L \ ⋃ i, cube (z i) R) = 0 →
      ∃ (c : Vec d → Mat d) (A B' : Mat2 d),
        (∀ i, EqOn (stageCoeff p run n (z i) R ω) c (cube (z i) R)) ∧
        IsCGData (cube y L) (stageCoeff p run n y L ω) ∧ IsCGData (cube y L) c ∧
        IsCoarseGrainedMatrix (cube y L) (stageCoeff p run n y L ω) A ∧
        IsCoarseGrainedMatrix (cube y L) c B' ∧
        ∀ v : Vec2 d, |v ⬝ᵥ (A - B') *ᵥ v| ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) *
          (v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v))
    (w0 : Fin d → ℤ)
    (hstop : ¬ IsStopped p run n (good p kit run n) (latticePoint w0) ω)
    {A : Mat2 d} (hA : IsCoarseGrainedMatrix (cube (latticePoint w0) (contrSide p n))
      (stageCoeff p run n (latticePoint w0) (contrSide p n) ω) A) :
    LoewnerLE A ((1 + (p.S.eps n + B * ((261 ^ d * p.S.capN (n + 8) : ℕ) : ℝ) *
      (p.S.r n / contrSide p n) ^ d + p.S.r n ^ (-(1.6 * p.K.tau p.α)))) •
      Construction.bSigma (run.sigma n)) := by
  classical
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  have hε : 0 ≤ p.S.eps n := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  have hσ : 0 < run.sigma n := by
    have h := (abs_le.mp hInd.h3_sigma).1
    linarith only [h, p.K.cEff_le]
  obtain ⟨q, hqH, hqc⟩ := exists_hTiles p n w0
  obtain ⟨hsub, hdisj, hfull⟩ := child_grid_tiles (latticePoint w0) hr q
  simp only [hqc, hqH] at hsub hdisj hfull
  let zt (i : Fin d → Fin (2 * q + 1)) := DriftLimit.tileCenter w0 (p.S.m n) q i
  let V : (Fin d → Fin (2 * q + 1)) → Set (Vec d) := fun i =>
    cube (latticePoint (zt i)) (p.S.r n)
  have hVo : ∀ i, IsOpen (V i) := fun i => Foundations.PoincareForms.isOpen_cube _ _
  have hWb : Bornology.IsBounded (cube (latticePoint w0) (contrSide p n)) :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube _ _).isBoundedDomain.isBounded
  have hData (i) : IsCGData (V i) (stageCoeff p run n (latticePoint (zt i)) (p.S.r n) ω) :=
    isCGData_cubeCoeff_of_induction hRun hInd hLam hω _ _
  let As (i) : Mat2 d := coarseGrainedMatrix (V i)
    (stageCoeff p run n (latticePoint (zt i)) (p.S.r n) ω) (hData i)
  have hAs (i) : IsCoarseGrainedMatrix (V i)
      (stageCoeff p run n (latticePoint (zt i)) (p.S.r n) ω) (As i) :=
    (coarseGrainedMatrix_spec (hData i)).1
  have hwt (i : Fin d → Fin (2 * q + 1)) :
      volume.real (V i) / volume.real (cube (latticePoint w0) (contrSide p n)) =
        (p.S.r n / contrSide p n) ^ d := by
    unfold V
    rw [Measure.real, Measure.real, Foundations.PoincareForms.volume_cube _ hr,
      Foundations.PoincareForms.volume_cube _ hH, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), div_pow]
  have hsum : ∑ i, volume.real (V i) / volume.real (cube (latticePoint w0) (contrSide p n)) ≤ 1 :=
    tile_weights_le_one hVo hsub hdisj hWb
  simp only [hwt] at hsum
  intro v
  obtain ⟨b, hb⟩ : ∃ b, b = v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb, quad_bSigma]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (bdiag_pos hσ k).le (sq_nonneg _)
  obtain ⟨c, A', B', hmatch, _, hcc, hA', hB', hcmp⟩ := hglue (latticePoint w0)
    (contrSide p n) (p.S.r n) hH le_rfl (fun i => latticePoint (zt i)) hsub hdisj hfull
  have hglued := parent_le_weighted_tiles hVo hsub hdisj hfull hmatch hcc hA hA' hB' hAs hcmp v
  simp only [hwt] at hglued
  rw [← hb] at hglued
  let t := (p.S.r n / contrSide p n) ^ d
  have ht0 : 0 ≤ t := by positivity
  let bad := Finset.univ.filter fun i : Fin d → Fin (2 * q + 1) =>
    ¬ good p kit run n (zt i) ω
  have htile (i) : v ⬝ᵥ As i *ᵥ v ≤ (1 + p.S.eps n) * b + if i ∈ bad then B * b else 0 := by
    by_cases hg : good p kit run n (zt i) ω
    · have h := loewnerLE_stage_matrix_of_good hInd hω hg (hAs i) v
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hb] at h
      have hn : i ∉ bad := by simp [bad, hg]
      rwa [ite_eq_right hn, add_zero]
    · have h := hB _ _ hr _ (hAs i) v
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hb] at h
      have hm : i ∈ bad := by simp [bad, hg]
      rw [ite_eq_left hm]
      have h0 : 0 ≤ (1 + p.S.eps n) * b := mul_nonneg (by linarith only [hε]) hb0
      linarith only [h, h0]
  have hsum2 : ∑ i, t * (v ⬝ᵥ As i *ᵥ v) ≤
      (∑ _i : Fin d → Fin (2 * q + 1), t) * ((1 + p.S.eps n) * b) +
        (bad.card : ℝ) * (t * (B * b)) := by
    have h : ∑ i, t * (v ⬝ᵥ As i *ᵥ v) ≤
        ∑ i, (t * ((1 + p.S.eps n) * b) + if i ∈ bad then t * (B * b) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (mul_le_mul_of_nonneg_left (htile i) ht0).trans_eq ?_
      rw [mul_add, mul_ite, mul_zero]
    refine h.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : (bad.card : ℝ) ≤ ((261 ^ d * p.S.capN (n + 8) : ℕ) : ℝ) := by
    exact_mod_cast card_bad_tiles_le w0 q hqH hqc hstop
  have h1 : (∑ _i : Fin d → Fin (2 * q + 1), t) * ((1 + p.S.eps n) * b) ≤
      (1 + p.S.eps n) * b :=
    mul_le_of_le_one_left (mul_nonneg (by linarith only [hε]) hb0) hsum
  have h2 : (bad.card : ℝ) * (t * (B * b)) ≤
      ((261 ^ d * p.S.capN (n + 8) : ℕ) : ℝ) * (t * (B * b)) :=
    mul_le_mul_of_nonneg_right hcard (mul_nonneg ht0 (mul_nonneg hB0 hb0))
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hb]
  have hfin := hglued.trans (add_le_add (hsum2.trans (add_le_add h1 h2)) le_rfl)
  refine hfin.trans_eq ?_
  dsimp only [t]
  ring

/-- With the stage errors, the stopped matrix `Ã(V)` satisfies
`|B_{σ_{n+1}}^{-1/2} Ã(V) B_{σ_{n+1}}^{-1/2} - I| ≤ 7 ε_n` entrywise (Section 10). -/
theorem realization_scaled_bound {A : Mat2 d} (hA : A.IsSymm) {σ σ' ε : ℝ} (hσ : 0 < σ)
    (hσ' : 0 < σ') (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (h₁ : σ ≤ (1 + 2 * ε) * σ') (h₂ : σ' ≤ (1 + 2 * ε) * σ)
    (hU : LoewnerLE A ((1 + 2 * ε) • Construction.bSigma σ))
    (hL : LoewnerLE ((1 + 2 * ε)⁻¹ • Construction.bSigma σ) A) (k l : Fin d ⊕ Fin d) :
    |sM σ' A k l - (1 : Mat2 d) k l| ≤ 7 * ε := by
  have h := abs_sM_sub_one_le_of_twoSided hσ hσ' (ρ := 1 + 2 * ε) (x := 2 * ε)
    (by linarith only [hε]) h₁ h₂ (by linarith only [hε]) hA hU hL k l
  refine h.trans ?_
  have hsq : ε * ε ≤ ε * (1 / 100) := mul_le_mul_of_nonneg_left hε1 hε
  have e : (1 + 2 * ε) * (1 + 2 * ε) - 1 = 4 * ε + 4 * (ε * ε) := by ring
  linarith only [e, hsq, hε]

end IsotropicDrift.Construction.ContrMean
