/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrMean.TileMean
public import IsotropicDrift.Foundations.ContractionClaim.ChildGrid
import IsotropicDrift.Proofs.ContractionStep2.MeanUpper
import IsotropicDrift.Proofs.ContractionStep2.TileGlue
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.InversionApplications
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # `p.contraction.step`, Step 2: the means on the stage cubes (Section 10)

For `R = r_n 3^i` and an integer centre, `E A(V) ≤ (1 + x) B_{σ_n}` with
`x = ε_n + B e^{-m_n²} + r_n^{-1.6τ}`, and `E A_{R 3^j} ≤ E A_R + r_n^{-1.6τ} B_{σ_n}`.
The comparison `e.glue` enters as the explicit conclusion of the gluing estimate at the stage. -/

public section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace IsotropicDrift.Construction.ContrMean

open Foundations Foundations.ContractionClaim

variable {d : ℕ}

/-- The children of an integer-centred cube of side `(2q+1) 3^m` have integer centres. -/
theorem childCenter_latticePoint (w : Fin d → ℤ) (m q : ℕ) (i : Fin d → Fin (2 * q + 1)) :
    childCenter (latticePoint w) ((3 : ℝ) ^ m) q i =
      latticePoint (DriftLimit.tileCenter w m q i) := by
  funext j
  simp only [childCenter_apply, latticePoint, DriftLimit.tileCenter, Int.cast_add, Int.cast_mul,
    Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  ring

/-- Coarse-grained matrices only see the coefficient up to null sets. -/
theorem isCoarseGrainedMatrix_congr_ae {U : Set (PDE.Vec d)} (hU : MeasurableSet U)
    {c c' : PDE.Vec d → PDE.Mat d} (h : ∀ᵐ x ∂volume, x ∈ U → c x = c' x) {A : Mat2 d}
    (hA : IsCoarseGrainedMatrix U c A) : IsCoarseGrainedMatrix U c' A := by
  refine ⟨hA.1, fun p q => ?_⟩
  have hE (X Y : PDE.Vec d → PDE.Vec d) : cgEnergy U c X Y = cgEnergy U c' X Y := by
    unfold cgEnergy
    apply setAverage_congr_fun hU
    exact h.mono fun x hx hxU => by rw [hx hxU]
  simpa only [← hE] using hA.2 p q

/-- The quadratic form of a mean matrix is the mean of the quadratic forms. -/
theorem quadratic_of_isMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → Mat2 d} (hInt : ∀ i j, Integrable (fun ω => A ω i j) P) (v : Vec2 d) :
    Integrable (fun ω => v ⬝ᵥ A ω *ᵥ v) P ∧
      v ⬝ᵥ (Matrix.of fun i j => ∫ ω, A ω i j ∂P) *ᵥ v = ∫ ω, v ⬝ᵥ A ω *ᵥ v ∂P := by
  refine ⟨?_, quadratic_expectedMatrix A hInt v⟩
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hInt i j).mul_const (v j)).const_mul (v i)

section

variable {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → PDE.Vec d → PDE.Mat d}
  {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {run : Run d} {n : ℕ}

/-- The cube of side `r_n 3^i` centred at an integer point is tiled by `r_n`-cubes (or, more
generally, cubes of side `r_n 3^k`) with integer centres, and the mean over the parent is bounded
by the good-event bound on the tiles (Section 10, first display). -/
theorem stage_mean_upper (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hEnv : IsRandomEnvironment a bs)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ω, InRealizationSpace p.Lam ω → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R) (stageCoeff p run n x R ω) A →
        LoewnerLE A (B • Construction.bSigma (run.sigma n)))
    (hglue : ∀ ω, InRealizationSpace p.Lam ω → ∀ (y : PDE.Vec d) (L R : ℝ), 0 < L →
      p.S.r n ≤ R → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → PDE.Vec d),
      (∀ i, cube (z i) R ⊆ cube y L) →
      Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)) →
      volume (cube y L \ ⋃ i, cube (z i) R) = 0 →
      ∃ (c : PDE.Vec d → PDE.Mat d) (A B' : Mat2 d),
        (∀ i, EqOn (stageCoeff p run n (z i) R ω) c (cube (z i) R)) ∧
        IsCGData (cube y L) (stageCoeff p run n y L ω) ∧ IsCGData (cube y L) c ∧
        IsCoarseGrainedMatrix (cube y L) (stageCoeff p run n y L ω) A ∧
        IsCoarseGrainedMatrix (cube y L) c B' ∧
        ∀ v : Vec2 d, |v ⬝ᵥ (A - B') *ᵥ v| ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) *
          (v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v))
    (w : Fin d → ℤ) (k : ℕ) {Y : Mat2 d}
    (hY : IsMeanCoarseGrained P (cube (latticePoint w) (p.S.r n * 3 ^ k))
      (fun ω => stageCoeff p run n (latticePoint w) (p.S.r n * 3 ^ k) (realize a bs ω)) Y) :
    LoewnerLE Y ((1 + (p.S.eps n + B * Real.exp (-(p.S.m n : ℝ) ^ 2) +
      p.S.r n ^ (-(1.6 * p.K.tau p.α)))) • Construction.bSigma (run.sigma n)) := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  obtain ⟨q, hq⟩ : ∃ q, (3 : ℕ) ^ k = 2 * q + 1 :=
    (show Odd ((3 : ℕ) ^ k) from (show Odd (3 : ℕ) by decide).pow)
  have hqR : ((2 * q + 1 : ℕ) : ℝ) * p.S.r n = p.S.r n * 3 ^ k := by
    rw [← hq, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨L, hL⟩ : ∃ L, L = p.S.r n * 3 ^ k := ⟨_, rfl⟩
  rw [← hL] at hqR hY
  have hLpos : 0 < L := by rw [hL]; positivity
  let zt (i : Fin d → Fin (2 * q + 1)) := DriftLimit.tileCenter w (p.S.m n) q i
  have hzt (i) : childCenter (latticePoint w) (p.S.r n) q i = latticePoint (zt i) :=
    childCenter_latticePoint w (p.S.m n) q i
  obtain ⟨hsub, hdisj, hfull⟩ := child_grid_tiles (latticePoint w) hr q
  simp only [hzt, hqR] at hsub hdisj hfull
  let V : (Fin d → Fin (2 * q + 1)) → Set (PDE.Vec d) := fun i => cube (latticePoint (zt i))
    (p.S.r n)
  have hVo : ∀ i, IsOpen (V i) := fun i => Foundations.PoincareForms.isOpen_cube _ _
  have hWb : Bornology.IsBounded (cube (latticePoint w) L) :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube _ _).isBoundedDomain.isBounded
  let wt : (Fin d → Fin (2 * q + 1)) → ℝ := fun i =>
    volume.real (V i) / volume.real (cube (latticePoint w) L)
  have hw0 : ∀ i, 0 ≤ wt i := fun i => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hw1 : ∑ i, wt i ≤ 1 := tile_weights_le_one hVo hsub hdisj hWb
  obtain ⟨A, hA, hInt, rfl⟩ := hY
  have h := mean_upper_of_tiles hEnv hInd hReal zt wt hw0 hw1 (Bf := B)
    (δ := p.S.r n ^ (-(1.6 * p.K.tau p.α))) hB0
    (fun ω hω i => isCGData_cubeCoeff_of_induction hRun hInd hLam hω (latticePoint (zt i))
      (p.S.r n))
    (fun ω hω i A hA => hB ω hω (latticePoint (zt i)) (p.S.r n) hr A hA)
    (W := cube (latticePoint w) L) (A := A) hA hInt ?_
  · have e : (1 : ℝ) + (p.S.eps n + B * Real.exp (-(p.S.m n : ℝ) ^ 2) +
        p.S.r n ^ (-(1.6 * p.K.tau p.α))) =
        1 + p.S.eps n + B * Real.exp (-(p.S.m n : ℝ) ^ 2) +
          p.S.r n ^ (-(1.6 * p.K.tau p.α)) := by ring
    rw [e]
    exact h
  · intro ω hω A' As hA' hAs v
    obtain ⟨c, A'', B', hmatch, _, hcc, hA'', hB', hcmp⟩ := hglue ω hω (latticePoint w) L
      (p.S.r n) hLpos le_rfl (fun i => latticePoint (zt i)) hsub hdisj hfull
    exact parent_le_weighted_tiles hVo hsub hdisj hfull hmatch hcc hA' hA'' hB' hAs hcmp v

/-- `E A_{R 3^j} ≤ E A_R + r_n^{-1.6τ} B_{σ_n}` for `R = r_n 3^i` and integer-centred cubes
(Section 10, the second display of Step 2). -/
theorem stage_mean_le_child_mean (hRun : IsRunUpTo p kit P (realize a bs) run n)
    (hInd : InductionHypothesis p kit P (realize a bs) run n) (hLam : 1 ≤ p.Lam)
    (hEnv : IsRandomEnvironment a bs) (hSt : Stationarity P a bs)
    (hmeas : ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ hData : (∀ ω : RealSpace d p.Lam, IsCGData (cube x R) (stageCoeff p run n x R ω.val)),
      Measurable[realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube x R))]
        (fun ω : RealSpace d p.Lam => coarseGrainedMatrix (cube x R)
          (stageCoeff p run n x R ω.val) (hData ω)))
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ω, InRealizationSpace p.Lam ω → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R) (stageCoeff p run n x R ω) A →
        LoewnerLE A (B • Construction.bSigma (run.sigma n)))
    (hglue : ∀ ω, InRealizationSpace p.Lam ω → ∀ (y : PDE.Vec d) (L R : ℝ), 0 < L →
      p.S.r n ≤ R → ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → PDE.Vec d),
      (∀ i, cube (z i) R ⊆ cube y L) →
      Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)) →
      volume (cube y L \ ⋃ i, cube (z i) R) = 0 →
      ∃ (c : PDE.Vec d → PDE.Mat d) (A B' : Mat2 d),
        (∀ i, EqOn (stageCoeff p run n (z i) R ω) c (cube (z i) R)) ∧
        IsCGData (cube y L) (stageCoeff p run n y L ω) ∧ IsCGData (cube y L) c ∧
        IsCoarseGrainedMatrix (cube y L) (stageCoeff p run n y L ω) A ∧
        IsCoarseGrainedMatrix (cube y L) c B' ∧
        ∀ v : Vec2 d, |v ⬝ᵥ (A - B') *ᵥ v| ≤ p.S.r n ^ (-(1.6 * p.K.tau p.α)) *
          (v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v))
    (w : Fin d → ℤ) (i j : ℕ) {Y Yc : Mat2 d}
    (hY : IsMeanCoarseGrained P (cube (latticePoint w) (p.S.r n * 3 ^ (i + j)))
      (fun ω => stageCoeff p run n (latticePoint w) (p.S.r n * 3 ^ (i + j)) (realize a bs ω)) Y)
    (hYc : IsMeanCoarseGrained P (cube (latticePoint w) (p.S.r n * 3 ^ i))
      (fun ω => stageCoeff p run n (latticePoint w) (p.S.r n * 3 ^ i) (realize a bs ω)) Yc) :
    LoewnerLE Y (Yc + p.S.r n ^ (-(1.6 * p.K.tau p.α)) •
      Construction.bSigma (run.sigma n)) := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  obtain ⟨q, hq⟩ : ∃ q, (3 : ℕ) ^ j = 2 * q + 1 :=
    (show Odd ((3 : ℕ) ^ j) from (show Odd (3 : ℕ) by decide).pow)
  obtain ⟨R, hRdef⟩ : ∃ R, R = p.S.r n * 3 ^ i := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = p.S.r n * 3 ^ (i + j) := ⟨_, rfl⟩
  rw [← hRdef] at hYc
  rw [← hLdef] at hY
  have hR : 0 < R := by rw [hRdef]; positivity
  have hrR : p.S.r n ≤ R := by
    rw [hRdef]
    exact le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))
  have hqR : ((2 * q + 1 : ℕ) : ℝ) * R = L := by
    rw [← hq, hRdef, hLdef, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    ring
  have hLpos : 0 < L := by rw [hLdef]; positivity
  let zt (k : Fin d → Fin (2 * q + 1)) := DriftLimit.tileCenter w (p.S.m n + i) q k
  have hRm : R = (3 : ℝ) ^ (p.S.m n + i) := by
    rw [hRdef, pow_add]
    rfl
  have hzt (k) : childCenter (latticePoint w) R q k = latticePoint (zt k) := by
    rw [hRm]
    exact childCenter_latticePoint w (p.S.m n + i) q k
  obtain ⟨hsub, hdisj, hfull⟩ := child_grid_tiles (latticePoint w) hR q
  simp only [hzt, hqR] at hsub hdisj hfull
  let V : (Fin d → Fin (2 * q + 1)) → Set (PDE.Vec d) := fun k => cube (latticePoint (zt k)) R
  have hVo : ∀ k, IsOpen (V k) := fun k => Foundations.PoincareForms.isOpen_cube _ _
  have hWb : Bornology.IsBounded (cube (latticePoint w) L) :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube _ _).isBoundedDomain.isBounded
  let wt : (Fin d → Fin (2 * q + 1)) → ℝ := fun k =>
    volume.real (V k) / volume.real (cube (latticePoint w) L)
  have hw0 : ∀ k, 0 ≤ wt k := fun k => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hw1 : ∑ k, wt k ≤ 1 := tile_weights_le_one hVo hsub hdisj hWb
  -- the means of the children coincide with the central mean
  have hchild (k : Fin d → Fin (2 * q + 1)) : ∃ Ak : Ω → Mat2 d,
      (∀ᵐ ω ∂P, IsCoarseGrainedMatrix (cube (latticePoint (zt k)) R)
        (stageCoeff p run n (latticePoint (zt k)) R (realize a bs ω)) (Ak ω)) ∧
      (∀ a b, Integrable (fun ω => Ak ω a b) P) ∧
      Yc = Matrix.of fun a b => ∫ ω, Ak ω a b ∂P := by
    obtain ⟨Z, hZ⟩ := stage_mean_exists hRun hInd hLam hEnv hmeas hReal hB0 hB
      (latticePoint (zt k)) hR
    have hadd : latticePoint w + latticePoint (zt k - w) = latticePoint (zt k) := by
      funext a
      simp [latticePoint]
    have hsub' : latticePoint (zt k) + latticePoint (w - zt k) = latticePoint w := by
      funext a
      simp [latticePoint]
    have hshift := stage_mean_shift (p := p) (n := n) hRun hInd hLam hEnv hSt hmeas hReal
      (zt k - w) (latticePoint w) hR (Y := Z) (by rwa [hadd])
    have hZc : Z = Yc := stage_mean_unique hRun hInd hLam hReal hshift hYc
    subst hZc
    exact hZ
  choose Ak hAk hAkInt hAkY using hchild
  obtain ⟨A, hA, hInt, rfl⟩ := hY
  intro v
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨b, hb⟩ : ∃ b, b = v ⬝ᵥ Construction.bSigma (run.sigma n) *ᵥ v := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = p.S.r n ^ (-(1.6 * p.K.tau p.α)) := ⟨_, rfl⟩
  rw [← hb, ← hδ]
  have hpoint : ∀ᵐ ω ∂P, v ⬝ᵥ A ω *ᵥ v ≤ ∑ k, wt k * (v ⬝ᵥ Ak k ω *ᵥ v) + δ * b := by
    filter_upwards [hReal, hA, ae_all_iff.mpr hAk] with ω hω hMat hMats
    obtain ⟨c, A'', B', hmatch, _, hcc, hA'', hB', hcmp⟩ := hglue (realize a bs ω) hω
      (latticePoint w) L R hLpos hrR (fun k => latticePoint (zt k)) hsub hdisj hfull
    rw [hb, hδ]
    exact parent_le_weighted_tiles hVo hsub hdisj hfull hmatch hcc hMat hA'' hB' hMats hcmp v
  have hint (k) := (quadratic_of_isMean (hAkInt k) v).1
  have hsumint : Integrable (fun ω => ∑ k, wt k * (v ⬝ᵥ Ak k ω *ᵥ v)) P :=
    integrable_finsetSum _ fun k _ => (hint k).const_mul _
  have hrhs : Integrable (fun ω => ∑ k, wt k * (v ⬝ᵥ Ak k ω *ᵥ v) + δ * b) P :=
    hsumint.add (integrable_const _)
  have hmono := integral_mono_ae (quadratic_of_isMean hInt v).1 hrhs hpoint
  rw [← (quadratic_of_isMean hInt v).2, integral_add hsumint (integrable_const _),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun k _ => (hint k).const_mul _] at hmono
  have heq (k) : (∫ ω, wt k * (v ⬝ᵥ Ak k ω *ᵥ v) ∂P) = wt k * (v ⬝ᵥ Yc *ᵥ v) := by
    rw [integral_const_mul, ← (quadratic_of_isMean (hAkInt k) v).2, ← hAkY k]
  simp only [heq, ← Finset.sum_mul] at hmono
  have hnn : 0 ≤ v ⬝ᵥ Yc *ᵥ v :=
    stage_mean_quadratic_nonneg hRun hInd hLam hReal hYc v
  have hle : (∑ k, wt k) * (v ⬝ᵥ Yc *ᵥ v) ≤ v ⬝ᵥ Yc *ᵥ v := mul_le_of_le_one_left hnn hw1
  exact hmono.trans (add_le_add hle le_rfl)

end

end IsotropicDrift.Construction.ContrMean

end
