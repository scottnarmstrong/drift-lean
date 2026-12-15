/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Foundations.DirichletCore.WellPosed
public import IsotropicDrift.Foundations.DirichletCore.CutFillTrace
import IsotropicDrift.Foundations.DirichletCore.TraceComparison
import PDEFoundation.Sobolev.H1.Algebra

/-!
# The chain of comparison problems at the endgame trace

The paper, Section 15 (e.end.trace).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology
open IsotropicDrift.Construction IsotropicDrift.Foundations IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Proofs.Dirichlet

variable {d : ℕ}

private theorem zero_vecDot' (v : Vec d) : vecDot 0 v = 0 := by
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

private theorem isWeakSol_zero_flux_iff' {U : Set (Vec d)} {c : Vec d → Mat d}
    {b : Vec d → Vec d} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (u : H1Function U) :
    IsWeakSol U c b f 0 u ↔ IsWeakSolution U c b f u := by
  constructor
  · intro h φ
    obtain ⟨hA, hB, hEq⟩ := h φ
    exact ⟨hA, hB, integrableOn_mul_of_memL2On hf φ.toH1Function.memL2,
      by simpa only [Pi.zero_apply, zero_vecDot', integral_zero, add_zero] using hEq⟩
  · intro h φ
    obtain ⟨hA, hB, _, hEq⟩ := h φ
    exact ⟨hA, hB, by simpa only [Pi.zero_apply, zero_vecDot', integral_zero, add_zero] using hEq⟩

private theorem scalar_mat_apply (σ : ℝ) (v : Vec d) :
    matVecMul (σ • (1 : Mat d)) v = σ • v :=
  (Matrix.smul_mulVec _ _ _).trans (congrArg (σ • ·) (Matrix.one_mulVec _))

private theorem scalar_hM {U : Set (Vec d)} {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecEuclideanNorm (matVecMul ((fun _ => σ • (1 : Mat d)) x) v) ≤ σ * vecEuclideanNorm v :=
  Filter.Eventually.of_forall fun _ v => by
    rw [scalar_mat_apply, vecEuclideanNorm_smul, abs_of_pos hσ]

private theorem scalar_hEll {U : Set (Vec d)} {σ : ℝ} :
    ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      σ * vecNormSq v ≤ vecDot v (matVecMul ((fun _ => σ • (1 : Mat d)) x) v) :=
  Filter.Eventually.of_forall fun _ v => by
    rw [scalar_mat_apply]
    change σ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (σ • v)
    rw [dotProduct_smul, smul_eq_mul]

private theorem zero_drift_memLp {U : Set (Vec d)} :
    ∀ i : Fin d, MemLp (fun x => (0 : Vec d → Vec d) x i) (2 * d : ℕ) (volume.restrict U) :=
  fun _ => MemLp.zero

private theorem l2_bound {U : Set (Vec d)} (hfin : volume U ≠ ⊤) {f : Vec d → ℝ} {B : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U))
    (hB : ∀ᵐ x ∂volume.restrict U, |f x| ≤ B) :
    (eLpNorm f 2 (volume.restrict U)).toReal ≤ Real.sqrt (volume.real U) * B := by
  by_cases h0 : volume U = 0
  · have hr : volume.real U = 0 := by simp [Measure.real, h0]
    simp [Measure.restrict_eq_zero.mpr h0, hr]
  · have hne : (volume.restrict U) ≠ 0 := fun h => h0 (Measure.restrict_eq_zero.mp h)
    have : NeBot (ae (volume.restrict U)) := ae_neBot.mpr hne
    obtain ⟨x, hx⟩ := hB.exists
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hx
    have h := eLpNorm_le_of_ae_bound (p := 2) hf (C := B)
      (hB.mono fun x hx => by rwa [Real.norm_eq_abs])
    have hfin' : (volume.restrict U) univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal B ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (by simpa using hfin)) ENNReal.ofReal_ne_top
    refine (ENNReal.toReal_mono hfin' h).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hB0,
      Measure.restrict_apply_univ, Real.sqrt_eq_rpow]
    simp [Measure.real]

private theorem l2_tri {U : Set (Vec d)} {f g h : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hh : MemLp h 2 (volume.restrict U)) :
    (eLpNorm (fun x => f x - h x) 2 (volume.restrict U)).toReal ≤
      (eLpNorm (fun x => f x - g x) 2 (volume.restrict U)).toReal +
      (eLpNorm (fun x => g x - h x) 2 (volume.restrict U)).toReal := by
  have h1 : eLpNorm (fun x => f x - g x) 2 (volume.restrict U) ≠ ⊤ :=
    (hf.sub hg).eLpNorm_ne_top
  have h2 : eLpNorm (fun x => g x - h x) 2 (volume.restrict U) ≠ ⊤ :=
    (hg.sub hh).eLpNorm_ne_top
  have hle := eLpNorm_add_le (f := fun x => f x - g x) (g := fun x => g x - h x)
    (p := 2) (μ := volume.restrict U) (by norm_num)
  have hfun : (fun x => f x - h x) = (fun x => f x - g x) + fun x => g x - h x := by
    ext x; simp
  rw [hfun, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hle

/-- Solutions of the three comparison problems with prescribed lift `G`. -/
theorem exists_comparison_solutions (hd : 3 ≤ d) {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {c : Vec d → Mat d} {e : Vec d → Vec d}
    (hc : AEStronglyMeasurable c (volume.restrict U)) {κ0 M0 : ℝ} (hκ : 0 < κ0)
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ v, vecEuclideanNorm (matVecMul (c x) v) ≤
      M0 * vecEuclideanNorm v)
    (hEll : ∀ᵐ x ∂volume.restrict U, ∀ v, κ0 * vecNormSq v ≤ vecDot v (matVecMul (c x) v))
    (he : ∀ i : Fin d, MemLp (fun x => e x i) (2 * d : ℕ) (volume.restrict U))
    {σ : ℝ} (hσ : 0 < σ) {Fu Fw : Vec d → ℝ}
    (hFu : MemLp Fu 2 (volume.restrict U)) (hFw : MemLp Fw 2 (volume.restrict U))
    (G : H1Function U) :
    (∃ uG : H1Function U, SameTrace uG G ∧ IsWeakSolution U c e Fu uG) ∧
    (∃ V : H1Function U, SameTrace V G ∧ IsWeakSolution U c 0 Fw V) ∧
    (∃ wG : H1Function U, SameTrace wG G ∧
      IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 Fw wG) :=
  ⟨(uniquelySolvable_weakSolution hd hU hUb hc hκ hM hEll he hFu G).1,
    (uniquelySolvable_weakSolution hd hU hUb hc hκ hM hEll zero_drift_memLp hFw G).1,
    (uniquelySolvable_scalar_weakSolution hd hU hUb hσ hFw G).1⟩

/-- The cut-fill flattening `V♭ = G + T (V - G)` has an `H¹` function with exactly this
representative. -/
theorem exists_vflat {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S n H) {U : Set (Vec d)} (hWin : IsFillWindow U)
    (hAb : Bornology.IsBounded
      (⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x))
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (G V : H1Function U) (hVG : SameTrace V G) :
    ∃ Vflat : H1Function U, Vflat.toFun = fun x => G.toFun x +
      cutFill kit H U (fun y => V.toFun y - G.toFun y) x := by
  obtain ⟨v, hv, _⟩ := hVG
  obtain ⟨tw, htw⟩ := exists_h10_cutFill hH hWin hAb hfill hstanding (V - G)
    ⟨v, hv.mono fun _ hx => hx.symm⟩
  let S : H1Function U := G + tw.toH1Function
  have hae : S.toFun =ᵐ[volume.restrict U] fun x => G.toFun x +
      cutFill kit H U (fun y => V.toFun y - G.toFun y) x := by
    filter_upwards [htw] with x hx
    change G.toFun x + tw.toFun x = _
    rw [hx]
    rfl
  refine ⟨{ toFun := fun x => G.toFun x +
      cutFill kit H U (fun y => V.toFun y - G.toFun y) x
            grad := S.grad
            memL2 := MemLp.ae_eq hae S.memL2
            gradMemL2 := S.gradMemL2
            hasWeakGradient := ?_ }, rfl⟩
  intro i φ hφ hc hs
  refine Eq.trans (integral_congr_ae (g := fun x => S.toFun x * (fderiv ℝ φ x) (basisVec i))
    (hae.mono fun x hx => by simp only [← hx])) ?_
  exact S.hasWeakGradient i φ hφ hc hs

/-- The triangle inequality of e.end.trace (Section 15), unnormalized `L²(U)` norms. -/
theorem trace_triangle (hd : 3 ≤ d) {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {c : Vec d → Mat d} {e : Vec d → Vec d}
    (hc : AEStronglyMeasurable c (volume.restrict U)) {κ0 M0 : ℝ} (hκ : 0 < κ0)
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ v, vecEuclideanNorm (matVecMul (c x) v) ≤
      M0 * vecEuclideanNorm v)
    (hEll : ∀ᵐ x ∂volume.restrict U, ∀ v, κ0 * vecNormSq v ≤ vecDot v (matVecMul (c x) v))
    (he : ∀ i : Fin d, MemLp (fun x => e x i) (2 * d : ℕ) (volume.restrict U))
    {σ : ℝ} (hσ : 0 < σ) {Fu Fw : Vec d → ℝ}
    (hFu : MemLp Fu 2 (volume.restrict U)) (hFw : MemLp Fw 2 (volume.restrict U))
    {gt G u w uG wG V Vf : H1Function U}
    (hu : SameTrace u gt) (hw : SameTrace w gt) (huG : SameTrace uG G) (hwG : SameTrace wG G)
    (hueq : IsWeakSolution U c e Fu u) (huGeq : IsWeakSolution U c e Fu uG)
    (hweq : IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 Fw w)
    (hwGeq : IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 Fw wG)
    {B : ℝ} (hB : ∀ᵐ x ∂volume.restrict U, |gt.toFun x - G.toFun x| ≤ B) :
    (eLpNorm (fun x => u.toFun x - w.toFun x) 2 (volume.restrict U)).toReal ≤
      2 * Real.sqrt (volume.real U) * B +
      (eLpNorm (fun x => uG.toFun x - V.toFun x) 2 (volume.restrict U)).toReal +
      (eLpNorm (fun x => V.toFun x - Vf.toFun x) 2 (volume.restrict U)).toReal +
      (eLpNorm (fun x => Vf.toFun x - wG.toFun x) 2 (volume.restrict U)).toReal := by
  have hfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hzu := (isWeakSol_zero_flux_iff' hFu u).2 hueq
  have hzuG := (isWeakSol_zero_flux_iff' hFu uG).2 huGeq
  have hzw := (isWeakSol_zero_flux_iff' hFw w).2 hweq
  have hzwG := (isWeakSol_zero_flux_iff' hFw wG).2 hwGeq
  have h1 := ae_abs_sub_le_of_same_equation hd hU hUb hc hκ hM hEll he hzu hzuG hu huG hB
  have h2 := ae_abs_sub_le_of_same_equation hd hU hUb aestronglyMeasurable_const hσ
    (scalar_hM hσ) scalar_hEll zero_drift_memLp hzw hzwG hw hwG hB
  have b1 := l2_bound hfin (f := fun x => u.toFun x - uG.toFun x)
    (u.memL2.sub uG.memL2).aestronglyMeasurable h1
  have b2 := l2_bound hfin (f := fun x => wG.toFun x - w.toFun x)
    (wG.memL2.sub w.memL2).aestronglyMeasurable
    (h2.mono fun x hx => by rwa [abs_sub_comm])
  have t1 := l2_tri (U := U) u.memL2 uG.memL2 w.memL2
  have t2 := l2_tri (U := U) uG.memL2 V.memL2 w.memL2
  have t3 := l2_tri (U := U) V.memL2 Vf.memL2 w.memL2
  have t4 := l2_tri (U := U) Vf.memL2 wG.memL2 w.memL2
  linarith only [b1, b2, t1, t2, t3, t4]

end IsotropicDrift.Proofs.Dirichlet
