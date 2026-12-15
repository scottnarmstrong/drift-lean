/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.RoughDrift.Exponents
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.DirichletCore.CutFillPiece
import IsotropicDrift.Foundations.DirichletCore.PieceSobolev
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Weighted estimates for the cut-fill discrepancy on one piece

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)}

private theorem vecLpNorm_sub_le {F G : Vec d → Vec d}
    (hF : MemVectorL2On U F) (hG : MemVectorL2On U G) :
    vecLpNorm 2 U (fun x => F x - G x) ≤ vecLpNorm 2 U F + vecLpNorm 2 U G := by
  let f := fun x => vecEuclideanNorm (F x)
  let g := fun x => vecEuclideanNorm (G x)
  have hsub : MemVectorL2On U (fun x => F x - G x) := fun i => (hF i).sub (hG i)
  refine (eLpNorm_mono_ae_real hsub.memLp_vecEuclideanNorm.aestronglyMeasurable
    (.of_forall fun x => ?_)).trans
    (eLpNorm_add_le (f := f) (g := g) (by norm_num))
  change |vecEuclideanNorm (F x - G x)| ≤ f x + g x
  rw [abs_of_nonneg (vecEuclideanNorm_nonneg _)]
  simpa only [f, g, sub_eq_add_neg, ← neg_one_smul ℝ (G x), vecEuclideanNorm_smul, abs_neg,
    abs_one, one_mul] using vecEuclideanNorm_add_le (F x) (-G x)

private theorem vecLpNorm_le_mul {F : Vec d → Vec d} {a : Vec d → ℝ} {M : ℝ}
    (hF : MemVectorL2On U F) (ha : ∀ᵐ x ∂volume.restrict U,
      vecEuclideanNorm (F x) ≤ M * |a x|) :
    vecLpNorm 2 U F ≤ ENNReal.ofReal M * eLpNorm a 2 (volume.restrict U) := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF.memLp_vecEuclideanNorm.aestronglyMeasurable
  simpa only [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)] using ha

/-- On one piece away from the exceptional cover, the raw discrepancy
norms have gain r^{1/2} and r, where r is any enclosing ball radius.
The loss L is the reciprocal square root of the local lower bound. -/
theorem exists_weighted_cutFill_piece_bounds (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
      {U : Set (Vec d)}, IsAdmissibleHierarchy p.S n H → IsFillWindow U →
      Bornology.IsBounded
        (⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y) →
      ∀ {κ : KitConstants d} {kit : Kit d}, FillIISpec κ p kit.fillComp → κ.Standing p →
      ∀ (w : H1Function U),
      (∃ w₀ : H10Function U, w₀.toFun =ᵐ[volume.restrict U] w.toFun) →
      ∀ (tw : H1Function U), tw.toFun =ᵐ[volume.restrict U] cutFill kit H U w.toFun →
      ∀ {x : Vec d}, x ∈ fillBalls H 3.6 ∩ U →
      let P := U ∩ connectedComponentIn (fillBalls H 3.6) x
      let I := labelsInside H 3.6 (connectedComponentIn (fillBalls H 3.6) x)
      ∀ {o : Vec d} {r M L : ℝ}, 0 < r → 1 ≤ M → 1 ≤ L →
      P ⊆ euclideanBall o r → κ.C ^ (n + 1) ≤ M →
      ∀ {a : Vec d → ℝ},
      (∀ᵐ y ∂volume.restrict (P \ fillBalls I 3.20), vecEuclideanNorm (w.grad y) ≤ 3 * |a y|) →
      (∀ᵐ y ∂volume.restrict P, vecEuclideanNorm (w.grad y) ≤ L * |a y|) →
      eLpNorm (fun y => w.toFun y - tw.toFun y) (testExponent d) (volume.restrict P) ≤
          ENNReal.ofReal (C * M * L * Real.sqrt r) * eLpNorm a 2 (volume.restrict P) ∧
        eLpNorm (fun y => w.toFun y - tw.toFun y) 2 (volume.restrict P) ≤
          ENNReal.ofReal (C * M * L * r) * eLpNorm a 2 (volume.restrict P) := by
  obtain ⟨C₀, hC₀, hS⟩ := exists_piece_sobolev_bounds d hd
  refine ⟨4 * C₀, mul_nonneg (by norm_num) hC₀, ?_⟩
  intro p n H U hH hU hAb κ kit hfill hStanding w hw tw htw x hx P I o r M L hr hM hL hBall
    hk a hOff hFloor
  have hPU : P ⊆ U := inter_subset_left
  have hPo : IsOpen P := hU.1.inter ((isOpen_biUnion fun β (_ : β ∈ H) =>
    ConstitutiveCore.isOpen_eBall β.center _).connectedComponentIn)
  have hwP : MemVectorL2On P w.grad := fun i =>
    (w.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hPU)
  have htwP : MemVectorL2On P tw.grad := fun i =>
    (tw.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hPU)
  obtain ⟨⟨v, hval, hgrad⟩, hTw, _⟩ :=
    cutFill_on_piece hH hU hAb hfill hStanding w hw tw htw hx
  have hsub := eLpNorm_mono_measure a (p := 2)
    (Measure.restrict_mono_set volume (sdiff_subset (s := P) (t := fillBalls I 3.20)))
  have hTw' : vecLpNorm 2 P tw.grad ≤ ENNReal.ofReal M *
      (ENNReal.ofReal 3 * eLpNorm a 2 (volume.restrict P)) := by
    refine hTw.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hk) ?_)
    exact (vecLpNorm_le_mul (fun i => (hwP i).mono_measure
      (Measure.restrict_mono_set volume sdiff_subset)) hOff).trans
      (mul_le_mul_right hsub _)
  have hW := vecLpNorm_le_mul hwP hFloor
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hDv : vecLpNorm 2 P v.grad ≤ ENNReal.ofReal (4 * M * L) *
      eLpNorm a 2 (volume.restrict P) := by
    change eLpNorm (fun y => vecEuclideanNorm (v.grad y)) 2 (volume.restrict P) ≤ _
    rw [eLpNorm_congr_ae (hgrad.mono fun _ hy => congrArg vecEuclideanNorm hy)]
    refine (vecLpNorm_sub_le hwP htwP).trans ((add_le_add hW hTw').trans ?_)
    rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul hM₀,
      ← ENNReal.ofReal_add hL₀ (by positivity)]
    apply mul_le_mul_left (ENNReal.ofReal_le_ofReal _) _
    have h₁ := mul_le_mul_of_nonneg_left hL (show 0 ≤ 3 * M by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hM hL₀
    linarith only [h₁, h₂]
  obtain ⟨hq, h₂⟩ := hS o hr hPo hBall v
  constructor
  · rw [← eLpNorm_congr_ae hval]
    refine hq.trans ((mul_le_mul_right hDv _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  · rw [← eLpNorm_congr_ae hval]
    refine h₂.trans ((mul_le_mul_right hDv _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring

end IsotropicDrift.Foundations.DirichletCore
