/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.RoughDrift.Exponents
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.DirichletCore.CutFillEnergy
import IsotropicDrift.Foundations.DirichletCore.CutFillSupport
import IsotropicDrift.Foundations.DirichletCore.GoodPieces
import IsotropicDrift.Foundations.DirichletCore.PieceSobolev
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Weighted Sobolev inequality from the cut fill

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

private theorem holder_on_cube_testExponent (hd : 3 ≤ d) (z : Vec d) {R : ℝ} (hR : 0 < R)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (cube z R))) :
    eLpNorm f 2 (volume.restrict (cube z R)) ≤
      ENNReal.ofReal (Real.sqrt R) * eLpNorm f (testExponent d) (volume.restrict (cube z R)) := by
  let U := cube z R
  let μ := volume.restrict U
  have hVol : μ univ = ENNReal.ofReal (R ^ d) := by
    change volume.restrict U univ = _
    rw [Measure.restrict_apply_univ, PoincareForms.volume_cube _ hR]
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PoincareForms.volume_cube_lt_top z hR).ne
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdd : 0 < (d : ℝ) - 1 := by linarith only [hd']
  have hq : (2 : ℝ≥0∞) ≤ testExponent d := by
    rw [testExponent, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hdd).mpr (by ring_nf; linarith))
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf
  have he : 1 / (2 : ℝ≥0∞).toReal - 1 / (testExponent d).toReal = 1 / (2 * (d : ℝ)) := by
    rw [testExponent, ENNReal.toReal_ofReal (div_nonneg (by positivity) hdd.le), ENNReal.toReal_ofNat]
    field_simp
    ring
  rw [hVol, he, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hR.le _) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hR.le, show (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 by
      field_simp, ← Real.sqrt_eq_rpow, mul_comm] at hh
  exact hh

/-- The weighted Sobolev inequality e.end.sob on a cube. The scalar a is
the magnitude of the weighted gradient, used only through the two
coefficient comparisons. The loss L satisfies L²r ≤ R. -/
theorem exists_weighted_cutFill_sobolev (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
      (z : Vec d) {R : ℝ}, 0 < R →
      let U := cube z R
      IsAdmissibleHierarchy p.S n H →
      Bornology.IsBounded
        (⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y) →
      ∀ {g : ℝ}, 0 ≤ g → g ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ g * (cRad d * γ.radius)) →
      ∀ {κ : KitConstants d} {kit : Kit d}, FillIISpec κ p kit.fillComp → κ.Standing p →
      ∀ (w : H10Function U) (Z : Set (Vec d)),
      (∀ x ∈ fillBalls H 3.6 ∩ U, ¬Disjoint (connectedComponentIn (fillBalls H 3.6) x) Z →
        w.toFun =ᵐ[volume.restrict (U ∩ connectedComponentIn (fillBalls H 3.6) x)] 0) →
      ∀ {r M L : ℝ}, 0 < r → 8 * uStar H U < r → 1 ≤ M → 1 ≤ L →
      κ.C ^ (n + 1) ≤ M → L ^ 2 * r ≤ R →
      ∀ {a : Vec d → ℝ}, AEStronglyMeasurable a (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20), vecEuclideanNorm (w.grad x) ≤ 3 * |a x|) →
      (∀ᵐ x ∂volume.restrict (U \ Z), vecEuclideanNorm (w.grad x) ≤ L * |a x|) →
      eLpNorm w.toFun 2 (volume.restrict U) ≤
          ENNReal.ofReal (Real.sqrt R) * eLpNorm w.toFun (testExponent d) (volume.restrict U) ∧
        eLpNorm w.toFun (testExponent d) (volume.restrict U) ≤
          ENNReal.ofReal (C * M * Real.sqrt R) * eLpNorm a 2 (volume.restrict U) := by
  obtain ⟨Cg, hCg, hg⟩ := exists_weighted_cutFill_good_pieces_bounds d hd
  obtain ⟨Cs, hCs, hs⟩ := exists_piece_sobolev_bounds d hd
  let A := Real.sqrt d + 1
  let C := Cg + 3 * Cs * Real.sqrt A
  have hA : 0 < A := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro p n H z R hR U hH hAb g hg₀ hg' hgap κ kit hfill hStanding w Z hzero
    r M L hr hrad hM hL hk hscale a ha hOff hFloor
  have hU := PoincareForms.isOpenBoundedConvexDomain_cube z R
  have hWin : IsFillWindow U := ⟨hU.isOpen, Or.inl ⟨z, R, hR, rfl⟩⟩
  have hw : ∃ w₀ : H10Function U, w₀.toFun =ᵐ[volume.restrict U] w.toH1Function.toFun :=
    ⟨w, Filter.EventuallyEq.rfl⟩
  obtain ⟨tw, htw, hTw⟩ := exists_h10_cutFill_weighted_gradient_le hH hWin hAb hfill hStanding
    w.toH1Function hw hM hk ha hOff
  let E := ⋃ (D : Set (Vec d)) (_ : ∃ x ∈ fillBalls H 3.6 ∩ U,
    D = connectedComponentIn (fillBalls H 3.6) x ∧ Disjoint D Z), U ∩ D
  have hEU : E ⊆ U := iUnion₂_subset fun _ _ => inter_subset_left
  let f := fun x => w.toFun x - tw.toFun x
  have hfE : eLpNorm f (testExponent d) (volume.restrict U) =
      eLpNorm f (testExponent d) (volume.restrict E) :=
    eLpNorm_cutFill_sub_eq_of_zero_on_bad_pieces hH hWin hU.isBoundedDomain.isBounded
      hAb hfill hStanding w.toH1Function hw tw.toH1Function htw Z hzero _
  have hGood := (hg hH hWin hU.isBoundedDomain.isBounded hg₀ hg' hgap hfill hStanding
    w.toH1Function hw tw.toH1Function htw Z hr hrad hM hL hk ha hOff hFloor).1
  have hLr : L * Real.sqrt r ≤ Real.sqrt R := by
    have h := Real.sqrt_le_sqrt hscale
    rwa [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq (zero_le_one.trans hL)] at h
  have hGbound : eLpNorm f (testExponent d) (volume.restrict U) ≤
      ENNReal.ofReal (Cg * M * Real.sqrt R) * eLpNorm a 2 (volume.restrict U) := by
    rw [hfE]
    refine hGood.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hEU)))
    rw [mul_assoc (Cg * M)]
    exact mul_le_mul_of_nonneg_left hLr (mul_nonneg hCg (zero_le_one.trans hM))
  have hBall : U ⊆ euclideanBall z (A * R) := by
    intro x hx
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hA hR)]
    exact (PoincareForms.hasEuclideanDiameterLE_cube z hR hx
      (PoincareForms.center_mem_cube z hR)).trans_lt (by dsimp only [A]; linarith only [hR])
  have hSB := (hs z (mul_pos hA hR) hU.isOpen hBall tw).1
  have hTbound : eLpNorm tw.toFun (testExponent d) (volume.restrict U) ≤
      ENNReal.ofReal ((3 * Cs * Real.sqrt A) * M * Real.sqrt R) * eLpNorm a 2 (volume.restrict U) := by
    refine hSB.trans ((mul_le_mul_right hTw _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul hA.le]
    congr 2
    ring
  refine ⟨holder_on_cube_testExponent hd z hR w.toH1Function.memL2.aestronglyMeasurable, ?_⟩
  have he : w.toFun = tw.toFun + f := by
    funext x
    change w.toFun x = tw.toFun x + (w.toFun x - tw.toFun x)
    ring
  rw [he]
  refine (eLpNorm_add_le (fact_testExponent hd).out).trans
    ((add_le_add hTbound hGbound).trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  dsimp only [C]
  ring

end IsotropicDrift.Foundations.DirichletCore
