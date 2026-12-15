/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.RoughDrift.Exponents
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.DirichletCore.WeightedPiece
import IsotropicDrift.Foundations.DirichletCore.PieceNormSum
import IsotropicDrift.Foundations.DirichletCore.FillComponentGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Weighted Sobolev and Poincaré bounds over the good fill pieces

The paper, Section 15.
-/

public section

open Set Function MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ}
variable {H : Set (Label d)} {U : Set (Vec d)}

private theorem mem_component_plateau_of_mem_global {C : Set (Vec d)} {x y : Vec d}
    (hH : IsAdmissibleHierarchy p.S n H)
    (hC : C = connectedComponentIn (fillBalls H 3.6) x)
    (hy : y ∈ C) (h : y ∈ fillBalls H 3.20) :
    y ∈ fillBalls (labelsInside H 3.6 C) 3.20 := by
  obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp h
  have hb' : y ∈ eBall β.center (3.6 * (cRad d * β.radius)) :=
    (show vecEuclideanNorm (y - β.center) < _ from hb).trans
      (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))
  have hC' : connectedComponentIn (fillBalls H 3.6) y = C :=
    (connectedComponentIn_eq (hC ▸ hy)).symm.trans hC.symm
  exact mem_iUnion₂.mpr ⟨β, ⟨hβ, (ball_subset_component (by norm_num) hH hβ hb').trans hC'.le⟩, hb⟩

private theorem toReal_testExponent_ge_two (hd : 3 ≤ d) :
    (2 : ℝ) ≤ (testExponent d).toReal := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d : ℝ) - 1 := by linarith only [hd']
  rw [testExponent, ENNReal.toReal_ofReal (div_nonneg (by positivity) hd₀.le)]
  exact (le_div_iff₀ (by linarith only [hd'])).mpr (by ring_nf; linarith)

/-- Summing the local bounds on the pieces whose full components avoid the
closed exceptional set gives the two estimates at Section 15. -/
theorem exists_weighted_cutFill_good_pieces_bounds (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
      {U : Set (Vec d)}, IsAdmissibleHierarchy p.S n H → IsFillWindow U →
      Bornology.IsBounded U →
      ∀ {g : ℝ}, 0 ≤ g → g ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ g * (cRad d * γ.radius)) →
      ∀ {κ : KitConstants d} {kit : Kit d}, FillIISpec κ p kit.fillComp → κ.Standing p →
      ∀ (w : H1Function U),
      (∃ w₀ : H10Function U, w₀.toFun =ᵐ[volume.restrict U] w.toFun) →
      ∀ (tw : H1Function U), tw.toFun =ᵐ[volume.restrict U] cutFill kit H U w.toFun →
      ∀ (Z : Set (Vec d)) {r M L : ℝ}, 0 < r → 8 * uStar H U < r → 1 ≤ M → 1 ≤ L →
      κ.C ^ (n + 1) ≤ M →
      ∀ {a : Vec d → ℝ}, AEStronglyMeasurable a (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20), vecEuclideanNorm (w.grad x) ≤ 3 * |a x|) →
      (∀ᵐ x ∂volume.restrict (U \ Z), vecEuclideanNorm (w.grad x) ≤ L * |a x|) →
      let E := ⋃ (D : Set (Vec d)) (_ : ∃ x ∈ fillBalls H 3.6 ∩ U,
        D = connectedComponentIn (fillBalls H 3.6) x ∧ Disjoint D Z), U ∩ D
      eLpNorm (fun x => w.toFun x - tw.toFun x) (testExponent d) (volume.restrict E) ≤
          ENNReal.ofReal (C * M * L * Real.sqrt r) * eLpNorm a 2 (volume.restrict E) ∧
        eLpNorm (fun x => w.toFun x - tw.toFun x) 2 (volume.restrict E) ≤
          ENNReal.ofReal (C * M * L * r) * eLpNorm a 2 (volume.restrict E) := by
  classical
  obtain ⟨C, hC, hS⟩ := exists_weighted_cutFill_piece_bounds d hd
  refine ⟨C, hC, ?_⟩
  intro p n H U hH hU hUb g hg hg' hgap κ kit hfill hStanding w hw tw htw Z r M L hr hrad hM hL hk
    a ha hOff hFloor E
  let A := ⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y
  have hAb : Bornology.IsBounded A := by
    obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : Vec d)
    apply (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := R + 8 * uStar H U)).subset
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    have hxC := mem_connectedComponentIn hx.1
    have h := diameter_component_fill_le hH hg hg' hgap hx.1 ⟨x, hxC, hx.2⟩ y hyx x hxC
    have hdist : dist y x ≤ 8 * uStar H U := by
      rw [dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans h
    exact Metric.mem_closedBall.mpr ((dist_triangle y x 0).trans
      (by linarith only [hdist, Metric.mem_closedBall.mp (hR hx.2)]))
  let I := {D : Set (Vec d) | ∃ x ∈ fillBalls H 3.6 ∩ U,
    D = connectedComponentIn (fillBalls H 3.6) x ∧ Disjoint D Z}
  have hI : I.Finite := (finite_components_meeting (by norm_num) (by norm_num) hH hUb).subset
    fun _ ⟨x, hx, he, _⟩ => ⟨x, hx, he⟩
  let : Fintype I := hI.fintype
  let P (i : I) := U ∩ i.1
  have hE : E = ⋃ i, P i := by
    ext x
    exact ⟨fun hx => by obtain ⟨D, hD, hx⟩ := mem_iUnion₂.mp hx
                        exact mem_iUnion.mpr ⟨⟨D, hD⟩, hx⟩,
      fun hx => by obtain ⟨i, hi⟩ := mem_iUnion.mp hx
                   exact mem_iUnion₂.mpr ⟨i.1, i.2, hi⟩⟩
  have hPo (i : I) : IsOpen (P i) := by
    obtain ⟨x, _, he, _⟩ := i.2
    exact hU.1.inter (he.symm ▸ (isOpen_biUnion (fun β (_ : β ∈ H) =>
      isOpen_eBall β.center _)).connectedComponentIn)
  have hPU : (⋃ i, P i) ⊆ U := iUnion_subset fun _ => inter_subset_left
  have hDisj : Pairwise (Disjoint on P) := by
    intro i j hij
    apply disjoint_left.mpr
    intro y hyi hyj
    obtain ⟨x, _, hix, _⟩ := i.2
    obtain ⟨z, _, hjz, _⟩ := j.2
    exact hij (Subtype.ext (hix.trans ((connectedComponentIn_eq (hix ▸ hyi.2)).trans
      ((connectedComponentIn_eq (hjz ▸ hyj.2)).symm.trans hjz.symm))))
  have hloc (i : I) :
      eLpNorm (fun x => w.toFun x - tw.toFun x) (testExponent d) (volume.restrict (P i)) ≤
        ENNReal.ofReal (C * M * L * Real.sqrt r) * eLpNorm a 2 (volume.restrict (P i)) ∧
      eLpNorm (fun x => w.toFun x - tw.toFun x) 2 (volume.restrict (P i)) ≤
        ENNReal.ofReal (C * M * L * r) * eLpNorm a 2 (volume.restrict (P i)) := by
    obtain ⟨x, hx, he, hZ⟩ := i.2
    have heP : P i = U ∩ connectedComponentIn (fillBalls H 3.6) x :=
      congrArg (U ∩ ·) he
    rw [heP]
    have hxC := mem_connectedComponentIn hx.1
    refine hS hH hU hAb hfill hStanding w hw tw htw hx (o := x) hr hM hL ?_ hk ?_ ?_
    · intro y hy
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
      exact (diameter_component_fill_le hH hg hg' hgap hx.1 ⟨x, hxC, hx.2⟩
        y hy.2 x hxC).trans_lt hrad
    · refine ae_mono (Measure.restrict_mono_set volume ?_) hOff
      exact fun y hy => ⟨hy.1.1, fun h => hy.2 (mem_component_plateau_of_mem_global hH rfl hy.1.2 h)⟩
    · refine ae_mono (Measure.restrict_mono_set volume ?_) hFloor
      exact fun y hy => ⟨hy.1, fun h => disjoint_left.mp hZ (he.symm ▸ hy.2) h⟩
  rw [hE]
  have hq₀ : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hqp : (2 : ℝ≥0∞).toReal ≤ (testExponent d).toReal := by
    rw [ENNReal.toReal_ofNat]
    exact toReal_testExponent_ge_two hd
  have hmeas := (w.memL2.aestronglyMeasurable.sub tw.memL2.aestronglyMeasurable).mono_measure
    (Measure.restrict_mono_set volume hPU)
  have ha' := ha.mono_measure (Measure.restrict_mono_set volume hPU)
  exact ⟨eLpNorm_iUnion_le_of_local_bounds P (fun i => (hPo i).measurableSet)
      hDisj hq₀ hqp hmeas ha' (fun i => (hloc i).1),
    eLpNorm_iUnion_le_of_local_bounds P (fun i => (hPo i).measurableSet)
      hDisj hq₀ le_rfl hmeas ha' (fun i => (hloc i).2)⟩

end IsotropicDrift.Foundations.DirichletCore
