/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDSymm.Fold
public import IsotropicDrift.Proofs.UpdateDSymm.FillGeom
public import IsotropicDrift.Construction.KitSpec
import IsotropicDrift.Foundations.ConstitutiveCore.FillPlateau
import IsotropicDrift.Foundations.ConstitutiveCore.AffineReflection
import IsotropicDrift.Foundations.DirichletCore.FillValueBounds
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.UpdateCells.FreeFill
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.H1.Algebra

/-!
# The free fill of a coordinate moves with the realization (Section 11)

`freeFill_move`: for the labels `H` and the labels `T H` moved by a motion `T : y ↦ O y + z`, the free
fill of the coordinate `y ↦ y_{σ j}` (`σ` the permutation of `O`) on the moved cube satisfies
`G'(T y) = ± G(y) + z_{σ j}` for almost every `y`, where `G` is the free fill of `y ↦ y_j`, and `±` is the
sign of the coordinate that `O` reverses. The inputs are the covariance, the linearity and the range
bound of the component fill `Φ_D` of `p.fill(ii)` (`FillIISpec`), the invariance `foldCube_move` of the
reflection and the invariance of the component domains. The constants are handled by the range bound
(clause (c) of `p.fill(ii)`) for a nonempty whole component.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.UpdateCovariance

variable {d : ℕ}

/-- The data of the component fill at a cube: openness, the tripled cube, `FillHypII`. -/
private theorem fill_data {p : ConstructionParams d} {n : ℕ}
    {H : Set (Label d)} (hH : IsAdmissibleHierarchy p.S n H) {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ β' ∈ H, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    {c : Vec d} {L : ℝ} (hL : 0 < L) (hsize : 8 * uStar H (cube c L) ≤ L) :
    IsOpen (fillComponents H (cube c L)) ∧ fillComponents H (cube c L) ⊆ cube c (3 * L) ∧
      FillHypII p n (labelsInside H 3.6 (fillComponents H (cube c L)))
        (fillComponents H (cube c L)) ∧
      fillComponents H (cube c L) =
        fillBalls (labelsInside H 3.6 (fillComponents H (cube c L))) 3.6 := by
  have hU : IsOpen (cube c L) := Foundations.PoincareForms.isOpen_cube c L
  have hUb :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube c L).isBoundedDomain.isBounded
  have hfin := finite_labelsInside_fillComponents hH hUb hγ hγ' hgap
  exact ⟨isOpen_fillComponents, fillComponents_subset_tripled hH hγ hγ' hgap hsize,
    (fillHypII_fillComponents hH ⟨hU, Or.inl ⟨c, L, hL, rfl⟩⟩ hfin).1,
    (fillBalls_labelsInside_fillComponents hH).symm⟩

/-- The reflected coordinate is an `H¹` function on the component union. -/
private theorem exists_datum {c : Vec d} {L : ℝ} (hL : 0 < L) {A : Set (Vec d)} (hA : IsOpen A)
    (hA3 : A ⊆ cube c (3 * L)) (i : Fin d) :
    ∃ w : H1Function A, w.toFun = fun x => foldCube c L x i := by
  obtain ⟨w, hw, -⟩ := exists_h1_reflected_linear_datum c hL (basisVec i)
  refine ⟨w.restrict hA hA3, ?_⟩
  rw [H1Function.restrict_toFun, hw, IsotropicDrift.UpdateCells.vecDot_basisVec_eq]

/-- The coordinate of a moved point. -/
private theorem datum_move (g : UpdCovMotion d) {c : Vec d} {L : ℝ} (hL : 0 < L) (j : Fin d)
    (y : Vec d) :
    foldCube (g.T c) L (g.T y) (g.perm j) =
      (g.z (g.perm j) : ℝ) + g.sgn j * foldCube c L y j := by
  rw [g.foldCube_move c hL y, g.coord_T]
  ring

open IsotropicDrift.Foundations.DirichletCore in
/-- The component fill of the moved datum, almost everywhere on the moved component union. -/
private theorem fillComp_move_core [Nonempty (Fin d)] {κ : KitConstants d}
    {p : ConstructionParams d} {kit : Kit d} {n : ℕ} (hstand : κ.Standing p)
    (hfill : FillIISpec κ p kit.fillComp) (g : UpdCovMotion d) {c : Vec d} {L : ℝ} (hL : 0 < L)
    {A A' : Set (Vec d)} {I I' : Set (Label d)} (hyp : FillHypII p n I A)
    (hyp' : FillHypII p n I' A') (hAeq' : A' = fillBalls I' 3.6) (hAo : IsOpen A)
    (hAo' : IsOpen A') (hA3 : A ⊆ cube c (3 * L)) (hA3' : A' ⊆ cube (g.T c) (3 * L))
    (hA' : A' = g.T '' A) (hI' : I' = g.lab '' I) (j : Fin d) :
    ∀ᵐ y ∂(volume.restrict A),
      kit.fillComp I' A' (fun y' => foldCube (g.T c) L y' (g.perm j)) (g.T y) =
        (g.z (g.perm j) : ℝ) + g.sgn j * kit.fillComp I A (fun y' => foldCube c L y' j) y := by
  classical
  by_cases hne : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [Measure.restrict_empty, ae_zero, Filter.eventually_bot]
  have hne' : A'.Nonempty := hA' ▸ hne.image _
  obtain ⟨w, hw⟩ := exists_datum hL hAo hA3 j
  obtain ⟨w', hw'⟩ := exists_datum hL hAo' hA3' (g.perm j)
  have hbdd : Bornology.IsBounded A' :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube (g.T c) (3 * L)).isBoundedDomain.isBounded.subset hA3'
  have : IsFiniteMeasure (volumeOn A') := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbdd.measure_lt_top⟩
  set σ := g.sgn j with hσdef
  set c0 : ℝ := (g.z (g.perm j) : ℝ) with hc0
  have hσ : σ * σ = 1 := g.sgn_mul_self j
  let wK : H1Function A' := σ • (w' - H1Function.const c0)
  have hwK : wK.toFun = fun x => σ * (w'.toFun x - c0) := by
    funext x
    simp only [wK, H1Function.smul_toFun, H1Function.sub_toFun]
    rfl
  have hrel : ∀ y, w'.toFun (g.T y) = c0 + σ * w.toFun y := fun y => by
    rw [hw', hw]
    exact datum_move g hL j y
  have hK : wK.toFun = actScalar g.O g.z w.toFun := by
    refine g.funext_T fun y => ?_
    rw [hwK, g.actScalar_T]
    simp only [hrel]
    linear_combination (w.toFun y) * hσ
  have hw'eq : w'.toFun = fun x => (H1Function.const c0 : H1Function A') x + σ * wK.toFun x := by
    funext x
    rw [hwK]
    change w'.toFun x = c0 + σ * (σ * (w'.toFun x - c0))
    linear_combination (c0 - w'.toFun x) * hσ
  have hcov := (hfill hstand n I A hyp).2.1 g.O g.signed g.z w
  have e1 : (actPoint g.O g.z : Vec d → Vec d) = g.T := funext fun x => (g.T_apply x).symm
  have e2 : (Label.act g.O g.z : Label d → Label d) = g.lab := g.lab_eq_act.symm
  rw [e1, e2, ← hA', ← hI', ← hK] at hcov
  have hlin := ((hfill hstand n I' A' hyp').1 (H1Function.const c0) wK σ)
  have hconst := fillComp_ae_between_of_whole hyp' hAeq' hne' hfill hstand
    (H1Function.const c0) (a := c0) (b := c0) (Filter.Eventually.of_forall fun x => ⟨le_rfl, le_rfl⟩)
  have key : ∀ᵐ x ∂(volume.restrict A'), kit.fillComp I' A' w'.toFun x =
      c0 + σ * actScalar g.O g.z (kit.fillComp I A w.toFun) x := by
    filter_upwards [hlin, hconst, hcov] with x h1 h2 h3
    rw [hw'eq, h1, le_antisymm h2.2 h2.1]
    rw [h3]
  rw [show (volume : Measure (Vec d)).restrict A' = volume.restrict (g.T '' A) by rw [hA']] at key
  have hy := (g.ae_restrict_iff A _).mp key
  rw [hw', hw] at hy
  filter_upwards [hy] with y hy
  rw [hy, g.actScalar_T]

/-- **The free fill of a coordinate moves with the realization** (Section 11). -/
theorem freeFill_move [Nonempty (Fin d)] {κ : KitConstants d} {p : ConstructionParams d}
    {kit : Kit d} {n : ℕ} (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (g : UpdCovMotion d) {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S n H) (hH' : IsAdmissibleHierarchy p.S n (g.lab '' H))
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ β' ∈ H, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    (hgap' : ∀ β ∈ g.lab '' H, ∀ β' ∈ g.lab '' H, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    {c : Vec d} {L : ℝ} (hL : 0 < L) (hsize : 8 * uStar H (cube c L) ≤ L)
    (hsize' : 8 * uStar (g.lab '' H) (cube (g.T c) L) ≤ L) (j : Fin d) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      freeFill kit (g.lab '' H) (g.T c) L (fun y' => y' (g.perm j)) (g.T y) =
        g.sgn j * freeFill kit H c L (fun y' => y' j) y + (g.z (g.perm j) : ℝ) := by
  classical
  obtain ⟨hAo, hA3, hyp, hAeq⟩ := fill_data (p := p) hH hγ hγ' hgap hL hsize
  obtain ⟨hAo', hA3', hyp', hAeq'⟩ := fill_data (p := p) hH' hγ hγ' hgap' hL hsize'
  have hcube : cube (g.T c) L = g.T '' cube c L := (g.image_cube c L).symm
  have hA' : fillComponents (g.lab '' H) (cube (g.T c) L) =
      g.T '' fillComponents H (cube c L) := by
    rw [hcube, g.fillComponents_lab]
  have hI' : labelsInside (g.lab '' H) 3.6 (fillComponents (g.lab '' H) (cube (g.T c) L)) =
      g.lab '' labelsInside H 3.6 (fillComponents H (cube c L)) := by
    rw [hA', g.labelsInside_lab]
  have hcore := fillComp_move_core (kit := kit) hstand hfill g hL hyp hyp' hAeq' hAo hAo' hA3 hA3'
    hA' hI' j
  have hmeas : MeasurableSet (fillComponents H (cube c L)) := hAo.measurableSet
  have hae := (ae_restrict_iff' hmeas).mp hcore
  filter_upwards [hae] with y hy
  by_cases hyA : y ∈ fillComponents H (cube c L)
  · have hyA' : g.T y ∈ fillComponents (g.lab '' H) (cube (g.T c) L) := by
      rw [hA']
      exact g.mem_image_T.mpr hyA
    have f1 : freeFill kit (g.lab '' H) (g.T c) L (fun y' => y' (g.perm j)) (g.T y) =
        kit.fillComp (labelsInside (g.lab '' H) 3.6 (fillComponents (g.lab '' H) (cube (g.T c) L)))
          (fillComponents (g.lab '' H) (cube (g.T c) L))
          (fun y' => foldCube (g.T c) L y' (g.perm j)) (g.T y) := ite_eq_left hyA'
    have f2 : freeFill kit H c L (fun y' => y' j) y =
        kit.fillComp (labelsInside H 3.6 (fillComponents H (cube c L)))
          (fillComponents H (cube c L)) (fun y' => foldCube c L y' j) y := ite_eq_left hyA
    rw [f1, f2, hy hyA]
    ring
  · have hyA' : g.T y ∉ fillComponents (g.lab '' H) (cube (g.T c) L) := by
      rw [hA']
      exact fun h => hyA (g.mem_image_T.mp h)
    have f1 : freeFill kit (g.lab '' H) (g.T c) L (fun y' => y' (g.perm j)) (g.T y) =
        g.T y (g.perm j) := ite_eq_right hyA'
    have f2 : freeFill kit H c L (fun y' => y' j) y = y j := ite_eq_right hyA
    rw [f1, f2, g.coord_T]

end IsotropicDrift.UpdateCovariance

end
