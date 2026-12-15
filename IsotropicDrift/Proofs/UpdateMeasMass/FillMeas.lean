/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMeasMass.FillArea
public import IsotropicDrift.Proofs.UpdateMeasMass.FillLocal
public import IsotropicDrift.Proofs.UpdateMeasurable.KitBridge
public import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Proofs.UpdateMeasurable.LabelsConfig
import IsotropicDrift.Proofs.UpdateMeasurable.DataFields
import IsotropicDrift.Proofs.UpdateMeasGeometry.Listing
import IsotropicDrift.Foundations.ConstitutiveCore.FillPlateau
import IsotropicDrift.Foundations.ConstitutiveCore.AffineReflection
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The free fill of a random hierarchy is a measurable random field (Section 11)

For a random hierarchy `H` listed measurably, the free fill `G = freeFill kit H c L g` of the
coordinate function `g(x) = x_j` on a fixed cube is a measurable random field: on the random
component union `A` it is the component fill `Φ_D` of the reflected datum, which is Borel in the
labels `I` of `A` by `FillBorelSpec` (Section 8), and off `A` it is `g`.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore
open IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.UpdateMeasMass

open IsotropicDrift.Proofs.UpdateMeasGeometry IsotropicDrift.Proofs.UpdateMeasurable

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

theorem vecDot_basisVec_eq' (j : Fin d) : vecDot (basisVec j) = fun y => y j := by
  funext y
  simp [vecDot, basisVec, Pi.single_apply]

/-- **The free fill of a coordinate function on a random hierarchy is a measurable random
field** (Section 11). -/
theorem measField_freeFill {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {N : ℕ}
    (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hbor : FillBorelSpec p kit.fillPhi kit.fillL kit.fillLAdj kit.fillComp)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    {H : Ω → Set (Label d)} (hlist : HasMeasListing H)
    (hH : ∀ ω, IsAdmissibleHierarchy p.S N (H ω))
    (hgap : ∀ ω, ∀ β ∈ H ω, ∀ β' ∈ H ω, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    {c : Vec d} {L : ℝ} (hL : 0 < L) (hsize : ∀ ω, 8 * uStar (H ω) (cube c L) ≤ L) (j : Fin d) :
    MeasField (fun ω x => freeFill kit (H ω) c L (fun y => y j) x) := by
  classical
  let U : Set (Vec d) := cube c L
  have hU : IsOpen U := Foundations.PoincareForms.isOpen_cube c L
  have hUb := (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube c L).isBoundedDomain.isBounded
  let A : Ω → Set (Vec d) := fun ω => fillComponents (H ω) U
  let I : Ω → Set (Label d) := fun ω => labelsInside (H ω) 3.6 (A ω)
  have hA3 : ∀ ω, A ω ⊆ cube c (3 * L) := fun ω =>
    fillComponents_subset_tripled (hH ω) hγ hγ' (hgap ω) (hsize ω)
  have hfin : ∀ ω, (I ω).Finite := fun ω =>
    finite_labelsInside_fillComponents (hH ω) hUb hγ hγ' (hgap ω)
  have hAi : ∀ ω, fillBalls (I ω) 3.6 = A ω := fun ω => fillBalls_labelsInside_fillComponents (hH ω)
  have hyp : ∀ ω, FillHypII p N (I ω) (A ω) := fun ω =>
    (fillHypII_fillComponents (hH ω) ⟨hU, Or.inl ⟨c, L, hL, rfl⟩⟩ (hfin ω)).1
  obtain ⟨w, hw, -⟩ := exists_h1_reflected_linear_datum c hL (basisVec j)
  let g' : Vec d → ℝ := fun x => foldCube c L x j
  have hwg : w.toFun = g' := by
    rw [hw]
    funext x
    rw [vecDot_basisVec_eq']
  have hAo : ∀ ω, IsOpen (A ω) := fun ω => isOpen_fillComponents
  let wA : ∀ ω, H1Function (A ω) := fun ω => w.restrict (hAo ω) (hA3 ω)
  have hwA : ∀ ω, (wA ω).toFun = g' := fun ω => (H1Function.restrict_toFun w (hAo ω) (hA3 ω)).trans hwg
  -- the component fill is Borel in the labels
  let _ : MeasurableSpace (Set (Label d)) := ballsSigma
  let _ : MeasurableSpace (Vec d → Unit → ℝ) := fieldsSigma Unit
  have hΦ : Measurable fun ω => ((I ω, fun y _ => g' y) :
      Set (Label d) × (Vec d → Unit → ℝ)) := by
    refine Measurable.prodMk ?_ measurable_const
    have h := (hasMeasListing_labelsInside H hlist U).measurable_configSigma
    rw [← ballsSigma_eq_configSigma] at h
    exact h
  have hdom : ∀ ω, ((I ω, fun y _ => g' y) : Set (Label d) × (Vec d → Unit → ℝ)) ∈
      {a : Set (Label d) × (Vec d → Unit → ℝ) | let D := fillBalls a.1 3.6
        FillHypII p N a.1 D ∧ FillDomPhi D (fun x => a.2 x ())} := by
    intro ω
    refine ⟨?_, ?_⟩
    · change FillHypII p N (I ω) (fillBalls (I ω) 3.6)
      rw [hAi ω]
      exact hyp ω
    · change FillDomPhi (fillBalls (I ω) 3.6) g'
      rw [hAi ω]
      exact ⟨wA ω, hwA ω⟩
  have hli : ∀ ω, LocallyIntegrable (fun x => (fillBalls (I ω) 3.6).indicator
      (kit.fillComp (I ω) (fillBalls (I ω) 3.6) (fun y => g' y)) x) volume := by
    intro ω
    rw [hAi ω]
    obtain ⟨DΦ, hmem, -⟩ := (hfill hstand N (I ω) (A ω) (hyp ω)).2.2.2 (wA ω) (Or.inl (hAi ω).symm)
    have hbd : Bornology.IsBounded (A ω) :=
      (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube c (3 * L)).isBoundedDomain.isBounded.subset
        (hA3 ω)
    have : IsFiniteMeasure (volume.restrict (A ω)) := ⟨by simpa using hbd.measure_lt_top⟩
    have hint : IntegrableOn (kit.fillComp (I ω) (A ω) g') (A ω) volume := by
      have := hmem.integrable (by norm_num)
      rw [hwA ω] at this
      exact this
    exact (hint.integrable_indicator (hAo ω).measurableSet).locallyIntegrable
  have hout := measField_of_isBorelIn (hbor N).2.1 hΦ hdom () hli
  have hgraph : MeasurableSet {q : Ω × Vec d | q.2 ∈ A q.1} :=
    (hasBallListing_fillComponents H hlist U).measurableSet_graph
  have hgj : MeasField (fun (_ : Ω) (y : Vec d) => y j) :=
    MeasField.of_deterministic (continuous_apply j).locallyIntegrable
  have hout' : MeasField (fun ω x => (A ω).indicator (kit.fillComp (I ω) (A ω) g') x) :=
    hout.congr (fun ω => Filter.Eventually.of_forall fun x => by
      change (fillBalls (I ω) 3.6).indicator (kit.fillComp (I ω) (fillBalls (I ω) 3.6) g') x = _
      rw [hAi ω])
  have hsum := hout'.add (hgj.sub (hgj.indicator hgraph))
  refine hsum.congr fun ω => Filter.Eventually.of_forall fun x => ?_
  rw [freeFill_eq_ite]
  by_cases hx : x ∈ A ω
  · have hx' : x ∈ fillComponents (H ω) (cube c L) := hx
    dsimp only
    simp only [hx', ↓reduceIte, indicator_of_mem hx]
    change _ + (x j - x j) = _
    simp only [sub_self, add_zero]
    rfl
  · have hx' : x ∉ fillComponents (H ω) (cube c L) := hx
    dsimp only
    simp only [hx', ↓reduceIte, indicator_of_notMem hx]
    simp

end IsotropicDrift.Proofs.UpdateMeasMass

end
