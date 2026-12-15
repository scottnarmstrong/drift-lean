/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Listing
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Foundations.PatchA.Current
import IsotropicDrift.Foundations.PatchA.Datum
import IsotropicDrift.Foundations.PatchA.Cutoffs
import IsotropicDrift.Foundations.PatchA.Gradient
import IsotropicDrift.Foundations.PatchA.Flux
import IsotropicDrift.Proofs.UpdateMeasPatch.CutoffFields
import IsotropicDrift.Proofs.UpdateMeasPatch.DirichletField
import IsotropicDrift.Proofs.UpdateMeasPatch.EventGlue
import IsotropicDrift.Proofs.UpdateMeasPatch.GradientFields
import IsotropicDrift.Proofs.UpdateMeasPatch.LiftField
import IsotropicDrift.Proofs.UpdateMeasPatch.PatchE
import IsotropicDrift.Proofs.UpdateMeasPatch.PatchSplit
import IsotropicDrift.Proofs.UpdateMeasPatch.PrescribedSweep
import IsotropicDrift.Proofs.UpdateMeasPatch.PatchW
import IsotropicDrift.Foundations.MeasFields.RandomSums
import IsotropicDrift.Proofs.UpdateMeasPatch.PatchDatum

/-!
# The compact correction of `l.patch` is a measurable random field

For random data on an abstract measurable space `Ω` (a hole
`D ω` with measurable root centre, radius and carrier graph, a measurable coefficient `c`,
measurable fields `F, v, Dv, ξ`) and outputs `out ω` of the relation `IsPatchOut`, the a.e.
classes of `w`, `P`, `𝓔F` have measurable versions.  The geometry inputs (the listing of the
neighbours `I`, the joint measurability of the cutoffs and of the annuli off the obstacle, the
listings of the balls, and the nesting and local finiteness of the sweep pair) are hypotheses,
written out in the statement; `Instance.lean` supplies them for admissible hierarchies.
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA
  IsotropicDrift.Foundations.MeasFields IsotropicDrift.Proofs.UpdateMeasGeometry PDE

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Countable ι]

/-- **Measurability of the compact correction** (Section 11). -/
theorem measurable_patchOut (hd : 3 ≤ d)
    {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
    {H : Ω → Set (Label d)} {D : Ω → Hole d} {c : Ω → Vec d → Mat d}
    {F Dv ξ : Ω → Vec d → Vec d} {v : Ω → Vec d → ℝ} {out : Ω → PatchOut d}
    (X : ∀ ω, PatchCtx κ p kit n (H ω) tr (D ω) (c ω))
    (hdata : ∀ ω, PatchData (D ω) (c ω) (F ω) (v ω) (Dv ω) (ξ ω))
    (hout : ∀ ω, IsPatchOut p kit n (H ω) tr (D ω) (c ω) (F ω) (v ω) (Dv ω) (ξ ω) (out ω))
    -- measurable data
    (hc0 : Measurable fun ω => (D ω).rootCenter) (hR : Measurable fun ω => (D ω).rootRadius)
    (hcar : MeasurableSet {q : Ω × Vec d | q.2 ∈ (D q.1).carrier})
    (hc : MeasMatField c) (hF : MeasVecField F) (hv : MeasField v) (hDv : MeasVecField Dv)
    (hξ : MeasVecField ξ)
    -- a measurable listing of the neighbours `I`
    {Dl : ι → Ω → Hole d} {S : Ω → Set ι} (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hinj : ∀ ω, InjOn (fun i => Dl i ω) (S ω))
    (himg : ∀ ω, (fun i => Dl i ω) '' S ω = patchI p (H ω) (D ω))
    (hlc : ∀ i, Measurable fun ω => (Dl i ω).rootCenter)
    (hlR : ∀ i, Measurable fun ω => (Dl i ω).rootRadius)
    (hgen : ∀ i, Measurable fun ω => holeGen p (H ω) (Dl i ω))
    (hgenD : Measurable fun ω => holeGen p (H ω) (D ω))
    -- joint measurability of the cutoffs, of the balls and of the obstacle
    (hχ : Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (D q.1) q.2)
    (hχl : ∀ i, Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (Dl i q.1) q.2)
    (hK : ∀ i, MeasurableSet {q : Ω × Vec d | q.2 ∈
      clearA (Dl i q.1).rootCenter (Dl i q.1).rootRadius \ obstacleSet (holeBalls p (H q.1))})
    (hBl : HasMeasListing fun ω => holeBalls p (H ω))
    -- the sweep pair `(V, U')`, its listings and the nesting of its balls
    (hUl : HasMeasListing fun ω =>
      dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩)
    (hVl : HasMeasListing fun ω =>
      dilatedBalls p n (H ω) ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)
    (hUV : ∀ ω, ballsSet (dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩) ⊆
      ballsSet (dilatedBalls p n (H ω) ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩))
    (hnest : ∀ ω, ∀ β ∈ dilatedBalls p n (H ω) ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩,
      ∃ γ ∈ dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩,
        0 < γ.radius ∧ eBall γ.center γ.radius ⊆ eBall β.center β.radius)
    (hUfin : ∀ ω, {γ ∈ dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩ |
      γ.center ∈ (D ω).carrier ∧ 0 < γ.radius}.Finite) :
    MeasField (fun ω x => (out ω).w x) ∧ MeasMatField (fun ω x => (out ω).P x) ∧
      HasMeasVersion volume (fun ω x => (out ω).E x) := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω0⟩⟩
  · exact ⟨⟨fun ω => (hΩ.false ω).elim, fun E _ _ => measurable_of_empty _⟩,
      fun i j => ⟨fun ω => (hΩ.false ω).elim, fun E _ _ => measurable_of_empty _⟩,
      ⟨fun q => (hΩ.false q.1).elim, measurable_of_empty _, fun ω => (hΩ.false ω).elim⟩⟩
  have hpos : 0 < d := by omega
  have hballs := measurable_ballsSigma_of_listing hBl
  have hw := fun ω => (isPatchOut_iff p kit n (H ω) tr (D ω) (c ω) (F ω) (v ω) (Dv ω) (ξ ω)
    (out ω)).1 (hout ω)
  choose _ dF DdF Dχ Dω hW hwa hPa hEa using hw
  have hG := fun ω => (X ω).geom
  -- the cut-off Dirichlet solution
  obtain ⟨hdFB, hDdFB⟩ := hasMeasVersion_patch_dF hpos hc0 hR hcar hc hF
    (fun ω => (X ω).coeff) (fun ω => (hdata ω).1) (fun ω => (hW ω).1)
  have hfin : ∀ ω, (S ω).Finite := fun ω =>
    Set.Finite.of_finite_image (by rw [himg ω]; exact (hG ω).finite) (hinj ω)
  have hB165 : ∀ ω, eBall (D ω).rootCenter (1.65 * (D ω).rootRadius) ⊆ eqBall D ω :=
    fun ω => (hG ω).ball165_subset
  have hmask : ∀ ω x, x ∉ eqBall D ω →
      patchPi p (H ω) (D ω) x * holeCutoff p (H ω) (D ω) x = 0 :=
    fun ω x hx => (hG ω).mask_eq_zero_off fun h => hx (hB165 ω h)
  have hmem : ∀ ω, ∀ i ∈ S ω, Dl i ω ∈ insert (D ω) (patchI p (H ω) (D ω)) := fun ω i hi =>
    mem_insert_of_mem _ (himg ω ▸ mem_image_of_mem _ hi)
  have hAsub : ∀ ω, ∀ i ∈ S ω, clearA (Dl i ω).rootCenter (Dl i ω).rootRadius \
      obstacleSet (holeBalls p (H ω)) ⊆ eqBall D ω :=
    fun ω i hi => sdiff_subset.trans (((hG ω).clearA_subset (hmem ω i hi)).trans (hB165 ω))
  -- `w`
  have hwM : HasMeasVersion volume fun ω => patchW p (H ω) (D ω) (v ω) (dF ω) :=
    hasMeasVersion_patchW hS hinj himg hfin hgen hlc hχ hχl hv.hasMeasVersion hdFB hK hmask hAsub
  have hwf : MeasField (fun ω x => (out ω).w x) := by
    refine MeasField.of_hasMeasVersion (hwM.congr fun ω => (hwa ω).symm) fun ω => ?_
    have := ((X ω).memLp_patchW (hdata ω) (hW ω)).ae_eq (hwa ω).symm
    exact this.locallyIntegrable (by exact_mod_cast (show 1 ≤ 2 * d by omega))
  have h2d : (1 : ENNReal) ≤ ((2 * d : ℕ) : ENNReal) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hhole : ∀ ω, ∀ i ∈ S ω, Dl i ω ∈ patchI p (H ω) (D ω) := fun ω i hi =>
    himg ω ▸ mem_image_of_mem _ hi
  -- gradients of the cutoffs
  have hcgD : HasMeasVersion volume fun ω => classicalGradient (holeCutoff p (H ω) (D ω)) :=
    hasMeasVersion_cutoffGradient (fun ω => (hG ω).radius_pos _ (hG ω).mem) hχ
  have hcgl : ∀ i, HasMeasVersion volume fun ω x =>
      if i ∈ S ω then classicalGradient (holeCutoff p (H ω) (Dl i ω)) x else 0 :=
    fun i => hasMeasVersion_listedGradient hS
      (fun ω i hi => (hG ω).radius_pos _ ((hG ω).mem_of_mem_insert (hmem ω i hi))) hχl i
  have hcχ : ∀ i, Measurable fun ω => holeCutoff p (H ω) (D ω) (Dl i ω).rootCenter :=
    fun i => measurable_cutoff_center (χ := fun ω => holeCutoff p (H ω) (D ω)) hχ (hlc i)
  have hcoef := measurable_patchCoef hS hinj himg hfin hgen hlc hχl (D := D)
  have hDdFc : HasMeasVersion volume fun ω x => matTVec (c ω x)
      ((eqBall D ω).indicator (DdF ω) x) :=
    hasMeasVersion_matTVec hc.hasMeasVersion hDdFB
  -- the lifts `a_j`
  let a : Ω → Hole d → Vec d → Vec d := fun ω => patcha p kit (H ω)
    (patchf p (H ω) (D ω) (Dχ ω) (Dω ω) (patchY (c ω) (D ω) (F ω) (Dv ω) (ξ ω) (DdF ω)))
  have hgD : MeasField fun ω x => -(patchf p (H ω) (D ω) (Dχ ω) (Dω ω)
      (patchY (c ω) (D ω) (F ω) (Dv ω) (ξ ω) (DdF ω)) (D ω) x) := by
    refine MeasField.of_hasMeasVersion ((((hcgD.vecDot hDdFc)).neg).congr fun ω => ?_) fun ω => ?_
    · filter_upwards [patchf_ae_nice (X ω) (hdata ω) (hW ω) (mem_insert _ _)] with x hx
      rw [hx, patchKappa_self, one_mul]
    · exact ((X ω).memLp_patchf (hdata ω) (hW ω) (mem_insert _ _)).neg.locallyIntegrable h2d
  have haD : HasMeasVersion volume fun ω => a ω (D ω) :=
    hasMeasVersion_lift (X ω0).lift (hG ω0).standing (n := n) hballs hc0 hR hgenD hgD
      (fun ω => (hG ω).fixed) (fun ω => (hG ω).clear _ (hG ω).mem)
      (fun ω => (X ω).clearDomain (hdata ω) (hW ω) (mem_insert _ _))
  have haL : ∀ i, HasMeasVersion volume fun ω x => if i ∈ S ω then a ω (Dl i ω) x else 0 := by
    intro i
    refine hasMeasVersion_of_event (hS i) ?_
      (fun ω hω => funext fun x => ite_eq_right_iff.2 (fun h => absurd h hω))
    have hκ : Measurable fun ω : {ω | i ∈ S ω} =>
        -(holeCutoff p (H ω.1) (D ω.1) (Dl i ω.1).rootCenter *
          patchCoef p (H ω.1) (D ω.1) (Dl i ω.1)) :=
      ((hcχ i).mul (hcoef i)).neg.comp measurable_subtype_coe
    have hgL : MeasField fun (ω : {ω | i ∈ S ω}) x => -(patchf p (H ω.1) (D ω.1) (Dχ ω.1) (Dω ω.1)
        (patchY (c ω.1) (D ω.1) (F ω.1) (Dv ω.1) (ξ ω.1) (DdF ω.1)) (Dl i ω.1) x) := by
      refine MeasField.of_hasMeasVersion
        ((((HasMeasVersion.of_param hκ).mul (((hcgl i).subtype (fun ω => i ∈ S ω)).vecDot
          (hDdFc.subtype (fun ω => i ∈ S ω)))).neg).congr fun ω => ?_) fun ω => ?_
      · have hω : i ∈ S ω.1 := ω.2
        filter_upwards [patchf_ae_nice (X ω.1) (hdata ω.1) (hW ω.1) (hmem ω.1 i hω)] with x hx
        rw [hx, patchKappa_of_mem (hhole ω.1 i hω)]
        simp only [hω, ↓reduceIte]
      · exact ((X ω.1).memLp_patchf (hdata ω.1) (hW ω.1) (hmem ω.1 i ω.2)).neg.locallyIntegrable
          h2d
    have hl := hasMeasVersion_lift (Ω := {ω | i ∈ S ω}) (X ω0).lift (hG ω0).standing (n := n)
      (Bs := fun ω => holeBalls p (H ω.1)) (hballs.comp measurable_subtype_coe)
      (xs := fun ω => (Dl i ω.1).rootCenter) ((hlc i).comp measurable_subtype_coe)
      (R := fun ω => (Dl i ω.1).rootRadius) ((hlR i).comp measurable_subtype_coe)
      (k := fun ω => holeGen p (H ω.1) (Dl i ω.1)) ((hgen i).comp measurable_subtype_coe)
      hgL (fun ω => (hG ω.1).fixed) (fun ω => (hG ω.1).clear _
        ((hG ω.1).mem_of_mem_insert (hmem ω.1 i ω.2)))
      (fun ω => (X ω.1).clearDomain (hdata ω.1) (hW ω.1) (hmem ω.1 i ω.2))
    refine hl.congr fun ω => Filter.Eventually.of_forall fun x => ?_
    have hω : i ∈ S ω.1 := ω.2
    simp only [hω, ↓reduceIte]
    rfl
  -- the error `𝓔F`
  have hEM : HasMeasVersion volume fun ω =>
      patchE p (H ω) (D ω) (c ω) (dF ω) (Dχ ω) (Dω ω) (a ω) :=
    hasMeasVersion_patchE hS hinj himg hfin hgen hlc hχ hχl hc.hasMeasVersion hdFB hK hcgD hcgl
      haD haL (fun ω => (hG ω).ae_eq_classicalGradient (hG ω).mem (hW ω).2.1 (hW ω).2.2.1)
      (fun ω i hi => (hG ω).ae_eq_omegaGradient (hhole ω i hi)
        ((hW ω).2.2.2 _ (hhole ω i hi)).1 ((hW ω).2.2.2 _ (hhole ω i hi)).2)
      (fun ω x hx => gradient_zero_off_eqBall (hG ω) (mem_insert _ _) hx)
      (fun ω i hi x hx => gradient_zero_off_eqBall (hG ω) (hmem ω i hi) hx) hAsub
  have hEf : HasMeasVersion volume fun ω x => (out ω).E x :=
    hEM.congr fun ω => (hEa ω).symm
  -- the current
  have hJM : HasMeasVersion volume fun ω x =>
      (patchPi p (H ω) (D ω) x * holeCutoff p (H ω) (D ω) x) •
        (matTVec (c ω x) ((eqBall D ω).indicator (DdF ω) x + Dv ω x) +
          vecIndicator (D ω).carrier (F ω) x + ξ ω x) -
      (a ω (D ω) x + ∑ᶠ i ∈ S ω, (if i ∈ S ω then a ω (Dl i ω) x else 0)) := by
    have hpi := measurable_patchPi hS hinj himg hfin hχl (D := D)
    have hY : HasMeasVersion volume fun ω x => matTVec (c ω x)
        ((eqBall D ω).indicator (DdF ω) x + Dv ω x) + vecIndicator (D ω).carrier (F ω) x +
        ξ ω x := by
      have hFi : HasMeasVersion volume fun ω x => vecIndicator (D ω).carrier (F ω) x := by
        simp only [vecIndicator_eq_indicator]
        exact (hF.indicator hcar).hasMeasVersion
      exact ((hasMeasVersion_matTVec hc.hasMeasVersion (hDdFB.add hDv.hasMeasVersion)).add
        hFi).add hξ.hasMeasVersion
    exact ((HasMeasVersion.of_measurable (hpi.mul hχ)).smul hY).sub
      (haD.add (HasMeasVersion.finsum_mem_random hS hfin haL))
  have hJ : MeasVecField fun ω x => patchJ p (H ω) (D ω)
      (patchY (c ω) (D ω) (F ω) (Dv ω) (ξ ω) (DdF ω)) (a ω) x := by
    refine MeasVecField.of_hasMeasVersion (hJM.congr fun ω => Filter.Eventually.of_forall
      fun x => ?_) fun ω i => ?_
    · beta_reduce
      rw [patchJ_eq_nice (hG ω)]
      have hI : (patchI p (H ω) (D ω)).Finite := himg ω ▸ (hfin ω).image _
      rw [finsum_mem_insert _ notMem_patchI_self hI, ← himg ω, finsum_mem_image (hinj ω)]
      congr 2
      exact finsum_mem_congr rfl fun j hj => ite_eq_left_iff.2 fun h => absurd hj h
    · have := (X ω).memLp_patchJ (hdata ω) (hW ω) i
      rw [Measure.restrict_univ] at this
      exact this.locallyIntegrable h2d
  -- the sweep potential
  have hPM := measMatField_sweepPrescribed hd (X ω0).sweep (hG ω0).standing (n := n) hUl hVl
    (x₀ := fun ω => (D ω).rootCenter) hc0 (ρ := fun ω => 1.65 * (D ω).rootRadius)
    (measurable_const.mul hR)
    (fun ω => mul_pos (by norm_num) ((hG ω).radius_pos _ (hG ω).mem)) hJ
    (D := fun ω => (D ω).carrier) hcar (fun ω => (hG ω).pairs) hUV
    (fun ω => patch_component_split (hG ω)) (fun ω => patch_closure_subset (hG ω)) hnest hUfin
    (fun ω => (X ω).sweepInput (hdata ω) (hW ω))
  exact ⟨hwf, MeasMatField.congr hPM fun ω => (hPa ω).symm, hEf⟩

end IsotropicDrift.Proofs.UpdateMeasPatch

end
