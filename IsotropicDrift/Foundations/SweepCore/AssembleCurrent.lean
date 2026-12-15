/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.ComponentSweep
import IsotropicDrift.Foundations.SweepCore.ZeroBoundarySum
import IsotropicDrift.Foundations.SweepCore.ZeroExtension
import IsotropicDrift.Foundations.SweepCore.Solenoidal
import IsotropicDrift.Foundations.SweepCore.Collar
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# The correction summed over the sweep components

Combining the disjoint component corrections produces (Q) on the
active union and the residual-current bounds in (ii) of Section 8.
-/

public section

open MeasureTheory Set
open scoped ENNReal Function

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

/-- The selected finite family of solve balls has finitely many components. -/
theorem finite_components_sweep {n : ℕ} {Us : Set (Label d)} (hd : 0 < d)
    (hU : IsHierarchy (n + 1) Us) {VA : Set (Vec d)} (hBound : Bornology.IsBounded VA) :
    (components (sweepSet n Us VA)).Finite := by
  let W := sweepSet n Us VA
  let S := {β ∈ Us | eBall β.center β.radius ⊆ VA}
  have hS : S.Finite := finite_sweep_labels hU hBound
  apply (hS.image fun β => connectedComponentIn W β.center).subset
  rintro C ⟨x, hx, rfl⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.mp hx
  obtain ⟨hβ, h⟩ := mem_iUnion.mp hβ
  obtain ⟨hβVA, hxβ⟩ := mem_iUnion.mp h
  have hb := (hU.1 β hβ).1
  have hc : β.center ∈ sweepBall n β := by
    apply subset_sweepBall hd β hb
    change vecEuclideanNorm (β.center - β.center) < β.radius
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hb
  have hcont : IsPreconnected (sweepBall n β) := by
    let R := sweepRadius n β
    have hR := sweepBall_eq_eBall_sweepRadius n β
    obtain ⟨hμ, _, hgap⟩ := sweepBall_gap (n := n) hd β hb
    have hR₀ : 0 < R := by
      have hpos : 0 < muStage d n * β.radius / 4 := by positivity
      linarith only [hgap, hpos, hb]
    rw [hR, GoodLambda.eBall_eq_roundBall _ hR₀]
    exact (convex_euclideanBall _ _).isPreconnected
  have hsub : sweepBall n β ⊆ W := fun y hy =>
    mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ, mem_iUnion.mpr ⟨hβVA, hy⟩⟩⟩
  exact ⟨β, ⟨hβ, hβVA⟩, (connectedComponentIn_eq (hcont.subset_connectedComponentIn hxβ hsub
      hc)).symm⟩

/-- A measurable representative of the data on the observation domain.
The representative is taken only up to the restricted volume measure. -/
@[expose] noncomputable def sweepInputRepresentative (V : Set (Vec d)) (J : Vec d → Vec d) :
    Vec d → Vec d := by
  classical
  exact if h : AEMeasurable J (volume.restrict V) then h.mk J else 0

/-- The ambient correction and potential obtained by summing the
independent component sweeps of Section 8. -/
@[expose] noncomputable def sweepAssembled (n : ℕ) (Us : Set (Label d)) (VA : Set (Vec d))
    (J : Vec d → Vec d) : (Vec d → Vec d) × (Vec d → Mat d) :=
  let W := sweepSet n Us VA
  (fun x => ∑ᶠ D : components W, (sweepIterate n Us VA D.1 J (n - 7)).1 x,
    fun x => ∑ᶠ D : components W, (sweepIterate n Us VA D.1 J (n - 7)).2 x)

/-- The supported correction (Q) and both raw component norms
in (ii) of Section 8, by the finite sweep of Section 8. -/
theorem exists_swept_current (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Us Vs : Set (Label d)),
      8 ≤ n → IsHierarchy (n + 1) Us → ballsSet Us ⊆ ballsSet Vs →
      AttachedClauseI (varthetaD d) (nominalList Us) →
      (∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs) →
      (∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
        Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius))) →
      ∀ {c : Vec d} {R : ℝ} {dom : SweepDomain} {J : Vec d → Vec d} {VA : Set (Vec d)},
        SweepInput Us Vs c R dom VA J →
        let W := sweepSet n Us VA
        let J' := sweepInputRepresentative (sweepBprime c dom) J
        let H := (sweepAssembled n Us VA J').1
        let Q := (sweepAssembled n Us VA J').2
        ∃ DQ : Fin d → Fin d → Vec d → Vec d,
          colDiv DQ =ᵐ[volume] H ∧
          IsW10pMat (2 * d : ℕ) VA Q DQ ∧ (∀ x, IsSkew (Q x)) ∧
          VecMemLp (2 * d : ℕ) univ (colDiv DQ) ∧ is_solenoidal (colDiv DQ) ∧
          (∀ x ∉ W, ∀ i j, DQ i j x = 0) ∧ W ⊆ VA ∧
          (∀ p ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞), ∀ x ∈ W,
            vecLpNorm p (connectedComponentIn W x) (fun y => J y - colDiv DQ y) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ (2 : ℕ))) *
                vecLpNorm p (connectedComponentIn W x \ ballsSet Us) J) := by
  obtain ⟨C, hC, hcomp⟩ := exists_sweep_component_correction hd
  refine ⟨C, hC, ?_⟩
  intro n Us Vs hn hU hUV hAttach hContain hSep c R dom J VA hI W J' T Qsum
  let V := sweepBprime c dom
  have hd₀ : 0 < d := by omega
  have hA := hI.2.1
  have hBound := bounded_activeUnion hI
  have hVA : IsOpen VA := isOpen_activeUnion hA
  have hV : MeasurableSet V := by
    cases dom with
    | inward r =>
      change MeasurableSet (eBall c r)
      exact isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const |>.measurableSet
    | outward => exact MeasurableSet.univ
  have hW : IsOpen W := isOpen_sweepSet Us VA
  have hV₀ : VA ⊆ V := activeUnion_subset_sweepBprime hI.1 hA
  have hWA : W ⊆ VA := by
    intro x hx
    exact connectedComponentIn_subset VA x
      (sweepComponent_subset_activeComponent hd₀ hA (fun β hb => (hU.1 β hb).1) hContain x
        (mem_connectedComponentIn hx))
  let I := ↥(components W)
  let D : I → Set (Vec d) := Subtype.val
  let : Fintype I := (finite_components_sweep hd₀ hU hBound).fintype
  obtain ⟨_, hDo, hDdis, hDun⟩ := sweep_components_cover hW
  have hDW (i : I) : D i ⊆ W := fun x hx => hDun ▸ mem_iUnion.mpr ⟨i, hx⟩
  have hJ : VecMemLp (2 * d : ℕ) V J := hI.1.2.1
  have hJm : AEMeasurable J (volume.restrict V) :=
    aemeasurable_pi_iff.2 fun i => (hJ i).aestronglyMeasurable.aemeasurable
  have hJ'eq : J' = hJm.mk J := by
    classical
    unfold J' sweepInputRepresentative
    exact dite_eq_left hJm
  have hJ'ₘ : Measurable J' := hJ'eq.symm ▸ hJm.measurable_mk
  have hJ'e : J =ᵐ[volume.restrict V] J' := hJ'eq.symm ▸ hJm.ae_eq_mk
  have hJ'L : VecMemLp (2 * d : ℕ) V J' := fun i =>
    (memLp_congr_ae (hJ'e.mono (fun _ h => congrFun h i))).mp (hJ i)
  have hJ's : IsDivFreeOn V J' := (isDivFreeOn_congr_ae hJ'e).mp hI.1.2.2.1
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) :=
    by exact_mod_cast (show 1 ≤ 2 * d by omega)
  let : Fact (1 ≤ ((2 * d : ℕ) : ℝ≥0∞)) := ⟨hp⟩
  have hEach (i : I) :
      let H := (sweepIterate n Us VA (D i) J' (n - 7)).1
      let Q := (sweepIterate n Us VA (D i) J' (n - 7)).2
      ∃ DQ : Fin d → Fin d → Vec d → Vec d,
        VecMemLp (2 * d : ℕ) univ H ∧ is_solenoidal H ∧
        IsW10pMat (2 * d : ℕ) VA Q DQ ∧ (∀ x, IsSkew (Q x)) ∧
        (∀ x ∉ D i, H x = 0 ∧ ∀ j k, DQ j k x = 0) ∧ colDiv DQ =ᵐ[volume] H ∧
        ∀ p ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
          vecLpNorm p (D i) (fun x => J x - H x) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ (2 : ℕ))) *
              vecLpNorm p (D i \ ballsSet Us) J := by
    obtain ⟨x, _, hx⟩ := i.property
    have hDi : connectedComponentIn W x = D i := hx
    obtain ⟨DQ, hH, hHs, hQ, hQsk, hQoff, hD, hN⟩ :=
      hcomp n Us Vs hn hU hUV hAttach hContain hSep hA hBound x hV hV₀ hJ'ₘ hJ'L hJ's
    rw [hDi] at hH hHs hQ hQsk hQoff hD hN
    have hExt := isW10pMat_zeroExtend (hDo i) hVA ((hDW i).trans hWA) hQ
    have he : (fun j k => (D i).indicator (DQ j k)) = DQ := by
      funext j k y
      by_cases hy : y ∈ D i
      · exact indicator_of_mem hy _
      · rw [indicator_of_notMem hy, (hQoff y hy).2 j k]
    let Q := (sweepIterate n Us VA (D i) J' (n - 7)).2
    change IsW10pMat (2 * d : ℕ) VA Q (fun j k => (D i).indicator (DQ j k)) ∧ _ at hExt
    rw [he] at hExt
    refine ⟨DQ, hH, hHs, hExt.1, hQsk, hQoff, hD, ?_⟩
    let H := (sweepIterate n Us VA (D i) J' (n - 7)).1
    intro p hp
    have hJD := hJ'e.filter_mono (ae_mono (Measure.restrict_mono_set _ ((hDW i).trans
        (hWA.trans hV₀))))
    have hJdiff : J =ᵐ[volume.restrict (D i \ ballsSet Us)] J' :=
      hJD.filter_mono (ae_mono (Measure.restrict_mono_set _ sdiff_subset))
    have hl : vecLpNorm p (D i) (fun x => J x - H x) = vecLpNorm p (D i) (fun x => J' x - H x) :=
      eLpNorm_congr_ae (hJD.mono (fun x h => congrArg (fun y => vecEuclideanNorm (y - H x)) h))
    have hr : vecLpNorm p (D i \ ballsSet Us) J = vecLpNorm p (D i \ ballsSet Us) J' :=
      eLpNorm_congr_ae (hJdiff.mono (fun _ h => congrArg vecEuclideanNorm h))
    rw [hl, hr]
    exact hN p hp
  have hEach' (i : I) := hEach i
  choose DQ hH hs hQ hsk hzero hdiv hnorm using hEach'
  let H := fun i : I => (sweepIterate n Us VA (D i) J' (n - 7)).1
  let Q := fun i : I => (sweepIterate n Us VA (D i) J' (n - 7)).2
  have hT : T = fun x => ∑ i, H i x := by
    funext x
    exact finsum_eq_sum_of_fintype _
  have hQsum : Qsum = fun x => ∑ i, Q i x := by
    funext x
    exact finsum_eq_sum_of_fintype _
  let Dsum := fun j k x => ∑ i, DQ i j k x
  have hDiv : colDiv Dsum =ᵐ[volume] T := by
    filter_upwards [ae_all_iff.mpr hdiv] with x hx
    funext j
    simp only [Dsum, colDiv, hT, Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => congrFun (hx i) j)
  have hTL : VecMemLp (2 * d : ℕ) univ T := by
    intro j
    simp only [hT, Finset.sum_apply]
    exact memLp_finsetSum Finset.univ (fun i _ => hH i j)
  have hTs : is_solenoidal T := hT.symm ▸
    is_solenoidal_finsetSum Finset.univ hp (fun i _ => hH i) (fun i _ => hs i)
  refine ⟨Dsum, hDiv, hQsum.symm ▸ isW10pMat_sum hVA hQ, ?_, ?_, ?_, ?_, hWA, ?_⟩
  · intro x
    unfold IsSkew
    rw [hQsum, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hsk i x
  · intro j
    exact (memLp_congr_ae ((ae_restrict_of_ae hDiv).mono (fun _ h => congrFun h j))).mpr (hTL j)
  · have hTloc : LocallyIntegrableOn T univ volume := locallyIntegrableOn_of_vecMemLp hp hTL
    have hDdiv := ae_restrict_of_ae (s := (univ : Set (Vec d))) hDiv
    exact (is_solenoidal_iff_isDivFreeOn_univ ((locallyIntegrableOn_congr hDdiv).mpr hTloc)).mpr
      ((isDivFreeOn_congr_ae hDdiv).mpr ((is_solenoidal_iff_isDivFreeOn_univ hTloc).mp hTs))
  · intro x hx j k
    exact Finset.sum_eq_zero (fun i _ => (hzero i x fun h => hx (hDW i h)).2 j k)
  · intro p hp x hx
    let i : I := ⟨connectedComponentIn W x, x, hx, rfl⟩
    have hEq : vecLpNorm p (D i) (fun y => J y - colDiv Dsum y) =
        vecLpNorm p (D i) (fun y => J y - H i y) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_of_ae hDiv, ae_restrict_mem (hDo i).measurableSet] with y hy hyD
      rw [hy]
      congr 2
      rw [hT]
      apply Finset.sum_eq_single i
      · intro k _ hki
        exact (hzero k y (fun h => Set.disjoint_left.mp (hDdis hki) h hyD)).1
      · simp
    change vecLpNorm p (D i) _ ≤ _
    rw [hEq]
    exact hnorm i p hp

end IsotropicDrift.Foundations.SweepCore
