/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.SweepConclusions
public import IsotropicDrift.Foundations.SweepCore.Motion
import IsotropicDrift.Foundations.SweepCore.IterationCovariance
import IsotropicDrift.Foundations.SweepCore.SweepLocality
import IsotropicDrift.Foundations.SweepCore.HomotopyCovariance
import IsotropicDrift.Foundations.SweepCore.Solenoidal
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Covariance of the two sweep potentials

The same potentials that satisfy the analytic bounds commute with
the action of Section 8, giving covariance in Section 8.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ} {O : Mat d} (hO : Homogenization.IsSignedPermutationMatrix O)
variable (z : Fin d → ℤ)

local notation "T" => sweepMotion hO z

private theorem sweepAssembled_covariant (hd : 2 ≤ d) {Us Vs : Set (Label d)}
    (hU : IsHierarchy (n + 1) Us) (hUV : ballsSet Us ⊆ ballsSet Vs)
    (hGeom : AttachedClauseI (varthetaD d) (nominalList Us))
    (hContain : ∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs)
    (hSep : ∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
      Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius)))
    {c : Vec d} {R : ℝ} {J₀ : Vec d → Vec d} {VA : Set (Vec d)}
    (hAct : IsActiveUnion Us Vs c R J₀ VA) (hBound : Bornology.IsBounded VA)
    {V : Set (Vec d)} (hV : MeasurableSet V) (hAV : VA ⊆ V)
    {J J' : Vec d → Vec d} (hJm : Measurable J)
    (hJ : VecMemLp (2 * d : ℕ) V J) (hs : IsDivFreeOn V J)
    (hJ' : J' =ᵐ[volumeOn (T '' V)] actVec O z J) :
    let L := sweepAssembled n (Label.act O z '' Us) (T '' VA) J'
    let A := sweepAssembled n Us VA J
    (L.1 =ᵐ[volume] actVec O z A.1) ∧ L.2 = actMat O z A.2 := by
  intro L A
  let W := sweepSet n Us VA
  let W' := sweepSet n (Label.act O z '' Us) (T '' VA)
  let I := ↥(components W)
  let I' := ↥(components W')
  let : Fintype I := (finite_components_sweep (by omega : 0 < d) hU hBound).fintype
  let move : Set (Vec d) → Set (Vec d) := fun D => T '' D
  have hm : Function.Injective move := (T).injective.image_injective
  have hW : T '' W = W' := sweepMotion_image_sweepSet (n := n) hO z Us VA
  have hi : move '' components W = components W' :=
    (sweepMotion_image_components hO z W).trans (congrArg components hW)
  let e : I ≃ I' := (Equiv.Set.image move (components W) hm).trans (Set.equivOfEq hi)
  have he (D : I) : (e D).1 = T '' D.1 := rfl
  let A' (D : I) := sweepIterate n Us VA D.1 J (n - 7)
  let L' (D : I') := sweepIterate n (Label.act O z '' Us) (T '' VA) D.1 J' (n - 7)
  have h (D : I) : ((L' (e D)).1 =ᵐ[volume] actVec O z (A' D).1) ∧
      (L' (e D)).2 = actMat O z (A' D).2 := by
    obtain ⟨x, _, hx⟩ := D.2
    have hh := sweepIterate_covariant hO z hd hU hUV hGeom hContain hSep hAct hBound x hV hAV
      hJm hJ hs hJ' (n - 7)
    dsimp only at hh
    rw [hx, ← he D] at hh
    exact hh
  have sum_eq {A₀ : Type} [AddCommMonoid A₀] (f : I' → A₀) :
      (∑ᶠ i, f i) = ∑ i : I, f (e i) := by
    rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  have hcurr : A.1 = fun x => ∑ i : I, (A' i).1 x := by
    funext x
    exact finsum_eq_sum_of_fintype _
  have hpot : A.2 = fun x => ∑ i : I, (A' i).2 x := by
    funext x
    exact finsum_eq_sum_of_fintype _
  constructor
  · rw [hcurr]
    filter_upwards [ae_all_iff.mpr (fun D : I => (h D).1)] with x hx
    change (∑ᶠ D : I', (L' D).1 x) = _
    rw [sum_eq (fun D : I' => (L' D).1 x), actVec_finsetSum]
    exact Finset.sum_congr rfl fun D _ => hx D
  · rw [hpot]
    funext x
    change (∑ᶠ D : I', (L' D).2 x) = _
    rw [sum_eq (fun D : I' => (L' D).2 x), actMat_finsetSum]
    exact Finset.sum_congr rfl fun D _ => congrFun (h D).2 x

private theorem actVec_restricted_congr {F G : Vec d → Vec d} {V : Set (Vec d)}
    (h : F =ᵐ[volumeOn V] G) : actVec O z F =ᵐ[volumeOn (T '' V)] actVec O z G := by
  apply (ae_sweepMotion_iff hO z V (fun y => actVec O z F y = actVec O z G y)).mpr
  filter_upwards [h] with x hx
  rw [actVec_sweepMotion hO z, actVec_sweepMotion hO z, hx]

include hO in
private theorem measurable_actVec {F : Vec d → Vec d} (h : Measurable F) :
    Measurable (actVec O z F) := by
  unfold actVec
  simp_rw [← sweepMotion_symm_apply hO z]
  exact (Homogenization.continuous_matVecMul_signedPerm O).measurable.comp
    (h.comp (T).symm.continuous.measurable)

include hO in
/-- The potentials in Section 8 are covariant in the ball, active
union, labels, and field under signed permutations and lattice translations. -/
theorem sweepPotentials_covariant (hd : 2 ≤ d) {Us Vs : Set (Label d)}
    (hU : IsHierarchy (n + 1) Us) (hUV : ballsSet Us ⊆ ballsSet Vs)
    (hGeom : AttachedClauseI (varthetaD d) (nominalList Us))
    (hContain : ∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs)
    (hSep : ∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
      Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius)))
    {c : Vec d} {R : ℝ} {dom : SweepDomain} {VA : Set (Vec d)} {J : Vec d → Vec d}
    (hI : SweepInput Us Vs c R dom VA J) :
    let L := sweepPotentials n (Label.act O z '' Us) (actPoint O z c) R dom
      (actPoint O z '' VA) (actVec O z J)
    let A := sweepPotentials n Us c R dom VA J
    (L.1 =ᵐ[volume] actMat O z A.1) ∧
      L.2 =ᵐ[volume.restrict (eBall (actPoint O z c) R)] actMat O z A.2 := by
  intro L A
  let V := sweepBprime c dom
  let V' := sweepBprime (T c) dom
  have hV' : T '' V = V' := sweepMotion_image_sweepBprime hO z c dom
  have hV : MeasurableSet V := by
    cases dom
    · exact MeasurableSet.univ
    · exact (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
  have hAV := activeUnion_subset_sweepBprime hI.1 hI.2.1
  let j := sweepInputRepresentative V J
  let j' := sweepInputRepresentative V' (actVec O z J)
  have hJm : AEMeasurable J (volume.restrict V) :=
    aemeasurable_pi_iff.2 fun i => (hI.1.2.1 i).aestronglyMeasurable.aemeasurable
  have hj := sweepInputRepresentative_ae hJm
  have hm : Measurable j := by
    classical
    unfold j sweepInputRepresentative
    rw [dite_eq_left hJm]
    exact hJm.measurable_mk
  have hJt : actVec O z J =ᵐ[volumeOn V'] actVec O z j := by
    rw [← hV']
    exact actVec_restricted_congr hO z hj
  have hJ'm : AEMeasurable (actVec O z J) (volume.restrict V') :=
    (measurable_actVec hO z hm).aemeasurable.congr hJt.symm
  have hJ' : j' =ᵐ[volumeOn (T '' V)] actVec O z j := by
    rw [hV']
    exact (sweepInputRepresentative_ae hJ'm).symm.trans hJt
  have hJL : VecMemLp (2 * d : ℕ) V j := fun i =>
    (memLp_congr_ae (hj.mono fun _ h => congrFun h i)).mp (hI.1.2.1 i)
  have hJs := (isDivFreeOn_congr_ae hj).mp hI.1.2.2.1
  have h := sweepAssembled_covariant hO z hd hU hUV hGeom hContain hSep hI.2.1
      (bounded_activeUnion hI)
    hV hAV hm hJL hJs hJ'
  let AA := sweepAssembled n Us VA j
  let LL := sweepAssembled n (Label.act O z '' Us) (T '' VA) j'
  have hH : LL.1 =ᵐ[volume] actVec O z AA.1 := h.1
  have hQ : LL.2 = actMat O z AA.2 := h.2
  have hPoint : (T : Vec d → Vec d) = actPoint O z := funext (sweepMotion_apply hO z)
  have hL : L = sweepPotentials n (Label.act O z '' Us) (T c) R dom (T '' VA) (actVec O z J) := by
    dsimp only [L]
    rw [hPoint]
  rw [hL]
  refine ⟨Filter.EventuallyEq.of_eq hQ, ?_⟩
  let F := fun x => J x - AA.1 x
  let G := fun x => actVec O z J x - LL.1 x
  have hE : G =ᵐ[volume.restrict (euclideanBall (T c) R)] actVec O z F := by
    change actVec O z J - LL.1 =ᵐ[volume.restrict (euclideanBall (T c) R)] actVec O z (J - AA.1)
    rw [actVec_sub]
    exact Filter.EventuallyEq.rfl.sub (ae_restrict_of_ae hH)
  have hΘ : sweepObserve (T c) R dom G LL.2 = actMat O z (sweepObserve c R dom F AA.2) := by
    rw [hQ, sweepObserve_congr_ae (T c) R dom _ hE]
    exact sweepObserve_covariant hO z c hI.1.1 dom F AA.2
  exact Filter.EventuallyEq.of_eq hΘ

end IsotropicDrift.Foundations.SweepCore
