/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.SweepConclusions
import IsotropicDrift.Foundations.SweepCore.SweepLocality
import IsotropicDrift.Foundations.SweepCore.LocalIteration
import IsotropicDrift.Foundations.SweepCore.IterationLinearity
import IsotropicDrift.Foundations.SweepCore.KernelLinearity
import IsotropicDrift.Foundations.SweepCore.Solenoidal
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Linearity of the two sweep potentials

The same potentials that satisfy the analytic bounds satisfy the
linearity requirement of Section 8 for a fixed active family.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction Bogovskii NeumannForms

variable {d n : ℕ}

private theorem observe_add_smul (hd : 2 ≤ d) {c : Vec d} {R : ℝ} (hR : 0 < R)
    (dom : SweepDomain) {F G : Vec d → Vec d}
    (hF : VecMemLp (2 * d : ℕ) (euclideanBall c R) F)
    (hG : VecMemLp (2 * d : ℕ) (euclideanBall c R) G)
    (Q T : Vec d → Mat d) (a : ℝ) (x : Vec d) (hx : x ∈ euclideanBall c R) :
    sweepObserve c R dom (F + a • G) (Q + a • T) x =
      sweepObserve c R dom F Q x + a • sweepObserve c R dom G T x := by
  let θ := scaledRoundDensity c R (NewtonGreen.radialMollifier (d := d) (1 / 8))
  have hFi (i j : Fin d) := integrable_sweepHomotopyKernel_mul hd hR hx (hF j) i
  have hGi (i j : Fin d) := integrable_sweepHomotopyKernel_mul hd hR hx (hG j) i
  have h (K : (Vec d → Vec d) → Vec d → Mat d)
      (hK : K (F + a • G) x = K F x + a • K G x) :
      K (F + a • G) x + (Q + a • T) x = (K F x + Q x) + a • (K G x + T x) := by
    change K (F + a • G) x + (Q x + a • T x) = _
    rw [hK, smul_add]
    abel
  cases dom
  · apply h (roundHomotopy c R θ)
    ext i j
    exact integral_skew_add_smul (roundHomotopyKernel θ x) (fun i j => (hFi i j).2)
      (fun i j => (hGi i j).2) a i j
  · apply h (inwardHomotopy c R θ)
    ext i j
    exact integral_skew_add_smul (inwardKernel θ x) (fun i j => (hFi i j).1)
      (fun i j => (hGi i j).1) a i j

private theorem input_rep_measurable (V : Set (Vec d)) (J : Vec d → Vec d) :
    Measurable (sweepInputRepresentative V J) := by
  unfold sweepInputRepresentative
  split
  · rename_i h
    exact h.measurable_mk
  · exact measurable_const

private theorem sweepAssembled_add_smul (hd : 2 ≤ d) {Us Vs : Set (Label d)}
    (hU : IsHierarchy (n + 1) Us) (hUV : ballsSet Us ⊆ ballsSet Vs)
    (hAttach : AttachedClauseI (varthetaD d) (nominalList Us))
    (hContain : ∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs)
    (hSep : ∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
      Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius)))
    {c : Vec d} {R : ℝ} {J₀ : Vec d → Vec d} {VA : Set (Vec d)}
    (hAct : IsActiveUnion Us Vs c R J₀ VA) (hBound : Bornology.IsBounded VA)
    {V : Set (Vec d)} (hV : MeasurableSet V) (hAV : VA ⊆ V)
    {J J' : Vec d → Vec d} (hJm : Measurable J) (hJ'm : Measurable J')
    (hJ : VecMemLp (2 * d : ℕ) V J) (hJ' : VecMemLp (2 * d : ℕ) V J')
    (hs : IsDivFreeOn V J) (hs' : IsDivFreeOn V J') (a : ℝ) :
    let L := sweepAssembled n Us VA (J + a • J')
    let A := sweepAssembled n Us VA J
    let B := sweepAssembled n Us VA J'
    (L.1 =ᵐ[volume] A.1 + a • B.1) ∧ L.2 = A.2 + a • B.2 := by
  intro L A B
  let W := sweepSet n Us VA
  let I := ↥(components W)
  let : Fintype I := (finite_components_sweep (by omega : 0 < d) hU hBound).fintype
  let L' (C : I) := sweepIterate n Us VA C.1 (J + a • J') (n - 7)
  let A' (C : I) := sweepIterate n Us VA C.1 J (n - 7)
  let B' (C : I) := sweepIterate n Us VA C.1 J' (n - 7)
  have he (C : I) : (L' C |>.1 =ᵐ[volume] (A' C).1 + a • (B' C).1) ∧
      (L' C).2 = (A' C).2 + a • (B' C).2 := by
    obtain ⟨x, _, heq⟩ := C.2
    have hh := sweepIterate_add_smul hd hU hUV hAttach hContain hSep hAct hBound x hV hAV
      hJm hJ'm hJ hJ' hs hs' a (n - 7)
    dsimp only at hh
    rw [heq] at hh
    exact hh
  constructor
  · filter_upwards [ae_all_iff.mpr (fun C : I => (he C).1)] with x hx
    change (∑ᶠ C : I, (L' C).1 x) = (∑ᶠ C : I, (A' C).1 x) + a • (∑ᶠ C : I, (B' C).1 x)
    have h (C : I) : (L' C).1 x = (A' C).1 x + a • (B' C).1 x := hx C
    simp only [finsum_eq_sum_of_fintype, h, Finset.sum_add_distrib, Finset.smul_sum]
  · funext x
    change (∑ᶠ C : I, (L' C).2 x) = (∑ᶠ C : I, (A' C).2 x) + a • (∑ᶠ C : I, (B' C).2 x)
    have h (C : I) : (L' C).2 x = (A' C).2 x + a • (B' C).2 x := congrFun (he C).2 x
    simp only [finsum_eq_sum_of_fintype, h, Finset.sum_add_distrib, Finset.smul_sum]

/-- At fixed stage, ball, domain and active family, the potentials
in Section 8 are linear in the incoming field up to a.e. equality. -/
theorem sweepPotentials_add_smul (hd : 3 ≤ d) {Us Vs : Set (Label d)}
    (hn : 8 ≤ n) (hU : IsHierarchy (n + 1) Us) (hUV : ballsSet Us ⊆ ballsSet Vs)
    (hAttach : AttachedClauseI (varthetaD d) (nominalList Us))
    (hContain : ∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs)
    (hSep : ∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
      Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius)))
    {c : Vec d} {R : ℝ} {dom : SweepDomain} {VA : Set (Vec d)} {J J' : Vec d → Vec d}
    (hI : SweepInput Us Vs c R dom VA J) (hI' : SweepInput Us Vs c R dom VA J') (a : ℝ) :
    let L := sweepPotentials n Us c R dom VA (J + a • J')
    let A := sweepPotentials n Us c R dom VA J
    let B := sweepPotentials n Us c R dom VA J'
    (L.1 =ᵐ[volume] A.1 + a • B.1) ∧
      L.2 =ᵐ[volume.restrict (eBall c R)] A.2 + a • B.2 := by
  intro L A B
  let V := sweepBprime c dom
  let U := euclideanBall c R
  let W := sweepSet n Us VA
  have hV : MeasurableSet V := by
    cases dom
    · exact MeasurableSet.univ
    · exact (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
  have hB : eBall c R = U := GoodLambda.eBall_eq_roundBall _ hI.1.1
  have hUV' : U ⊆ V := by
    rw [← hB]
    cases dom
    · exact subset_univ _
    · exact fun _ hx => lt_trans hx hI.1.2.2.2.1
  have hAV := activeUnion_subset_sweepBprime hI.1 hI.2.1
  have hBound := bounded_activeUnion hI
  let j := sweepInputRepresentative V J
  let j' := sweepInputRepresentative V J'
  let jsum := sweepInputRepresentative V (J + a • J')
  let AA := sweepAssembled n Us VA j
  let BB := sweepAssembled n Us VA j'
  let LL := sweepAssembled n Us VA jsum
  have hJm : AEMeasurable J (volume.restrict V) :=
    aemeasurable_pi_iff.2 fun i => (hI.1.2.1 i).aestronglyMeasurable.aemeasurable
  have hJ'm : AEMeasurable J' (volume.restrict V) :=
    aemeasurable_pi_iff.2 fun i => (hI'.1.2.1 i).aestronglyMeasurable.aemeasurable
  have hj := sweepInputRepresentative_ae hJm
  have hj' := sweepInputRepresentative_ae hJ'm
  have hjL : VecMemLp (2 * d : ℕ) V j := fun i =>
    (memLp_congr_ae (hj.mono fun _ h => congrFun h i)).mp (hI.1.2.1 i)
  have hj'L : VecMemLp (2 * d : ℕ) V j' := fun i =>
    (memLp_congr_ae (hj'.mono fun _ h => congrFun h i)).mp (hI'.1.2.1 i)
  have hs := (isDivFreeOn_congr_ae hj).mp hI.1.2.2.1
  have hs' := (isDivFreeOn_congr_ae hj').mp hI'.1.2.2.1
  have hsum : AEMeasurable (J + a • J') (volume.restrict V) := hJm.add (hJ'm.const_smul a)
  have hjSum : jsum =ᵐ[volume.restrict V] j + a • j' :=
    (sweepInputRepresentative_ae hsum).symm.trans (hj.add (hj'.const_smul a))
  have hWV : W ⊆ V := by
    intro x hx
    exact hAV (connectedComponentIn_subset VA x
      (sweepComponent_subset_activeComponent (by omega : 0 < d) hI.2.1
        (fun β hβ => (hU.1 β hβ).1) hContain x (mem_connectedComponentIn hx)))
  have he := sweepAssembled_congr (by omega : 0 < d) hU hBound rfl
    (fun _ _ _ => rfl) hWV (fun _ _ _ _ _ => rfl) hjSum
  have hlin := sweepAssembled_add_smul (by omega : 2 ≤ d) hU hUV hAttach hContain hSep hI.2.1 hBound
    hV hAV (input_rep_measurable V J) (input_rep_measurable V J') hjL hj'L hs hs' a
  have hH : LL.1 =ᵐ[volume] AA.1 + a • BB.1 := he.1.trans hlin.1
  have hQ : LL.2 = AA.2 + a • BB.2 := he.2.trans hlin.2
  refine ⟨Filter.EventuallyEq.of_eq hQ, ?_⟩
  let F := fun x => J x - AA.1 x
  let G := fun x => J' x - BB.1 x
  let E := fun x => (J + a • J') x - LL.1 x
  have hE : E =ᵐ[volumeOn U] F + a • G := by
    filter_upwards [ae_restrict_of_ae hH] with x hx
    change J x + a • J' x - LL.1 x = (J x - AA.1 x) + a • (J' x - BB.1 x)
    rw [show LL.1 x = AA.1 x + a • BB.1 x from hx, smul_sub]
    abel
  obtain ⟨_, _, hSweep⟩ := exists_swept_current hd
  have hRes {K : Vec d → Vec d} (hK : SweepInput Us Vs c R dom VA K) :
      VecMemLp (2 * d : ℕ) U (fun x => K x - (sweepAssembled n Us VA
          (sweepInputRepresentative V K)).1 x) := by
    obtain ⟨D, he, _, _, hD, _⟩ := hSweep n Us Vs hn hU hUV hAttach hContain hSep hK
    intro i
    have hK' := (hK.1.2.1 i).mono_measure (Measure.restrict_mono_set _ hUV')
    have hD' := (hD i).mono_measure (Measure.restrict_mono_set _ (subset_univ U))
    refine (memLp_congr_ae (ae_restrict_of_ae (he.mono fun x hx => ?_))).mp (hK'.sub hD')
    exact congrArg (fun v => K x i - v i) hx
  have hObs : L.2 = sweepObserve c R dom (F + a • G) (AA.2 + a • BB.2) := by
    change sweepObserve c R dom E LL.2 = _
    rw [hQ]
    exact sweepObserve_congr_ae c R dom _ hE
  rw [hB, hObs]
  filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c R)] with x hx
  exact observe_add_smul (by omega) hI.1.1 dom (hRes hI) (hRes hI') AA.2 BB.2 a x hx

end IsotropicDrift.Foundations.SweepCore
