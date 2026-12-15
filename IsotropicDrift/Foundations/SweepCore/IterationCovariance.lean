/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.MotionLabels
public import IsotropicDrift.Foundations.SweepCore.IterationData
import IsotropicDrift.Foundations.SweepCore.OneBallCovariance
import IsotropicDrift.Foundations.SweepCore.LocalResponse
import IsotropicDrift.Foundations.SweepCore.Solenoidal
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Covariance along the sweep generations

The per-ball covariance identities at Section 8 commute with
the sums and the update of the current in Section 8.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ} {O : Mat d} (hO : Homogenization.IsSignedPermutationMatrix O)
variable (z : Fin d → ℤ)

local notation "T" => sweepMotion hO z

/-- Coordinatewise vector sum commutes with the field action. -/
theorem actVec_finsetSum {ι : Type*} (I : Finset ι) (F : ι → Vec d → Vec d) (x : Vec d) :
    actVec O z (fun y => ∑ i ∈ I, F i y) x = ∑ i ∈ I, actVec O z (F i) x := by
  let y := matVecMul O.transpose (x - latticePoint z)
  change Matrix.toLin' O (∑ i ∈ I, F i y) = ∑ i ∈ I, Matrix.toLin' O (F i y)
  exact map_sum (Matrix.toLin' O) _ _

/-- Coordinatewise matrix sum commutes with the field action. -/
theorem actMat_finsetSum {ι : Type*} (I : Finset ι) (F : ι → Vec d → Mat d) (x : Vec d) :
    actMat O z (fun y => ∑ i ∈ I, F i y) x = ∑ i ∈ I, actMat O z (F i) x := by
  unfold actMat
  rw [Matrix.mul_sum, Matrix.sum_mul]

/-- Vector transport is additive. -/
theorem actVec_add (F G : Vec d → Vec d) :
    actVec O z (F + G) = actVec O z F + actVec O z G := by
  funext x
  let y := matVecMul O.transpose (x - latticePoint z)
  change Matrix.toLin' O (F y + G y) = Matrix.toLin' O (F y) + Matrix.toLin' O (G y)
  exact map_add (Matrix.toLin' O) _ _

/-- Matrix transport is additive. -/
theorem actMat_add (F G : Vec d → Mat d) :
    actMat O z (F + G) = actMat O z F + actMat O z G := by
  funext x
  unfold actMat
  change O * (F _ + G _) * O.transpose = O * F _ * O.transpose + O * G _ * O.transpose
  rw [Matrix.mul_add, Matrix.add_mul]

private theorem sweepStage_covariant {Us : Set (Label d)} {j : ℕ}
    {VA W V : Set (Vec d)} (hd : 2 ≤ d) (hU : IsHierarchy (n + 1) Us)
    (hBound : Bornology.IsBounded VA) (hGeom : AttachedClauseI (varthetaD d) (nominalList Us))
    (hV : MeasurableSet V) (hWV : W ⊆ V)
    {F G : Vec d → Vec d} (hFm : Measurable F) (hF : VecMemLp (2 * d : ℕ) V F)
    (hFs : IsDivFreeOn V F) (hG : G =ᵐ[volumeOn (T '' V)] actVec O z F) :
    let Us' := Label.act O z '' Us
    let VA' := T '' VA
    let W' := T '' W
    (sweepStageCurrent n j Us' VA' W' G =ᵐ[volume] actVec O z (sweepStageCurrent n j Us VA W F)) ∧
      sweepStagePotential n j Us' VA' W' G = actMat O z (sweepStagePotential n j Us VA W F) := by
  intro Us' VA' W'
  let S := sweepStageLabels n j Us VA W
  let S' := sweepStageLabels n j Us' VA' W'
  let A := higherUnion (nominalList Us) j
  let A' := higherUnion (nominalList Us') j
  have hFin : S.Finite := (finite_sweep_labels hU hBound).subset (fun _ h => ⟨h.1, h.2.2.1⟩)
  let : Fintype S := hFin.fintype
  let e : S ≃ S' := (Equiv.Set.image _ S (actLabel_injective hO z)).trans
    (Set.equivOfEq (sweepMotion_image_sweepStageLabels (n := n) hO z j Us VA W))
  have hAct (β : S) : (e β).1 = Label.act O z β.1 := rfl
  have hA : T '' A = A' := sweepMotion_image_higherUnion hO z Us j
  have hs (β : S) :
      (sweepLabelCurrent n (e β).1 A' G =ᵐ[volume] actVec O z (sweepLabelCurrent n β.1 A F)) ∧
      sweepLabelPotential n (e β).1 A' G = actMat O z (sweepLabelPotential n β.1 A F) := by
    let B : LBall d := ⟨β.1, β.1.center, β.1.radius⟩
    have hB : B ∈ nominalList Us := ⟨β.1, β.2.1, rfl⟩
    have hβ : B.toLabel = β.1 := by unfold B LBall.toLabel; cases β.1; rfl
    have hb : 0 < B.radius := (hU.1 β.1 β.2.1).1
    have hBV : sweepBall n B.toLabel ⊆ V := hβ.symm ▸ β.2.2.2.2.trans hWV
    have hf := fun i => (hF i).mono_measure (Measure.restrict_mono_set _ hBV)
    have hh := sweepLabel_covariant (n := n) hO z hd hGeom hB hb hFm hf
        (isDivFreeOn_of_subset hBV hV hFs)
    have hj : B.label.generation = j := β.2.2.1
    dsimp only at hh
    rw [hβ, hj, hA, ← hAct β] at hh
    let γ := (e β).1
    have hb' : 0 < γ.radius := by
      change 0 < (e β).1.radius
      rw [hAct β]
      exact hb
    have hd₀ : 0 < d := by omega
    obtain ⟨hμ, _, hgap⟩ := sweepBall_gap (n := n) hd₀ γ hb'
    have hR : γ.radius < sweepRadius n γ :=
      sub_pos.mp ((div_pos (mul_pos hμ hb') (by norm_num : (0 : ℝ) < 4)).trans_le hgap)
    have hround := (sweepBall_eq_eBall_sweepRadius n γ).trans
      (GoodLambda.eBall_eq_roundBall _ (hb'.trans hR))
    have hγV : sweepBall n γ ⊆ T '' V := (e β).2.2.2.2.trans (image_mono hWV)
    have hg : G =ᵐ[volumeOn (euclideanBall γ.center (sweepRadius n γ))] actVec O z F := by
      rw [← hround]
      exact hG.filter_mono (ae_mono (Measure.restrict_mono_set _ hγV))
    have he := sweepLabel_congr γ hb' hR (A := A') (A' := A') rfl hg
    exact ⟨he.1.trans hh.1, he.2.trans hh.2⟩
  have sum_eq {A₀ : Type} [AddCommMonoid A₀] (f : S' → A₀) :
      (∑ᶠ i, f i) = ∑ i : S, f (e i) := by
    rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  have hcurr : sweepStageCurrent n j Us VA W F = fun x => ∑ i : S, sweepLabelCurrent n i.1 A F x :=
      by
    funext x
    exact finsum_eq_sum_of_fintype _
  have hpot : sweepStagePotential n j Us VA W F = fun x => ∑ i : S,
      sweepLabelPotential n i.1 A F x := by
    funext x
    exact finsum_eq_sum_of_fintype _
  constructor
  · rw [hcurr]
    filter_upwards [ae_all_iff.mpr (fun β : S => (hs β).1)] with x hx
    change (∑ᶠ β : S', sweepLabelCurrent n β.1 A' G x) = _
    rw [sum_eq (fun β : S' => sweepLabelCurrent n β.1 A' G x), actVec_finsetSum]
    exact Finset.sum_congr rfl fun β _ => hx β
  · rw [hpot]
    funext x
    change (∑ᶠ β : S', sweepLabelPotential n β.1 A' G x) = _
    rw [sum_eq (fun β : S' => sweepLabelPotential n β.1 A' G x), actMat_finsetSum]
    exact Finset.sum_congr rfl fun β _ => congrFun (hs β).2 x

/-- Accumulating the corrections over any number of steps commutes with
the point action and with transport of the incoming field class. -/
theorem sweepIterate_covariant (hd : 2 ≤ d) {Us Vs : Set (Label d)}
    (hU : IsHierarchy (n + 1) Us) (hUV : ballsSet Us ⊆ ballsSet Vs)
    (hGeom : AttachedClauseI (varthetaD d) (nominalList Us))
    (hContain : ∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs)
    (hSep : ∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
      Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius)))
    {c : Vec d} {R : ℝ} {J₀ : Vec d → Vec d} {VA : Set (Vec d)}
    (hAct : IsActiveUnion Us Vs c R J₀ VA) (hBound : Bornology.IsBounded VA)
    (x : Vec d) {V : Set (Vec d)} (hV : MeasurableSet V) (hAV : VA ⊆ V)
    {J J' : Vec d → Vec d} (hJm : Measurable J)
    (hJ : VecMemLp (2 * d : ℕ) V J) (hs : IsDivFreeOn V J)
    (hJ' : J' =ᵐ[volumeOn (T '' V)] actVec O z J) (k : ℕ) :
    let W := connectedComponentIn (sweepSet n Us VA) x
    let L := sweepIterate n (Label.act O z '' Us) (T '' VA) (T '' W) J' k
    let A := sweepIterate n Us VA W J k
    (L.1 =ᵐ[volume] actVec O z A.1) ∧ L.2 = actMat O z A.2 := by
  intro W L A
  have hd₀ : 0 < d := by omega
  have hWV : W ⊆ V := (sweepComponent_subset_activeComponent hd₀ hAct
    (fun β hβ => (hU.1 β hβ).1) hContain x).trans ((connectedComponentIn_subset VA x).trans hAV)
  dsimp only [L, A]
  clear L A
  induction k with
  | zero =>
    constructor
    · apply Filter.EventuallyEq.of_eq
      change (0 : Vec d → Vec d) = actVec O z 0
      funext y
      change (0 : Vec d) = O.mulVec 0
      rw [Matrix.mulVec_zero]
    · change (0 : Vec d → Mat d) = actMat O z 0
      funext y
      change 0 = O * (0 : Mat d) * O.transpose
      rw [mul_zero, zero_mul]
  | succ k ih =>
    let j := 8 + (k + 1)
    let L := sweepIterate n (Label.act O z '' Us) (T '' VA) (T '' W) J' k
    let A := sweepIterate n Us VA W J k
    let G := fun y => J' y - L.1 y
    let F := fun y => J y - A.1 y
    have he : G =ᵐ[volumeOn (T '' V)] actVec O z F := by
      change J' - L.1 =ᵐ[volumeOn (T '' V)] actVec O z (J - A.1)
      rw [actVec_sub]
      exact hJ'.sub (ae_restrict_of_ae ih.1)
    have hF := sweepIterate_residual_spec hd hU hUV hGeom hContain hSep hAct hBound x hV hAV hJm hJ
        hs k
    have hf := hJm.sub (measurable_sweepIterate_current hd₀ hU hBound (W := W) hJm k)
    have hh := sweepStage_covariant (n := n) (j := j) hO z hd hU hBound hGeom hV hWV hf hF.1 hF.2 he
    constructor
    · change L.1 + sweepStageCurrent n j (Label.act O z '' Us) (T '' VA) (T '' W) G =ᵐ[volume]
        actVec O z (A.1 + sweepStageCurrent n j Us VA W F)
      rw [actVec_add]
      exact ih.1.add hh.1
    · change L.2 + sweepStagePotential n j (Label.act O z '' Us) (T '' VA) (T '' W) G =
        actMat O z (A.2 + sweepStagePotential n j Us VA W F)
      rw [actMat_add, show L.2 = actMat O z A.2 from ih.2, hh.2]
      rfl

end IsotropicDrift.Foundations.SweepCore
