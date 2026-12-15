/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.HomotopyCovariance
public import IsotropicDrift.Foundations.SweepCore.GenerationCorrection
import IsotropicDrift.Foundations.SweepCore.NeumannCovariance
import IsotropicDrift.Foundations.SweepCore.NeumannFlux
import IsotropicDrift.Foundations.SweepCore.SourceCovariance
import IsotropicDrift.Foundations.SweepCore.LocalResponse
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Covariance of the solve on a labelled ball

The quantities in Section 8 transform under the action on the
solve ball, the higher-ball region, and the incoming field.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction DeRham Bogovskii Neumann

variable {d n : ℕ} {O : Mat d} (hO : Homogenization.IsSignedPermutationMatrix O)
variable (z : Fin d → ℤ)

local notation "T" => sweepMotion hO z

private theorem compatible_sweepSource (hd : 2 ≤ d) {c : Vec d} {b R : ℝ} (hb : 0 < b)
    (hR : b < R) {Ω Z : Set (Vec d)} (hΩ : MeasurableSet Ω)
    (hZ : MeasurableSet Z) (hZU : Z ⊆ euclideanBall c R)
    (hgeom : Ω = ∅ ∨ 0 < volume Z) {F : Vec d → Vec d}
    (hFm : Measurable F) (hF : VecMemLp (2 * d : ℕ) (euclideanBall c R) F)
    (hFs : IsDivFreeOn (euclideanBall c R) F) :
    let U := euclideanBall c R
    let s := cutoffDivergence (sweepCollar c b R) F
    ∃ u : H1Function U, IsWeakSolution u (sweepBallSource U Ω Z s) 0 := by
  intro U s
  have hR₀ := hb.trans hR
  have hU := measurableSet_euclideanBall c R
  let P : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)
  have hp : 1 ≤ P := by dsimp [P]; exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hm : MemLp s P (volumeOn U) := ((sweepCollar_data_bound c hb hR hFm hFs U P hF).1).restrict _
  have hs₀ : ∀ x ∉ U, s x = 0 := (sweepCollar_data c hb hR hFm hFs).2.1
  have hsMean : (∫ x, s x) = 0 := (sweepCollar_data c hb hR hFm hFs).2.2.2
  have hh : MeanZeroOn U (sweepBallSource U Ω Z s) ∧ MemLp (sweepBallSource U Ω Z s) P
      (volumeOn U) := by
    classical
    unfold sweepBallSource
    split
    · refine ⟨?_, hm⟩
      unfold MeanZeroOn
      rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hs₀]
    · rename_i hne
      have hZpos := hgeom.resolve_left hne
      have hUt := (volume_euclideanBall_ne_top c hR₀.le).lt_top
      have h := balanceSweepSource_spec hZ hZU hZpos hUt hp (hm.indicator (hU.diff hΩ))
      exact ⟨h.1, h.2.1⟩
  obtain ⟨_, _, hN⟩ := exists_sweepNeumann hd
  obtain ⟨u, hu, _⟩ := hN c hR₀ hh.2 hh.1
  exact ⟨u, hu⟩

private theorem sweepBallCurrent_covariant {c : Vec d} {b R : ℝ} (hb : 0 < b) (hR : b < R)
    (Ω Z : Set (Vec d)) {F : Vec d → Vec d}
    (h : ∃ u : H1Function (euclideanBall c R),
      IsWeakSolution u (sweepBallSource (euclideanBall c R) Ω Z
        (cutoffDivergence (sweepCollar c b R) F)) 0) :
    sweepBallCurrent (T c) b R (T '' Ω) (T '' Z) (actVec O z F) =ᵐ[volume]
      actVec O z (sweepBallCurrent c b R Ω Z F) := by
  obtain ⟨u, hu⟩ := h
  let U := euclideanBall c R
  let U' := euclideanBall (T c) R
  have hU : T '' U = U' := sweepMotion_image_euclideanBall hO z c (hb.trans hR)
  let η := sweepCollar c b R
  let η' := sweepCollar (T c) b R
  let s := cutoffDivergence η F
  let H := sweepBallGradient c b R Ω Z F
  let H' := sweepBallGradient (T c) b R (T '' Ω) (T '' Z) (actVec O z F)
  let v := sweepParentResponse U Ω Z s
  have hs : cutoffDivergence η' (actVec O z F) = actScalar O z s :=
    cutoffDivergence_sweepMotion hO z c hb hR F
  have hH : H' =ᵐ[volume] actVec O z H := by
    unfold H' sweepBallGradient
    rw [hs]
    change sweepNeumannResponse (T c) R (sweepBallSource U' (T '' Ω) (T '' Z) (actScalar O z s))
      =ᵐ[volume] actVec O z H
    rw [← hU, sweepBallSource_covariant hO z]
    exact sweepNeumannResponse_covariant hO z (hb.trans hR) hu
  have hv : sweepParentResponse U' (T '' Ω) (T '' Z) (cutoffDivergence η' (actVec O z F)) =
      actVec O z v := by
    rw [hs, ← hU]
    exact sweepParentResponse_covariant hO z U Ω Z s
  have hT := measurePreserving_sweepMotion hO z
  have hh : ∀ᵐ x ∂volume,
      sweepBallCurrent (T c) b R (T '' Ω) (T '' Z) (actVec O z F) (T x) =
        actVec O z (sweepBallCurrent c b R Ω Z F) (T x) := by
    filter_upwards [hT.quasiMeasurePreserving.ae hH] with x hx
    rw [actVec_sweepMotion hO z]
    unfold sweepBallCurrent
    change U'.indicator (fun y => η' y • actVec O z F y + H' y -
      sweepParentResponse U' (T '' Ω) (T '' Z) (cutoffDivergence η' (actVec O z F)) y) (T x) =
        matVecMul O (U.indicator (fun y => η y • F y + H y - v y) x)
    rw [hv]
    by_cases hUx : x ∈ U
    · have hUx' : T x ∈ U' := by rw [← hU]; exact mem_image_of_mem _ hUx
      rw [indicator_of_mem hUx, indicator_of_mem hUx']
      have hxe : H' (T x) = actVec O z H (T x) := hx
      have hxη : η' (T x) = η x := sweepCollar_sweepMotion hO z c b R x
      rw [hxe, hxη, actVec_sweepMotion hO z, actVec_sweepMotion hO z,
        actVec_sweepMotion hO z]
      have hOO : O.transpose * O = 1 := hO.transpose_mul_self
      let L := (orthoEquiv O hOO).symm
      change η x • L (F x) + L (H x) - L (v x) = L (η x • F x + H x - v x)
      rw [map_sub, map_add, map_smul]
    · have hUx' : T x ∉ U' := fun hx' => hUx ((T).injective.mem_set_image.mp (hU.symm ▸ hx'))
      rw [indicator_of_notMem hUx, indicator_of_notMem hUx']
      change (0 : Vec d) = O.mulVec 0
      rw [Matrix.mulVec_zero]
  have hmap := ((T).measurableEmbedding.ae_map_iff (μ := (volume : Measure (Vec d)))
    (p := fun y => sweepBallCurrent (T c) b R (T '' Ω) (T '' Z) (actVec O z F) y =
      actVec O z (sweepBallCurrent c b R Ω Z F) y)).mpr hh
  rwa [hT.map_eq] at hmap

/-- The selected currents and potentials on a labelled ball transform
with the higher-generation region and the incoming field. -/
theorem sweepLabel_covariant (hd : 2 ≤ d) {Bs : Set (LBall d)}
    (hGeom : AttachedClauseI (varthetaD d) Bs) {B : LBall d} (hB : B ∈ Bs) (hb : 0 < B.radius)
    {F : Vec d → Vec d} (hFm : Measurable F) (hF : VecMemLp (2 * d : ℕ) (sweepBall n B.toLabel) F)
    (hFs : IsDivFreeOn (sweepBall n B.toLabel) F) :
    let A := higherUnion Bs B.label.generation
    let β := B.toLabel
    (sweepLabelCurrent n (Label.act O z β) (T '' A) (actVec O z F) =ᵐ[volume]
      actVec O z (sweepLabelCurrent n β A F)) ∧
    sweepLabelPotential n (Label.act O z β) (T '' A) (actVec O z F) =
      actMat O z (sweepLabelPotential n β A F) := by
  intro A β
  let R := sweepRadius n β
  let U := euclideanBall B.center R
  let Ω := U ∩ A
  let Z := sweepCenters Ω ∩ U
  have hd₀ : 0 < d := by omega
  obtain ⟨hμ, hR₂, hgap⟩ := sweepBall_gap (n := n) hd₀ β hb
  have hbR : B.radius < R :=
    sub_pos.mp ((div_pos (mul_pos hμ hb) (by norm_num : (0 : ℝ) < 4)).trans_le hgap)
  have hR := hb.trans hbR
  have hU : sweepBall n β = U := (sweepBall_eq_eBall_sweepRadius n β).trans
    (GoodLambda.eBall_eq_roundBall _ hR)
  have hUm := measurableSet_euclideanBall B.center R
  have hA : IsOpen A := by
    apply isOpen_iUnion
    intro γ
    apply isOpen_iUnion
    intro _
    exact isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const
  have hΩm := hUm.inter hA.measurableSet
  have hZm := (isClosed_sweepCenters Ω).measurableSet.inter hUm
  have hgeom : Ω = ∅ ∨ 0 < volume Z := by
    rcases hGeom B hB with hr | ⟨P, v, h⟩
    · left
      change U ∩ A = ∅
      rw [← hU]
      exact sweepBall_inter_higherUnion_eq_empty_of_root hd₀ hb hr
    · right
      exact (sweepCenter_volume_ratio hd₀ hb h hR hR₂ hU).2.2.2.1
  have hFU : VecMemLp (2 * d : ℕ) U F := hU ▸ hF
  have hFsU : IsDivFreeOn U F := hU ▸ hFs
  have hh := compatible_sweepSource hd hb hbR hΩm hZm inter_subset_right hgeom hFm hFU hFsU
  have hU' := sweepMotion_image_euclideanBall hO z B.center hR
  have hΩ' : T '' Ω = euclideanBall (T B.center) R ∩ (T '' A) := by
    unfold Ω
    rw [Set.image_inter (T).injective, hU']
  have hZ' : T '' Z = sweepCenters (euclideanBall (T B.center) R ∩ (T '' A)) ∩
      euclideanBall (T B.center) R := by
    unfold Z
    rw [Set.image_inter (T).injective, sweepMotion_image_sweepCenters hO z, hΩ', hU']
  have he := sweepBallCurrent_covariant hO z hb hbR Ω Z hh
  rw [hΩ', hZ', sweepMotion_apply hO z B.center] at he
  have hH : sweepLabelCurrent n (Label.act O z β) (T '' A) (actVec O z F) =ᵐ[volume]
      actVec O z (sweepLabelCurrent n β A F) := he
  refine ⟨hH, ?_⟩
  let K := sweepLabelCurrent n β A F
  let K' := sweepLabelCurrent n (Label.act O z β) (T '' A) (actVec O z F)
  have hKe : roundHomotopy (T B.center) R
      (scaledRoundDensity (T B.center) R (NewtonGreen.radialMollifier (d := d) (1 / 8))) K' =
      roundHomotopy (T B.center) R
        (scaledRoundDensity (T B.center) R (NewtonGreen.radialMollifier (d :=
            d) (1 / 8))) (actVec O z K) := by
    funext x
    ext i j
    unfold roundHomotopy
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hH] with y hy
    rw [show K' y = actVec O z K y from hy]
  have hP := hKe.trans (roundSweepHomotopy_covariant hO z B.center hR K)
  rw [sweepMotion_apply hO z B.center] at hP
  exact hP

end IsotropicDrift.Foundations.SweepCore
