/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CurrentComponentBound
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower

/-!
# Current energy on a union of whole components

The localized (L²) norm of the modified current is controlled by the
solution energy and the weighted source on the same region
(Section 11).
-/

public section

open MeasureTheory Filter Set Function PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)} {kit : Kit d}

private theorem vecLpNorm_sq_of_memL2 {S : Set (Vec d)} {q : Vec d → Vec d}
    (hq : MemVectorL2On S q) :
    (vecLpNorm 2 S q).toReal ^ 2 = ∫ x in S, vecNormSq (q x) := by
  rw [vecLpNorm, toReal_eLpNorm_two_sq_eq_integral_sq hq.memLp_vecEuclideanNorm]
  simp only [vecEuclideanNorm_sq]

private theorem square_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  sq_le_sq.mpr (by simpa only [abs_of_nonneg ha, abs_of_nonneg (ha.trans h)] using h)

private theorem sq_bound_of_sum {a b f E u C : ℝ} (ha : 0 ≤ a)
    (h₁ : a ≤ C * (b + u * f)) (h₂ : b ^ 2 ≤ 8 * E) :
    a ^ 2 ≤ 16 * C ^ 2 * (E + u ^ 2 * f ^ 2) := by
  calc
    _ ≤ (C * (b + u * f)) ^ 2 := square_mono ha h₁
    _ ≤ C ^ 2 * (2 * (b ^ 2 + (u * f) ^ 2)) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
      nlinarith only [sq_nonneg (b - u * f)]
    _ ≤ _ := by
      rw [mul_pow, show 16 * C ^ 2 * (E + u ^ 2 * f ^ 2) =
        C ^ 2 * (16 * (E + u ^ 2 * f ^ 2)) by ring]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
      linarith only [h₂, mul_nonneg (sq_nonneg u) (sq_nonneg f)]

/-- The current bound on saturated measurable subsets from Section 11, in
squared unnormalized form. An admissible subset contains every whole
component it meets, and such components have closure in the window. -/
theorem setIntegral_constitutiveQhat_energy_le (hH : IsAdmissibleHierarchy p.S N H)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hsupp : ∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
      closedEBall β.center (0.51 * (cRad d * β.radius)))
    (hflat : FlatSpec κ kit.currentRep)
    {a : Vec d → Mat d} {v : Vec d → Vec d} {f : Vec d → ℝ}
    (hq : VecMemLp 2 U (fun x => matVecMul (a x) (v x)))
    (hv : VecMemLp 2 U v) (hf : MemLp f 2 (volume.restrict U))
    (heq : ∀ φ : H10Function U,
      ∫ x in U, vecDot (matVecMul (a x) (v x)) (φ.grad x) = ∫ x in U, f x * φ x)
    (hclose : ∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H), OpNormLe (a x - 1) (2 * p.K.cEff))
    (hpos : ∀ᵐ x ∂volume.restrict U, 0 ≤ vecDot (v x) (matVecMul (symmPart (a x)) (v x)))
    {E : Set (Vec d)} (hE : MeasurableSet E) (hEU : E ⊆ U)
    (hSat : ∀ x ∈ E, x ∈ fillBalls H 10 →
      closure (connectedComponentIn (fillBalls H 10) x) ⊆ U ∧
      connectedComponentIn (fillBalls H 10) x ⊆ E) :
    let qhat := constitutiveQhat kit H U (fun x => matVecMul (a x) (v x)) f
    ∫ x in E, vecNormSq (qhat x) ≤ (16 * κ.C ^ 2) *
      ∫ x in E, vecDot (v x) (matVecMul (symmPart (a x)) (v x)) + uStar H U ^ 2 * f x ^ 2 := by
  intro qhat
  let q := fun x => matVecMul (a x) (v x)
  let e := fun x => vecDot (v x) (matVecMul (symmPart (a x)) (v x))
  let u := uStar H U
  let K := 16 * κ.C ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hK₈ : 8 ≤ K := by
    have h := square_mono zero_le_one κ.one_le_C
    calc
      (8 : ℝ) ≤ 16 * 1 := by norm_num
      _ ≤ K := mul_le_mul_of_nonneg_left (by simpa only [one_pow] using h) (by norm_num)
  have hu : 0 ≤ u := uStar_nonneg hH
  have hqhat := (constitutiveQhat_weak_and_local_pairing hH hU hUb hsupp hflat hq hf heq).1
  have hmQ {S : Set (Vec d)} (hS : S ⊆ U) : MemVectorL2On S qhat := fun i =>
    (hqhat i).mono_measure (Measure.restrict_mono_set volume hS)
  have hm {S : Set (Vec d)} (hS : S ⊆ U) : MemVectorL2On S q := fun i =>
    (hq i).mono_measure (Measure.restrict_mono_set volume hS)
  have hEInt : IntegrableOn e U := by
    have h (x : Vec d) : e x = vecDot (q x) (v x) := by
      dsimp only [e, q]
      rw [vecDot_symmPart_matVecMul, vecDot_comm]
    rw [show e = fun x => vecDot (q x) (v x) from funext h]
    exact integrableOn_vecDot_of_memVectorL2On hq hv
  have hFInt : IntegrableOn (fun x => u ^ 2 * f x ^ 2) U := hf.integrable_sq.const_mul _
  have hInt : IntegrableOn (fun x => e x + u ^ 2 * f x ^ 2) U := hEInt.add hFInt
  have hNear {S : Set (Vec d)} (hs : S ⊆ U \ ballUnion 1.60 H) :
      ∀ᵐ x ∂volume.restrict S, vecNormSq (q x) ≤ 8 * e x := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hs) hclose] with x hx
    have hpert : OpNormLe (a x - 1) (1 / 8) := fun w =>
      (hx w).trans (mul_le_mul_of_nonneg_right (by linarith only [p.K.cEff_le])
        (vecEuclideanNorm_nonneg _))
    exact vecNormSq_flux_le_8_mul_energy hpert (v x)
  have hComponent (x : Vec d) (hcl : closure (connectedComponentIn (fillBalls H 10) x) ⊆ U) :
      let C := connectedComponentIn (fillBalls H 10) x
      ∫ t in C, vecNormSq (qhat t) ≤ K * ∫ t in C, e t + u ^ 2 * f t ^ 2 := by
    intro C
    let S := C \ ballUnion 1.60 H
    have hCU : C ⊆ U := subset_closure.trans hcl
    have hSU : S ⊆ U := sdiff_subset.trans hCU
    have hS : S ⊆ U \ ballUnion 1.60 H := fun _ hx => ⟨hCU hx.1, hx.2⟩
    have bnd := current_component_norm_le hH hU hUb hsupp hflat hq hf heq hcl
    have hmS := (hm hSU).memLp_vecEuclideanNorm
    have hfC := hf.mono_measure (Measure.restrict_mono_set volume hCU)
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := κ.C))
        (ENNReal.add_ne_top.mpr ⟨hmS.eLpNorm_ne_top,
          ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := u)) hfC.eLpNorm_ne_top⟩)) bnd
    have hκ : 0 ≤ κ.C := zero_le_one.trans κ.one_le_C
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hmS.eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfC.eLpNorm_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ, ENNReal.toReal_ofReal hu] at hto
    have heS : (vecLpNorm 2 S q).toReal ^ 2 ≤ 8 * ∫ t in C, e t := by
      rw [vecLpNorm_sq_of_memL2 (hm hSU)]
      calc
        _ ≤ ∫ t in S, 8 * e t := integral_mono_ae
          (integrableOn_vecNormSq_of_memVectorL2On (hm hSU)) ((hEInt.mono_set hSU).const_mul _)
          (hNear hS)
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hEInt.mono_set hCU)
            (ae_mono (Measure.restrict_mono_set volume hCU) hpos) (Eventually.of_forall sdiff_subset))
            (by norm_num)
    have hs := sq_bound_of_sum ENNReal.toReal_nonneg hto heS
    rw [vecLpNorm_sq_of_memL2 (hmQ hCU), toReal_eLpNorm_two_sq_eq_integral_sq hfC] at hs
    rw [integral_add (hEInt.mono_set hCU) (hFInt.mono_set hCU), integral_const_mul]
    exact hs
  classical
  let Cs : Set (Set (Vec d)) := {C | ∃ x ∈ fillBalls H 10 ∩ E, C = connectedComponentIn (fillBalls H 10) x}
  have hfin : Cs.Finite :=
    finite_components_meeting (by norm_num) le_rfl hH (hUb.subset hEU)
  let : Fintype Cs := hfin.fintype
  let A (i : Cs) := i.val
  let B := E \ fillBalls H 10
  have hA (i : Cs) : IsOpen (A i) := by
    obtain ⟨x, _, h⟩ := i.property
    change IsOpen i.val
    rw [h]
    exact (isOpen_biUnion fun β (_ : β ∈ H) =>
      isOpen_eBall β.center (10 * (cRad d * β.radius))).connectedComponentIn
  have hAE (i : Cs) : A i ⊆ E := by
    obtain ⟨x, hx, h⟩ := i.property
    change i.val ⊆ E
    rw [h]
    exact (hSat x hx.2 hx.1).2
  have hAB : (⋃ i, A i) = E ∩ fillBalls H 10 := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨y, _, he⟩ := i.property
      change x ∈ i.val at hi
      exact ⟨hAE i hi, connectedComponentIn_subset _ _ (he ▸ hi)⟩
    · rintro x ⟨hxE, hxH⟩
      exact mem_iUnion.mpr ⟨⟨_, x, ⟨hxH, hxE⟩, rfl⟩, mem_connectedComponentIn hxH⟩
  have hdisj : Pairwise (Disjoint on A) := by
    intro i j hne
    obtain ⟨x, _, hx⟩ := i.property
    obtain ⟨y, _, hy⟩ := j.property
    refine disjoint_left.mpr fun z hzi hzj => hne (Subtype.ext ?_)
    change z ∈ i.val at hzi
    change z ∈ j.val at hzj
    exact hx.trans ((connectedComponentIn_eq (hx ▸ hzi)).trans
      ((connectedComponentIn_eq (hy ▸ hzj)).symm.trans hy.symm))
  have hTen : MeasurableSet (fillBalls H 10) :=
    (isOpen_biUnion fun β (_ : β ∈ H) => isOpen_eBall β.center _).measurableSet
  have hp : E ∩ (⋃ i, A i) = ⋃ i, A i :=
    inter_eq_right.mpr (iUnion_subset hAE)
  have hp' : E \ (⋃ i, A i) = B := by
    rw [hAB, inter_comm]
    exact sdiff_inter_self_eq_sdiff
  have hBE : B ⊆ U \ ballUnion 1.60 H := by
    intro x hx
    refine ⟨hEU hx.1, fun hb => hx.2 ?_⟩
    obtain ⟨β, hβ, hh⟩ := mem_iUnion₂.mp hb
    have hr := (hH.1.1 β hβ).1
    have hRad : 1 ≤ cRad d := by
      unfold cRad
      have h : (0 : ℝ) ≤ 12 ^ d := by positivity
      linarith only [h]
    have hh' : 1.60 * β.radius ≤ 10 * (cRad d * β.radius) := by
      linarith only [mul_le_mul_of_nonneg_right hRad hr.le, hr]
    exact mem_iUnion₂.mpr ⟨β, hβ, (show vecEuclideanNorm (x - β.center) < 1.60 * β.radius from hh).trans_le hh'⟩
  have hB : ∫ x in B, vecNormSq (qhat x) ≤ K * ∫ x in B, e x + u ^ 2 * f x ^ 2 := by
    rw [integral_congr_ae (show (fun x => vecNormSq (qhat x)) =ᵐ[volume.restrict B]
      fun x => vecNormSq (q x) by
        filter_upwards [ae_restrict_mem (hE.diff hTen)] with x hx
        exact congrArg vecNormSq (constitutiveQhat_eq_of_not_interior kit (fun h => hx.2 h.1) q f))]
    rw [← integral_const_mul]
    refine integral_mono_ae (integrableOn_vecNormSq_of_memVectorL2On (hm (hBE.trans sdiff_subset)))
      ((hInt.mono_set (hBE.trans sdiff_subset)).const_mul _) ?_
    filter_upwards [hNear hBE, ae_mono (Measure.restrict_mono_set volume (hBE.trans sdiff_subset)) hpos]
      with x hx he
    exact hx.trans ((mul_le_mul_of_nonneg_right hK₈ he).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hK))
  have hQa := integrableOn_vecNormSq_of_memVectorL2On (hmQ hEU)
  have heA := hInt.mono_set hEU
  rw [← integral_inter_add_sdiff (isOpen_iUnion hA).measurableSet hQa,
    ← integral_inter_add_sdiff (isOpen_iUnion hA).measurableSet heA, hp, hp',
    integral_iUnion_fintype (fun i => (hA i).measurableSet) hdisj (fun i => hQa.mono_set (hAE i)),
    integral_iUnion_fintype (fun i => (hA i).measurableSet) hdisj (fun i => heA.mono_set (hAE i)),
    mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ => by
    obtain ⟨x, hx, h⟩ := i.property
    change (∫ t in i.val, vecNormSq (qhat t)) ≤ K * ∫ t in i.val, e t + u ^ 2 * f t ^ 2
    rw [h]
    exact hComponent x (hSat x hx.2 hx.1).1) hB

end IsotropicDrift.Foundations.ConstitutiveCore
