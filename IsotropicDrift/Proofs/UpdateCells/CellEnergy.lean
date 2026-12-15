/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCells.BallEnergy
public import IsotropicDrift.Construction.GeometryInterface
import IsotropicDrift.Proofs.UpdateCells.Caccioppoli
import IsotropicDrift.Proofs.UpdateCells.Cover
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# The energy of the cell solutions, `e.upd.energy`

`‖1_{V_ext} ∇u_{W,p}‖_{L²(3W/2)} ≤ C |p| |W|^{1/2}` on every realization
(Section 11), by the ball estimate on the balls of radius `H/5` which cover `3W/2`.
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open scoped ENNReal Topology
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateCells

variable {d : ℕ}

/-- The constant of `e.upd.energy`. -/
@[expose] noncomputable def cellEnergyConst (d : ℕ) (c : ℝ) : ℝ :=
  Real.sqrt (((8 * d + 1) ^ d : ℕ) * (24 * cellBallConst d c))

variable {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {st : State d}
  {ω : Realization d} {xW : Vec d} {κ : KitConstants d}

/-- **`e.upd.energy`** (Section 11), from the standing facts of the cell estimates. -/
theorem cellSolutionFor_energy_of_standing (hd : 3 ≤ d) (hstand : κ.Standing p)
    (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S n st.labels) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ β ∈ st.labels, ∀ β' ∈ st.labels, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    (hrad : ∀ β ∈ st.labels, cRad d * β.radius ≤ p.rShifted (n + 1) / 10 ^ 6)
    {μ M : ℝ} (hμ : 0 < μ)
    (hA : IsBoundedCoercive (st.coeff ω) (cube xW (2 * p.rShifted (n + 1))) μ M)
    (hAm : AEStronglyMeasurable (st.coeff ω)
      (volume.restrict (cube xW (2 * p.rShifted (n + 1)))))
    (hcE : p.K.cEff ≤ 1 / 8)
    (hclose : ∀ᵐ x ∂volume.restrict
      (cube xW (2 * p.rShifted (n + 1)) \ ballUnion 1.60 st.labels),
      OpNormLe (st.coeff ω x - 1) (2 * p.K.cEff))
    (hramp : ∀ (c : Vec d) (ℓ : ℝ), 0 < ℓ →
      (∀ β ∈ st.labels, (closedEBall β.center (2.10 * β.radius) ∩
        (eBall c (1.14 * ℓ) \ closedEBall c ℓ)).Nonempty → 2.10 * β.radius ≤ 0.0001 * ℓ) →
      ∃ ξ : Vec d → ℝ,
        EucLip (((1.12 - 1.03) * ℓ)⁻¹) ξ ∧
        tsupport ξ ⊆ eBall c (1.14 * ℓ) ∧
        (∀ x ∈ closedEBall c ℓ, ξ x = 1) ∧
        (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ ((1.12 - 1.03) * ℓ)⁻¹) ∧
        ∀ β ∈ st.labels, ∀ x ∈ eBall β.center (2.10 * β.radius), classicalGradient ξ x = 0)
    (hnest : ballUnion 2.50 st.labels ⊆ oldObstacleSet st.labels)
    {pp : Vec d} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsCellSolutionFor p kit n st ω xW pp u Du) :
    vecLpNorm 2 (cube xW (3 / 2 * p.rShifted (n + 1)))
        (vecIndicator (Vext p st.labels) Du) ≤
      ENNReal.ofReal (cellEnergyConst d κ.C * vecEuclideanNorm pp *
        Real.sqrt (p.rShifted (n + 1) ^ d)) := by
  classical
  have hball := cell_ball_energy hd hstand hfill hH hγ hγ' hgap hrad hμ hA hAm hcE hclose
    hramp hu
  have hDu : MemVectorL2On (cube xW (2 * p.rShifted (n + 1))) Du := by
    obtain ⟨DG, h⟩ := hu
    exact h.2.2.2.2.1
  set H := p.rShifted (n + 1) with hHdef
  have hHpos : 0 < H := cellSide_pos p n
  set U := cube xW (2 * H) with hUdef
  set W := cube xW (3 / 2 * H) with hWdef
  have hU : IsOpen U := Foundations.PoincareForms.isOpen_cube _ _
  have hW : IsOpen W := Foundations.PoincareForms.isOpen_cube _ _
  have hWU : W ⊆ U := fun x hx => mem_univ_pi.mpr fun i => by
    obtain ⟨hl, hr⟩ := mem_univ_pi.mp hx i
    exact ⟨by linarith only [hl, hHpos], by linarith only [hr, hHpos]⟩
  have hVm : MeasurableSet (Vext p st.labels) := by
    unfold Vext
    exact isClosed_closure.measurableSet.compl
  set V := Vext p st.labels with hVdef
  set F := vecIndicator V Du with hFdef
  have hFm : MemVectorL2On W F := by
    intro i
    have h1 : MemLp (fun x => Du x i) 2 (volume.restrict W) :=
      (hDu i).mono_measure (Measure.restrict_mono_set volume hWU)
    have h2 := h1.indicator hVm
    refine h2.ae_eq (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ V
    · simp only [indicator_of_mem hx, hFdef, vecIndicator, ite_eq_left hx]
    · simp only [indicator_of_notMem hx, hFdef, vecIndicator, ite_eq_right hx, Pi.zero_apply]
  have hFE : MemLp (fun x => vecEuclideanNorm (F x)) 2 (volume.restrict W) :=
    hFm.memLp_vecEuclideanNorm
  -- the integral of the square
  set K := cellBallConst d κ.C * vecNormSq pp * H ^ d with hKdef
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (cellBallConst_nonneg d κ.C)
    (vecNormSq_nonneg pp)) (by positivity)
  choose ζ hone hint hle using fun k : Fin d → Fin (8 * d + 1) => hball (gridPoint xW H k)
  set E := fun x => vecDot (Du x) (matVecMul (st.coeff ω x) (Du x)) with hEdef
  have hkey : ∀ᵐ x ∂volume.restrict U,
      W.indicator (fun x => vecNormSq (F x)) x ≤ ∑ k, 4 / 3 * (ζ k x ^ 2 * E x) := by
    have hmB : MeasurableSet (ballUnion 1.60 st.labels) := by
      have ho : IsOpen (ballUnion 1.60 st.labels) :=
        isOpen_biUnion fun β _ => isOpen_lt
          (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const
      exact ho.measurableSet
    have hclose' := (ae_restrict_iff' (hU.measurableSet.diff hmB)).mp hclose
    filter_upwards [hA.coercive, ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae hclose'] with x hco hxU hcl
    have hE0 : 0 ≤ E x := (mul_nonneg hμ.le (vecNormSq_nonneg _)).trans (hco _)
    have hterm (k) : 0 ≤ 4 / 3 * (ζ k x ^ 2 * E x) :=
      mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hE0)
    by_cases hxW : x ∈ W
    swap
    · rw [indicator_of_notMem hxW]
      exact Finset.sum_nonneg fun k _ => hterm k
    rw [indicator_of_mem hxW]
    by_cases hxV : x ∈ V
    swap
    · have hz : F x = 0 := ite_eq_right hxV
      have h0 : vecNormSq (0 : Vec d) = 0 := by
        simp only [vecNormSq, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      rw [hz, h0]
      exact Finset.sum_nonneg fun k _ => hterm k
    have hFx : F x = Du x := ite_eq_left hxV
    have hnot : x ∉ ballUnion 1.60 st.labels := by
      intro hx
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
      have hr := (hH.1.1 β hβ).1
      change vecEuclideanNorm (x - β.center) < 1.60 * β.radius at hxβ
      have h25 : x ∈ ballUnion 2.50 st.labels := by
        refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
        change vecEuclideanNorm (x - β.center) < 2.50 * β.radius
        linarith only [hxβ, hr]
      exact hxV (subset_closure (hnest h25))
    have hnear := hcl ⟨hxU, hnot⟩
    have hlow : 3 / 4 * vecNormSq (Du x) ≤ E x :=
      (near_identity_bounds (by linarith only [hcE] : 2 * p.K.cEff ≤ 1 / 4) hnear (Du x)).1
    obtain ⟨k, hk⟩ := exists_gridPoint (by omega : 0 < d) xW hHpos hxW
    have h1 : vecNormSq (F x) ≤ 4 / 3 * (ζ k x ^ 2 * E x) := by
      rw [hFx, hone k x hk, one_pow, one_mul]
      linarith only [hlow]
    exact h1.trans (Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ k))
  have hFsq : IntegrableOn (fun x => vecNormSq (F x)) W :=
    integrableOn_vecDot_of_memVectorL2On hFm hFm
  have hindic : Integrable (W.indicator fun x => vecNormSq (F x)) (volume.restrict U) := by
    refine (integrable_indicator_iff hW.measurableSet).mpr ?_
    unfold IntegrableOn
    rw [Measure.restrict_restrict hW.measurableSet, inter_eq_left.mpr hWU]
    exact hFsq
  have hsumint : Integrable (fun x => ∑ k, 4 / 3 * (ζ k x ^ 2 * E x)) (volume.restrict U) :=
    integrable_finsetSum _ fun k _ => Integrable.const_mul (hint k) _
  have hmono := integral_mono_ae hindic hsumint hkey
  rw [setIntegral_indicator hW.measurableSet, inter_eq_right.mpr hWU,
    integral_finsetSum _ fun k _ => Integrable.const_mul (hint k) _] at hmono
  have hsum : (∑ k, ∫ x in U, 4 / 3 * (ζ k x ^ 2 * E x)) ≤
      (((8 * d + 1) ^ d : ℕ) : ℝ) * (24 * K) := by
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin d → Fin (8 * d + 1))),
        ∫ x in U, 4 / 3 * (ζ k x ^ 2 * E x) ≤ 24 * K := fun k _ => by
      rw [integral_const_mul]
      have h2 : ∫ x in U, ζ k x ^ 2 * E x ≤ 18 * K := hle k
      linarith only [h2]
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
  have htotal := hmono.trans hsum
  -- conclusion
  set R := cellEnergyConst d κ.C * vecEuclideanNorm pp * Real.sqrt (H ^ d) with hRdef
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (vecEuclideanNorm_nonneg _))
    (Real.sqrt_nonneg _)
  have hR2 : R ^ 2 = (((8 * d + 1) ^ d : ℕ) : ℝ) * (24 * K) := by
    have hpp : vecEuclideanNorm pp ^ 2 = vecNormSq pp := by
      unfold vecEuclideanNorm
      rw [Real.sq_sqrt (vecNormSq_nonneg pp)]
    rw [hRdef, mul_pow, mul_pow, hpp, Real.sq_sqrt (by positivity)]
    unfold cellEnergyConst
    rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (cellBallConst_nonneg d κ.C))), hKdef]
    ring
  have hsq : ∫ x in W, vecEuclideanNorm (F x) ^ 2 ≤ R ^ 2 := by
    rw [hR2]
    refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => ?_)) htotal
    unfold vecEuclideanNorm
    exact Real.sq_sqrt (vecNormSq_nonneg _)
  unfold vecLpNorm
  rw [hFE.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := ENNReal.toReal_ofNat 2
  rw [h2]
  have he : ∫ x in W, ‖vecEuclideanNorm (F x)‖ ^ (2 : ℝ) =
      ∫ x in W, vecEuclideanNorm (F x) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.rpow_two])
  rw [he]
  have h0 : 0 ≤ ∫ x in W, vecEuclideanNorm (F x) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  refine (Real.rpow_le_rpow h0 hsq (by norm_num)).trans_eq ?_
  rw [← Real.rpow_two, ← Real.rpow_mul hR0]
  norm_num

end IsotropicDrift.UpdateCells

end
