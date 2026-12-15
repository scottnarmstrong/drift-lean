/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCells.CellSolution
public import IsotropicDrift.Frozen.Defs.BallUnion
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Proofs.UpdateCells.MaxBound
import IsotropicDrift.Proofs.UpdateCells.Dirichlet
import IsotropicDrift.Proofs.UpdateCells.Caccioppoli
import IsotropicDrift.Proofs.UpdateCells.Cover
import IsotropicDrift.Foundations.ConstitutiveCore.AffineFillGradient
import IsotropicDrift.Foundations.ConstitutiveCore.FillPlateau
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.FixedObstacle.Scales
import PDEFoundation.Sobolev.Ch4.LipschitzWeak
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# The energy of a cell solution on one ball

The equation is tested with `ζ² (u_{W,p} - G)` (Section 11), where `ζ` is the ramp
of the quotient distance (`l.quotient`) collapsing the balls `B̄_{2.10 r̃_β}(x_β)`
(`exists_conductor_quotient_ramp`), equal to `1` on the ball of radius `H/5` about `y` and
vanishing off the ball of radius `1.14 H/5`.
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open scoped ENNReal Topology
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateCells

variable {d : ℕ}

/-- The constant of the maximum bound, `2 (√d + 8)`. -/
@[expose] noncomputable def cellMaxConst (d : ℕ) : ℝ := 2 * (Real.sqrt d + 8)

/-- The bound on the energy integrand of one ball, for the constant `c` of the free fill. -/
@[expose] noncomputable def cellBallConst (d : ℕ) (c : ℝ) : ℝ :=
  196 * c ^ 2 + (56 * cellMaxConst d) ^ 2

/-- The constant of the maximum bound is nonnegative. -/
theorem cellMaxConst_nonneg (d : ℕ) : 0 ≤ cellMaxConst d := by
  unfold cellMaxConst
  positivity

/-- The constant of one ball is nonnegative. -/
theorem cellBallConst_nonneg (d : ℕ) (c : ℝ) : 0 ≤ cellBallConst d c := by
  unfold cellBallConst
  positivity

variable {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {st : State d}
  {ω : Realization d} {xW : Vec d} {κ : KitConstants d}

/-- The energy of the cell solution on one covering ball (Section 11). -/
theorem cell_ball_energy (hd : 3 ≤ d) (hstand : κ.Standing p)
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
    {pp : Vec d} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsCellSolutionFor p kit n st ω xW pp u Du) (y : Vec d) :
    ∃ ζ : Vec d → ℝ, (∀ x ∈ closedEBall y (p.rShifted (n + 1) / 5), ζ x = 1) ∧
      IntegrableOn (fun x => ζ x ^ 2 * vecDot (Du x) (matVecMul (st.coeff ω x) (Du x)))
        (cube xW (2 * p.rShifted (n + 1))) ∧
      ∫ x in cube xW (2 * p.rShifted (n + 1)),
          ζ x ^ 2 * vecDot (Du x) (matVecMul (st.coeff ω x) (Du x)) ≤
        18 * (cellBallConst d κ.C * vecNormSq pp * p.rShifted (n + 1) ^ d) := by
  have hmax := cellSolutionFor_max_of_standing hd hstand hfill hH hγ hγ' hgap hrad hμ hA hAm hu
  obtain ⟨DG, h⟩ := hu
  set H := p.rShifted (n + 1) with hHdef
  have hHpos : 0 < H := cellSide_pos p n
  have hL : 0 < 2 * H := mul_pos two_pos hHpos
  set U := cube xW (2 * H) with hUdef
  have hU : IsOpen U := Foundations.PoincareForms.isOpen_cube _ _
  have hUb :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
      (2 * H)).isBoundedDomain.isBounded
  have hsize : 8 * uStar st.labels U ≤ 2 * H := eight_uStar_le hrad
  set G := freeFill kit st.labels xW (2 * H) (vecDot pp) with hGdef
  -- the datum
  obtain ⟨G₁, -, hG₁f, hG₁g, -⟩ := exists_h1_datum_of_isDirichletSolution h
  have hgradb := Foundations.ConstitutiveCore.affineFreeFill_gradient_le (kit := kit)
    (by omega : 0 < d) hstand hfill hH hγ hγ' hgap hL hsize pp G₁ hG₁f
  obtain ⟨w, hwv, -⟩ : ∃ w : H1Function U, w.toFun = vecDot pp ∧ w.grad = fun _ => pp :=
    Foundations.ConstitutiveCore.exists_h1_linear_datum hU hUb pp
  have hplat := Foundations.ConstitutiveCore.freeFill_gradient_zero (kit := kit)
    (by omega : 0 < d) hstand hfill hH hγ hγ' hgap hL hsize w G₁ (by rw [hG₁f, hwv])
  rw [hG₁g] at hgradb hplat
  -- the cutoff
  have hℓ : 0 < H / 5 := by positivity
  have hsmall : ∀ β ∈ st.labels, (closedEBall β.center (2.10 * β.radius) ∩
      (eBall y (1.14 * (H / 5)) \ closedEBall y (H / 5))).Nonempty →
      2.10 * β.radius ≤ 0.0001 * (H / 5) := by
    intro β hβ _
    have hr := (hH.1.1 β hβ).1.le
    have hc : 1 ≤ cRad d := by
      unfold cRad
      linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
    have h1 := (le_mul_of_one_le_left hr hc).trans (hrad β hβ)
    linarith only [h1, hHpos]
  obtain ⟨ζ, hlip, hsupp, hone, hDζ, hzero⟩ := hramp y (H / 5) hℓ hsmall
  have hlip0 : 0 ≤ ((1.12 - 1.03) * (H / 5))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (by norm_num) hℓ.le)
  have hLip56 : ((1.12 - 1.03) * (H / 5))⁻¹ ≤ 56 / H := by
    rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos (by norm_num) hℓ) hHpos]
    linarith only [hHpos]
  have hζout (x : Vec d) (hx : x ∉ eBall y (1.14 * (H / 5))) :
      ζ x = 0 ∧ classicalGradient ζ x = 0 := by
    have hns : x ∉ tsupport ζ := fun hm => hx (hsupp hm)
    refine ⟨image_eq_zero_of_notMem_tsupport hns, ?_⟩
    funext i
    rw [classicalGradient_apply, fderiv_of_notMem_tsupport ℝ hns]
    rfl
  have hζb (x : Vec d) : |ζ x| ≤ 14 := by
    by_cases hx : x ∈ eBall y (1.14 * (H / 5))
    · have hy : ζ y = 1 := hone y (by
        change vecEuclideanNorm (y - y) ≤ H / 5
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact hℓ.le)
      have h1 := hlip x y
      rw [hy] at h1
      have h2 : ((1.12 - 1.03) * (H / 5))⁻¹ * vecEuclideanNorm (x - y) ≤
          ((1.12 - 1.03) * (H / 5))⁻¹ * (1.14 * (H / 5)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hx) hlip0
      have h3 : ((1.12 - 1.03) * (H / 5))⁻¹ * (1.14 * (H / 5)) ≤ 13 := by
        rw [inv_mul_le_iff₀ (mul_pos (by norm_num) hℓ)]
        linarith only [hℓ]
      have h4 := abs_sub_abs_le_abs_sub (ζ x) 1
      rw [abs_one] at h4
      linarith only [h1, h2, h3, h4]
    · rw [(hζout x hx).1, abs_zero]
      norm_num
  -- the pointwise alternative
  have hcr : (1 : ℝ) ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hmeasB : MeasurableSet (ballUnion 1.60 st.labels) := by
    have ho : IsOpen (ballUnion 1.60 st.labels) :=
      isOpen_biUnion fun β _ => isOpen_lt
        (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
    exact ho.measurableSet
  have hpt : ∀ᵐ x ∂volume.restrict U,
      (∀ q : Vec d, 0 ≤ vecDot q (matVecMul (st.coeff ω x) q)) ∧
      ((DG x = 0 ∧ classicalGradient ζ x = 0) ∨
        ∃ δ : ℝ, δ ≤ 1 / 4 ∧ OpNormLe (st.coeff ω x - 1) δ) := by
    have hclose' := (ae_restrict_iff' (hU.measurableSet.diff hmeasB)).mp hclose
    have hplat' := (ae_restrict_iff' (hU.measurableSet.inter
      (isOpen_biUnion fun β _ => isOpen_lt
        (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const : IsOpen (fillBalls st.labels 3.20)).measurableSet)).mp hplat
    filter_upwards [hA.coercive, ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae hclose', ae_restrict_of_ae hplat'] with x hco hxU hcl hpl
    refine ⟨fun q => (mul_nonneg hμ.le (vecNormSq_nonneg q)).trans (hco q), ?_⟩
    by_cases hx : x ∈ ballUnion 1.60 st.labels
    · left
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
      have hr := (hH.1.1 β hβ).1
      change vecEuclideanNorm (x - β.center) < 1.60 * β.radius at hxβ
      have h32 : x ∈ fillBalls st.labels 3.20 := by
        refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
        change vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius)
        have h1 := le_mul_of_one_le_left hr.le hcr
        linarith only [hxβ, h1, hr]
      refine ⟨hpl ⟨hxU, h32⟩, hzero β hβ x ?_⟩
      change vecEuclideanNorm (x - β.center) < 2.10 * β.radius
      linarith only [hxβ, hr]
    · right
      exact ⟨2 * p.K.cEff, by linarith only [hcE], hcl ⟨hxU, hx⟩⟩
  obtain ⟨hint, hintR, hle⟩ := energy_estimate hU hA h hlip0 hlip hζb hDζ hpt
  refine ⟨ζ, hone, hint, hle.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  -- the right-hand side
  set K := cellBallConst d κ.C * vecNormSq pp with hK
  have hK0 : 0 ≤ K := mul_nonneg (cellBallConst_nonneg d κ.C) (vecNormSq_nonneg pp)
  set B := eBall y (1.14 * (H / 5)) with hBdef
  have hBm : MeasurableSet B := (isOpen_lt
    (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const : IsOpen B).measurableSet
  have hbound : ∀ᵐ x ∂volume.restrict U,
      ζ x ^ 2 * vecNormSq (DG x) + (u x - G x) ^ 2 * vecNormSq (classicalGradient ζ x) ≤
        B.indicator (fun _ => K) x := by
    filter_upwards [hgradb, hmax] with x hg hm
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have hpp : vecNormSq pp = vecEuclideanNorm pp ^ 2 := by
        unfold vecEuclideanNorm
        rw [Real.sq_sqrt (vecNormSq_nonneg pp)]
      have hsq (v : Vec d) : vecNormSq v = vecEuclideanNorm v ^ 2 := by
        unfold vecEuclideanNorm
        rw [Real.sq_sqrt (vecNormSq_nonneg v)]
      have h1 : ζ x ^ 2 * vecNormSq (DG x) ≤ 196 * κ.C ^ 2 * vecNormSq pp := by
        have ha : ζ x ^ 2 ≤ 14 ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hζb x) 2
        have hb : vecNormSq (DG x) ≤ (κ.C * vecEuclideanNorm pp) ^ 2 := by
          rw [hsq]
          exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hg 2
        refine (mul_le_mul ha hb (vecNormSq_nonneg _) (by norm_num)).trans_eq ?_
        rw [hpp]
        ring
      have h2 : (u x - G x) ^ 2 * vecNormSq (classicalGradient ζ x) ≤
          (56 * cellMaxConst d) ^ 2 * vecNormSq pp := by
        have ha : (u x - G x) ^ 2 ≤ (cellMaxConst d * vecEuclideanNorm pp * H) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hm 2
        have hb : vecNormSq (classicalGradient ζ x) ≤ (56 / H) ^ 2 := by
          rw [hsq]
          exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) ((hDζ x).trans hLip56) 2
        refine (mul_le_mul ha hb (vecNormSq_nonneg _) (sq_nonneg _)).trans_eq ?_
        rw [hpp]
        field_simp
      refine (add_le_add h1 h2).trans_eq ?_
      rw [hK]
      unfold cellBallConst
      ring
    · obtain ⟨hz, hDz⟩ := hζout x hx
      rw [indicator_of_notMem hx, hz, hDz]
      have h0 : vecNormSq (0 : Vec d) = 0 := by
        simp only [vecNormSq, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      rw [h0]
      simp
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hconst : Integrable (B.indicator fun _ => K) (volume.restrict U) :=
    (integrable_const K).indicator hBm
  refine (integral_mono_ae hintR hconst hbound).trans ?_
  rw [integral_indicator_const K hBm, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  have hsub : B ⊆ cube y H :=
    eBall_subset_cube y (by linarith only [hHpos])
  have hvol : volume.restrict U B ≤ ENNReal.ofReal (H ^ d) := by
    refine (Measure.restrict_le_self B).trans ?_
    exact (measure_mono hsub).trans_eq (volume_cube_le y hHpos.le)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol

end IsotropicDrift.UpdateCells

end
