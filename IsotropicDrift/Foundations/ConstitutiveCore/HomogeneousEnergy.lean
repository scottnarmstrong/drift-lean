/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CutFill
public import PDEFoundation.Sobolev.H1.Algebra
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentEnergy
import IsotropicDrift.Foundations.ConstitutiveCore.FillEnergy
import IsotropicDrift.Foundations.ConstitutiveCore.InteriorGrid
import IsotropicDrift.Foundations.ConstitutiveCore.L2Sizes
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Measure.LpPower
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Unforced energy bounds on the window and its interior

The flattened current is estimated on the saturation of the depth-`l`
region. The filled gradient is estimated on the whole window, and the
coercivity floor bounds the unfilled gradient (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  {N : ℕ} {H : Set (Label d)}

/-- In the unforced case the two filled gradients have norm at most
`4 κ.C^(N+1) D₀` on their respective regions. The global unfilled gradient
uses the reciprocal square root of the floor (Section 11). -/
theorem constitutive_homogeneous_energy_bounds
    (hd : 0 < d) (hstand : κ.Standing p)
    (hfill : FillIISpec κ p kit.fillComp) (hflat : FlatSpec κ kit.currentRep)
    (hH : IsAdmissibleHierarchy p.S N H)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    (hsupp : ∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
      closedEBall β.center (0.51 * (cRad d * β.radius)))
    {c₀ : Vec d} {L l lam : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hu : 22 * uStar H (cube c₀ L) < l) :
    let U := cube c₀ L
    let B := {x ∈ U | l ≤ Metric.infDist x (frontier U)}
    ∀ G V W : H1Function U, IsW10pIn 2 U (V - G).toFun (V - G).grad →
    W.toFun = (fun x => G.toFun x + cutFill kit H U (V - G).toFun x) →
    ∀ {c : Vec d → Mat d},
    (∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H), OpNormLe (c x - 1) (2 * p.K.cEff)) →
    (∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (c x)) ξ)) →
    let q := fun x => matVecMul (c x) (V.grad x)
    VecMemLp 2 U q →
    (∀ φ : H10Function U, ∫ x in U, vecDot (q x) (φ.grad x) = 0) →
    let qhat := constitutiveQhat kit H U q 0
    let E := ∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))
    let D₀ := Real.sqrt E + (vecLpNorm 2 U G.grad).toReal
    Real.sqrt (∫ x in B, vecNormSq (qhat x)) ≤ 4 * κ.C ^ (N + 1) * D₀ ∧
    Real.sqrt (∫ x in U, vecNormSq (W.grad x)) ≤ 4 * κ.C ^ (N + 1) * D₀ ∧
    Real.sqrt (∫ x in U, vecNormSq (V.grad x)) ≤ lam ^ (-(1 / 2 : ℝ)) * D₀ := by
  intro U B G V W hz hW c hclose hfloor q hq hq₀ qhat E D₀
  let e := fun x => vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))
  let C := κ.C ^ (N + 1)
  have hC : 1 ≤ C := one_le_pow₀ κ.one_le_C
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hpos : ∀ᵐ x ∂volume.restrict U, 0 ≤ e x := hfloor.mono fun _ hx =>
    (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hx _)
  have hEs : IntegrableOn e U := by
    have he (x) : e x = vecDot (q x) (V.grad x) :=
      (vecDot_symmPart_matVecMul _ _).trans (vecDot_comm _ _)
    rw [funext he]
    exact integrableOn_vecDot_of_memVectorL2On hq V.gradMemL2
  have hE : 0 ≤ E := integral_nonneg_of_ae hpos
  have hD₀ : 0 ≤ D₀ := add_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hED : Real.sqrt E ≤ D₀ := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hCo := PoincareForms.isOpen_cube c₀ L
  have hCbd := (PoincareForms.isOpenBoundedConvexDomain_cube c₀ L).isBoundedDomain.isBounded
  have hU : IsFillWindow U := ⟨hCo, Or.inl ⟨c₀, L, hL, rfl⟩⟩
  have hfin := finite_labelsInside_fillComponents hH hCbd hg hg' hgap
  let A := saturateTen H B
  obtain ⟨_, hA, hBA, hAU, hSat⟩ :=
    saturateTen_interior hH hg hg' hgap (constitutive_cube_ne_univ hd c₀ L) hu
  have hqEq : ∀ φ : H10Function U, (∫ x in U, vecDot (q x) (φ.grad x)) =
      ∫ x in U, (0 : Vec d → ℝ) x * φ x := by
    intro φ
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using hq₀ φ
  have hq' := (constitutiveQhat_weak_and_local_pairing hH hCo hCbd hsupp hflat hq MemLp.zero hqEq).1
  have heA := setIntegral_constitutiveQhat_energy_le hH hCo hCbd hsupp hflat hq V.gradMemL2
    MemLp.zero hqEq hclose hpos hA hAU hSat
  simp only [Pi.zero_apply, zero_pow two_ne_zero, mul_zero, add_zero] at heA
  have heA' : (∫ x in A, e x) ≤ E :=
    setIntegral_mono_set hEs hpos (Eventually.of_forall hAU)
  have hqC : Real.sqrt (∫ x in A, vecNormSq (qhat x)) ≤ 4 * κ.C * Real.sqrt E := by
    refine (Real.sqrt_le_sqrt (heA.trans (mul_le_mul_of_nonneg_left heA' (by positivity)))).trans_eq ?_
    rw [show (16 * κ.C ^ 2 : ℝ) = (4 * κ.C) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (by norm_num) (zero_le_one.trans κ.one_le_C))]
  have hκC : κ.C ≤ C := le_self_pow₀ κ.one_le_C (Nat.succ_ne_zero N)
  have hw := setIntegral_filled_gradient_energy_le hstand hfill hH hU hCbd hfin G V W hz hW hq
    hclose hpos Subset.rfl (fun _ _ _ => inter_subset_left)
  have hG : (vecLpNorm 2 U G.grad).toReal ^ 2 = ∫ x in U, vecNormSq (G.grad x) := by
    have h : MemVectorL2On U G.grad := G.gradMemL2
    rw [vecLpNorm, toReal_eLpNorm_two_sq_eq_integral_sq h.memLp_vecEuclideanNorm]
    simp only [vecEuclideanNorm_sq]
  have hwD : (∫ x in U, e x + vecNormSq (G.grad x)) ≤ D₀ ^ 2 := by
    rw [integral_add hEs (integrableOn_vecNormSq_of_memVectorL2On G.gradMemL2), ← hG]
    change E + (vecLpNorm 2 U G.grad).toReal ^ 2 ≤ D₀ ^ 2
    dsimp only [D₀]
    nlinarith only [Real.sq_sqrt hE, mul_nonneg (Real.sqrt_nonneg E)
      (show 0 ≤ (vecLpNorm 2 U G.grad).toReal from ENNReal.toReal_nonneg)]
  have hwC : Real.sqrt (∫ x in U, vecNormSq (W.grad x)) ≤ 4 * C * D₀ := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    refine hw.trans ((mul_le_mul_of_nonneg_left hwD (by positivity)).trans ?_)
    change 10 * C ^ 2 * D₀ ^ 2 ≤ (4 * C * D₀) ^ 2
    nlinarith only [mul_nonneg (sq_nonneg C) (sq_nonneg D₀)]
  refine ⟨?_, hwC, ?_⟩
  · have hm : MemVectorL2On A qhat := fun i =>
      (hq' i).mono_measure (Measure.restrict_mono_set volume hAU)
    exact (sqrt_setIntegral_vecNormSq_mono hm hBA).trans (hqC.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hκC (by norm_num)) hED (Real.sqrt_nonneg _) (by positivity)))
  have hlamR : lam ^ (-(1 / 2 : ℝ)) = Real.sqrt lam⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hlam.le, Real.rpow_neg hlam.le]
  have hv := integral_mono_ae ((integrableOn_vecNormSq_of_memVectorL2On V.gradMemL2).const_mul lam)
    hEs (hfloor.mono fun x hx => hx (V.grad x))
  rw [integral_const_mul] at hv
  have hv' : (∫ x in U, vecNormSq (V.grad x)) ≤ lam⁻¹ * E := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hlam).mpr ((mul_comm _ _).le.trans hv)
  rw [hlamR]
  refine (Real.sqrt_le_sqrt hv').trans ?_
  rw [Real.sqrt_mul (inv_nonneg.mpr hlam.le)]
  exact mul_le_mul_of_nonneg_left hED (Real.sqrt_nonneg _)

end IsotropicDrift.Foundations.ConstitutiveCore
