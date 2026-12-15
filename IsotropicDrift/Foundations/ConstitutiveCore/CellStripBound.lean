/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.H1.Algebra
public import IsotropicDrift.Foundations.ConstitutiveCore.FillGeometry
public import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
public import IsotropicDrift.Foundations.CoarseGrainedMore.AdmissibleIdentity
public import IsotropicDrift.Frozen.Defs.CgBlock
public import IsotropicDrift.Frozen.Defs.Vec2
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentEnergy
import IsotropicDrift.Foundations.ConstitutiveCore.FillEnergy
import IsotropicDrift.Foundations.ConstitutiveCore.MinimizerEnergy
import IsotropicDrift.Foundations.ConstitutiveCore.StripPairing
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import PDEFoundation.Ambient.EllipticNormalization

/-!
# The quantitative strip contribution

The saturated strip is charged only for energy on its enlargement,
with loss (lambda_*^{-1/2}) (Section 11).
-/

public section

open Filter MeasureTheory Set Matrix PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U Q E M : Set (Vec d)} {kit : Kit d}

/-- The density of the local energy measure (dmu) in Section 11. -/
@[expose] noncomputable def constitutiveDensity (u : ℝ) (c : Vec d → Mat d)
    (DV DG : Vec d → Vec d) (F : Vec d → ℝ) (x : Vec d) : ℝ :=
  vecDot (DV x) (matVecMul (symmPart (c x)) (DV x)) + vecNormSq (DG x) + u ^ 2 * F x ^ 2

private theorem sqrt_bound {a b C : ℝ} (hC : 0 ≤ C) (h : a ≤ C ^ 2 * b) :
    Real.sqrt a ≤ C * Real.sqrt b := by
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

private theorem strip_numeric {r X Y L d₀ q a J w : ℝ}
    (hr : 1 ≤ r) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL : 0 ≤ L) (hd : 0 ≤ d₀)
    (hq : q ≤ 4 * L * Y) (ha : a ≤ 4 * r * X)
    (hJ : J ≤ 4 * d₀ * X) (hw : w ≤ 4 * L * Y)
    (ha₀ : 0 ≤ a) (hw₀ : 0 ≤ w) :
    q * a + J * w ≤ 16 * (1 + d₀) * L * r * X * Y := by
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hq₁ := mul_le_mul hq ha ha₀ (by positivity : 0 ≤ 4 * L * Y)
  have hJ₁ := mul_le_mul hJ hw hw₀ (by positivity : 0 ≤ 4 * d₀ * X)
  have hJ₂ : (4 * d₀ * X) * (4 * L * Y) ≤ r * ((4 * d₀ * X) * (4 * L * Y)) :=
    le_mul_of_one_le_left (by positivity) hr
  exact (add_le_add hq₁ (hJ₁.trans hJ₂)).trans_eq (by ring)

/-- The strip terms in Section 11, with the energy measured on any saturated
enlargement of the strip containing the integration region. -/
theorem setIntegral_constitutive_strip_le
    (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S N H) (hU : IsFillWindow U) (hUb : Bornology.IsBounded U)
    (hfin : (labelsInside H 3.6 (fillComponents H U)).Finite)
    (hsupp : ∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
      closedEBall β.center (0.51 * (cRad d * β.radius)))
    (hflat : FlatSpec κ kit.currentRep)
    (G V W : H1Function U) (hw : IsW10pIn 2 U (V - G).toFun (V - G).grad)
    (hW : W.toFun = fun x => G x + cutFill kit H U (fun y => V y - G y) x)
    (hW₀ : W.grad =ᵐ[volume.restrict (U ∩ fillBalls H 3.20)] 0)
    {c : Vec d → Mat d} {F : Vec d → ℝ}
    (hq : VecMemLp 2 U (fun x => matVecMul (c x) (V.grad x)))
    (hF : MemLp F 2 (volume.restrict U))
    (heq : ∀ φ : H10Function U,
      ∫ x in U, vecDot (matVecMul (c x) (V.grad x)) (φ.grad x) = ∫ x in U, F x * φ x)
    (hclose : ∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H), OpNormLe (c x - 1) (2 * p.K.cEff))
    (hpos : ∀ᵐ x ∂volume.restrict U,
      0 ≤ vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
    (hE : MeasurableSet E) (hEU : E ⊆ U)
    (hSat : ∀ x ∈ E, x ∈ fillBalls H 10 →
      closure (connectedComponentIn (fillBalls H 10) x) ⊆ U ∧
      connectedComponentIn (fillBalls H 10) x ⊆ E)
    (hMQ : M ⊆ Q) (hME : M ⊆ E)
    {B : Vec d → Mat d} {lam L : ℝ} (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hB : EllipticOn Q B (lam / 2) L) (hQ : Bornology.IsBounded Q)
    {a J : Vec d → Vec d} (ha : VecMemLp 2 Q a) (hJ : VecMemLp 2 Q J)
    (hAvg : (⨍ x in Q, vec2 (a x) (J x) ⬝ᵥ (cgBlock (B x) *ᵥ vec2 (a x) (J x))) ≤ 8)
    (hBext : ∀ᵐ x ∂volume.restrict (Q \ fillBalls H 3.20),
      (∀ i j, |B x i j| ≤ 2) ∧ (∀ v : Vec d, (1 / 2) * vecNormSq v ≤ cgSymmNormSq (B x) v)) :
    let qhat := constitutiveQhat kit H U (fun x => matVecMul (c x) (V.grad x)) F
    let μ := constitutiveDensity (uStar H U) c V.grad G.grad F
    |∫ x in M, vecDot (qhat x) (a x) - vecDot (J x) (W.grad x)| ≤
      (16 * (1 + Real.sqrt (1 + 8 * (d : ℝ) ^ 2))) * κ.C ^ (N + 1) *
        lam ^ (-(1 / 2 : ℝ)) * Real.sqrt (volume.real Q) * Real.sqrt (∫ x in E, μ x) := by
  intro qhat μ
  let K := fillBalls H 3.20
  let F₂ := fun x => uStar H U ^ 2 * F x ^ 2
  let G₂ := fun x => vecNormSq (G.grad x)
  let e := fun x => vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))
  let C := κ.C ^ (N + 1)
  have hC : 1 ≤ C := one_le_pow₀ κ.one_le_C
  have hCκ : κ.C ≤ C := le_self_pow₀ κ.one_le_C (by omega)
  have hv : IntegrableOn e E := by
    have he (x : Vec d) : e x = vecDot (matVecMul (c x) (V.grad x)) (V.grad x) := by
      dsimp only [e]
      rw [PDE.vecDot_symmPart_matVecMul, vecDot_comm]
    rw [funext he]
    exact (integrableOn_vecDot_of_memVectorL2On hq V.gradMemL2).mono_set hEU
  have hg : IntegrableOn G₂ E := (integrableOn_vecNormSq_of_memVectorL2On G.gradMemL2).mono_set hEU
  have hfU : IntegrableOn F₂ U := hF.integrable_sq.const_mul _
  have hf : IntegrableOn F₂ E := hfU.mono_set hEU
  have hμ : IntegrableOn μ E := (hv.add hg).add hf
  have hμ₀ : 0 ≤ ∫ x in E, μ x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hEU) hpos] with x hx
    exact add_nonneg (add_nonneg hx (vecNormSq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hqE := setIntegral_constitutiveQhat_energy_le hH hU.1 hUb hsupp hflat hq V.gradMemL2 hF
    heq hclose hpos hE hEU hSat
  have hκ : 0 ≤ κ.C := zero_le_one.trans κ.one_le_C
  have hqμ : (∫ x in E, vecNormSq (qhat x)) ≤ (4 * C) ^ 2 * ∫ x in E, μ x := by
    have hmono : (∫ x in E, e x + F₂ x) ≤ ∫ x in E, μ x :=
      integral_mono (hv.add hf) hμ fun _ => add_le_add_left (le_add_of_nonneg_right (vecNormSq_nonneg _)) _
    have h := hqE.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ hCκ _) (by norm_num)) hμ₀)
  have h3 : fillBalls H 3.6 ⊆ fillBalls H 10 := by
    intro x hx
    obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨β, hβ, (show vecEuclideanNorm (x - β.center) < _ from hb).trans
      (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))⟩
  have hSat' (x : Vec d) (hx : x ∈ E) (hHx : x ∈ fillBalls H 3.6) :
      U ∩ connectedComponentIn (fillBalls H 3.6) x ⊆ E := fun _ hz =>
    (hSat x hx (h3 hHx)).2 (connectedComponentIn_mono x h3 hz.2)
  have hgE := setIntegral_filled_gradient_energy_le hstand hfill hH hU hUb hfin G V W hw hW
    hq hclose hpos hEU hSat'
  have hgμ : (∫ x in E, vecNormSq (W.grad x)) ≤ (4 * C) ^ 2 * ∫ x in E, μ x := by
    have hmono : (∫ x in E, e x + G₂ x) ≤ ∫ x in E, μ x :=
      integral_mono (hv.add hg) hμ fun _ => le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact (hgE.trans (mul_le_mul_of_nonneg_left hmono (by positivity))).trans
      (mul_le_mul_of_nonneg_right (by rw [mul_pow]; nlinarith only [sq_nonneg C]) hμ₀)
  obtain ⟨hgrad, hj⟩ := minimizer_energy_bounds hB hQ ha hJ hAvg (sdiff_subset : Q \ K ⊆ Q) hBext
  let r := lam ^ (-(1 / 2 : ℝ))
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hlam.le _
  have hrSq : r ^ 2 = lam⁻¹ := by
    dsimp only [r]
    rw [← Real.rpow_two, ← Real.rpow_mul hlam.le,
      show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
  have hr : 1 ≤ r := by
    apply le_of_sq_le_sq _ hr₀
    rw [one_pow, hrSq]
    exact one_le_inv₀ hlam |>.mpr hlam₁
  have haμ : (∫ x in Q, vecNormSq (a x)) ≤ (4 * r) ^ 2 * volume.real Q := by
    rw [mul_pow, hrSq, ← div_eq_mul_inv, div_mul_eq_mul_div]
    apply (le_div_iff₀ hlam).mpr
    norm_num
    linarith only [hgrad]
  let d₀ := Real.sqrt (1 + 8 * (d : ℝ) ^ 2)
  have hd₀ : 0 ≤ 1 + 8 * (d : ℝ) ^ 2 := by positivity
  have hjμ : (∫ x in Q \ K, vecNormSq (J x)) ≤ (4 * d₀) ^ 2 * volume.real Q := by
    dsimp only [d₀]
    rw [mul_pow, Real.sq_sqrt hd₀]
    norm_num
    exact hj
  have hqL := (constitutiveQhat_weak_and_local_pairing hH hU.1 hUb hsupp hflat hq hF heq).1
  have hK : MeasurableSet K := (isOpen_biUnion fun β _ => isOpen_eBall β.center _).measurableSet
  have hz : W.grad =ᵐ[volume.restrict (M ∩ K)] 0 :=
    ae_mono (Measure.restrict_mono_set volume (inter_subset_inter_left _ (hME.trans hEU))) hW₀
  refine (abs_setIntegral_strip_pairing_le hMQ hME hK
    (fun i => (hqL i).mono_measure (Measure.restrict_mono_set volume hEU)) ha hJ
    (fun i => (W.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hEU)) hz).trans ?_
  exact strip_numeric hr (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (zero_le_one.trans hC)
    (Real.sqrt_nonneg _) (sqrt_bound (by positivity) hqμ) (sqrt_bound (by positivity) haμ)
    (sqrt_bound (by positivity) hjμ) (sqrt_bound (by positivity) hgμ) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end IsotropicDrift.Foundations.ConstitutiveCore
