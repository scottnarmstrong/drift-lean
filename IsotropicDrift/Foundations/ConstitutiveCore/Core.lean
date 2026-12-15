/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.ConstitutiveCore.StripBudget
import IsotropicDrift.Foundations.ConstitutiveCore.PartA
import IsotropicDrift.Foundations.ConstitutiveCore.PartB
import IsotropicDrift.Foundations.ConstitutiveCore.Thresholds
import IsotropicDrift.Foundations.RoughDrift.Coefficients
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Ambient.EllipticNormalization

/-!
# The constitutive comparison `constitutive_core`

Internal conditional form of `t.constitutive` (Section 11).
The constants are chosen in the order of `d.parameters`: a dimensional constant `C`,
then the kit constants, the dimensional constants `K`, the depth base `C_d`
(`E.cDepth ≥ C · max(1, √ stripBudget) · C_kit²`), then the base exponent threshold `M`, and
only then the scale parameters, the kit, the stage `(N, ℋ)` and the data
`(U, l, σ, λ_*, e_*, 𝐜, Z)`.

The hypotheses are `FillIISpec` (Section 8) and `FlatSpec` (Section 8) for the
kit; the standing relations `c_eff ≤ c_⋆`, `R_⋆ ≤ R_sep/(2 C_rad C_attach) − 1` of Section 8
and the separation threshold on `R_sep` of Section 7 are conditions on the dimensional
constants chosen before `C_d` and `M`.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

/-- The scalar `θ` of `t.constitutive` is nonnegative. -/
private theorem theta_nonneg {u lam l : ℝ} (hu : 0 ≤ u) (hlam : 0 < lam) (hl : 0 < l) :
    0 ≤ (if u = 0 then (0 : ℝ) else lam ^ (-(1 / 2 : ℝ)) * ((1 + u) / l) ^ (1 / 2 : ℝ)) := by
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg hlam.le _)
      (Real.rpow_nonneg (div_nonneg (by linarith only [hu]) hl.le) _)

/-- **`constitutive_core`**, the internal form of `t.constitutive` (Section 11). -/
theorem constitutive_core (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (κ : KitConstants d) (K : DimensionalConstants d) {α : ℝ}, 1 < α →
      K.cEff ≤ κ.cStar → κ.RStar ≤ K.rSep / (2 * cRad d * cAttach d) - 1 →
      90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep →
      ∀ E : ExtraConstants d,
      C * max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) * κ.C ^ 2 ≤ E.cDepth →
      ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ (η Lam : ℝ) (kit : Kit d),
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      FillIISpec κ p kit.fillComp → FlatSpec κ kit.currentRep →
      ∀ (N : ℕ) (H : Set (Label d)) (xU : PDE.Vec d) (LU l σ lamS eS : ℝ)
        (c : PDE.Vec d → PDE.Mat d) (Z : Set (PDE.Vec d)),
      ConstitutiveHyp p N H xU LU l σ lamS eS c Z →
      ConstitutiveConcl kit p N H xU LU l σ lamS eS c Z := by
  obtain ⟨CA, hCA, PA⟩ := constitutive_part_a hd
  obtain ⟨CB, hCB, PB⟩ := constitutive_part_b hd
  refine ⟨CA * CB, one_le_mul_of_one_le_of_one_le hCA hCB, ?_⟩
  intro κ K α hα hcs hRs hsep E hE
  obtain ⟨M, hM⟩ := exists_constitutive_scale_threshold hd hα κ hsep
  refine ⟨max M (κ.mThr K α), ?_⟩
  intro S hS η Lam kit p hfill hflat N H xU LU l σ lamS eS c Z hh
  obtain ⟨h0, h100, hgS, hsum, hsumle, hadm⟩ := hM S ((le_max_left _ _).trans hS)
  have hstand : κ.Standing p :=
    ⟨hd, hcs, hRs, hgS, hsum, hsumle, (le_max_right M (κ.mThr K α)).trans hS⟩
  have hH : IsAdmissibleHierarchy p.S N H := hh.2.2.2.2.2.2.2.2.1
  obtain ⟨hgap, hsupp⟩ := hadm N H hH
  have hκ1 := κ.one_le_C
  have hcD : 1 ≤ E.cDepth := E.one_le_cDepth
  have hmax : 1 ≤ max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) := le_max_left _ _
  have ha : 1 ≤ CB * κ.C := one_le_mul_of_one_le_of_one_le hCB hκ1
  have hapos : 0 < CB * κ.C := zero_lt_one.trans_le ha
  have hdB : E.cDepth / (CB * κ.C) ≤ E.cDepth :=
    div_le_self (zero_le_one.trans hcD) ha
  have hDA : CA * max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) * κ.C ≤
      E.cDepth / (CB * κ.C) := by
    rw [le_div_iff₀ hapos]
    refine le_trans (le_of_eq (by ring)) hE
  have hDB : κ.C ≤ E.cDepth / (CB * κ.C) := by
    rw [le_div_iff₀ hapos]
    have h1 : 1 ≤ CA * max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) :=
      one_le_mul_of_one_le_of_one_le hCA hmax
    have h2 : 0 ≤ CB * κ.C ^ 2 := by positivity
    refine le_trans ?_ hE
    calc κ.C * (CB * κ.C) = 1 * (CB * κ.C ^ 2) := by ring
      _ ≤ (CA * max 1 (Real.sqrt (stripBudgetConstant d K.rSep))) * (CB * κ.C ^ 2) :=
        mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
  have hpowA : (E.cDepth / (CB * κ.C)) ^ (N + 1) ≤ E.cDepth ^ (N + 1) :=
    pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hcD) hapos.le) hdB _
  have hpowB : CB * κ.C * (E.cDepth / (CB * κ.C)) ^ (N + 1) ≤ E.cDepth ^ (N + 1) := by
    have h : E.cDepth = E.cDepth / (CB * κ.C) * (CB * κ.C) := by field_simp
    calc CB * κ.C * (E.cDepth / (CB * κ.C)) ^ (N + 1)
        ≤ (CB * κ.C) ^ (N + 1) * (E.cDepth / (CB * κ.C)) ^ (N + 1) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ ha (Nat.succ_ne_zero N)) (by positivity)
      _ = (E.cDepth / (CB * κ.C) * (CB * κ.C)) ^ (N + 1) := by rw [mul_pow]; ring
      _ = _ := by rw [← h]
  intro g F DG V DV hF hsol Vflat qhat uS θ D0
  have hA := PA hstand hfill hflat hDA N H h0 h100 hgap hsupp xU LU l σ lamS eS c Z hh
    g F DG V DV hF hsol
  obtain ⟨y₀, DVf, hV1, hV2, hV3, hV4, hsumA⟩ := hA
  obtain ⟨⟨j, hj⟩, -, hσ1, hσ2, hlam, -, he0, -, -, hu, hmeas, ⟨Mc, hMc⟩, ⟨lam₀, hlam₀, hcoer⟩, hclose, -⟩ := hh
  have hl : 0 < l := by rw [hj]; positivity
  have hu0 : 0 ≤ uStar H (cube xU LU) := uStar_nonneg hH
  have hθ : 0 ≤ θ := theta_nonneg hu0 hlam hl
  have hD0 : 0 ≤ D0 := add_nonneg (add_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
    (mul_nonneg hu0 ENNReal.toReal_nonneg)
  have hX : 0 ≤ (Real.sqrt eS + θ) * D0 +
      (l + uS * lamS ^ (-(1 / 2 : ℝ))) * (eLpNorm F 2 (volume.restrict (cube xU LU))).toReal :=
    add_nonneg (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) hθ) hD0)
      (mul_nonneg (add_nonneg hl.le (mul_nonneg hu0 (Real.rpow_nonneg hlam.le _)))
        ENNReal.toReal_nonneg)
  refine ⟨⟨y₀, DVf, hV1, hV2, hV3, hsumA.trans ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right hpowA hX
  intro hZ hF0 hfloor xW H' pp hxU hLU h40 hg W' κ'
  subst hZ hLU
  obtain rfl : F = fun _ => 0 := funext hF0
  obtain ⟨gval, ggrad, gweak, vval, vgrad, vweak, hz, heq₀⟩ := hsol
  let G : H1Function (cube xU (2 * H')) :=
    ⟨freeFill kit H xU (2 * H') g.toFun, DG, gval, ggrad, gweak⟩
  let V₁ : H1Function (cube xU (2 * H')) := ⟨V, DV, vval, vgrad, vweak⟩
  let W₁ : H1Function (cube xU (2 * H')) := ⟨Vflat, DVf, hV1, hV2, hV3⟩
  have hGeq : G.toFun = freeFill kit H xU (2 * H') (vecDot pp) := by
    change freeFill kit H xU (2 * H') g.toFun = _
    rw [hg]
  have hq : VecMemLp 2 (cube xU (2 * H')) (fun x => matVecMul (c x) (V₁.grad x)) := by
    have hc' := RoughDrift.isBoundedCoercive_of hmeas hMc (hcoer.mono fun _ hx ξ =>
      (hx ξ).trans_eq (vecDot_symmPart_matVecMul _ _))
    exact hc'.memVectorL2On_matVecMul V₁.gradMemL2
  have hq₀ : ∀ φ : H10Function (cube xU (2 * H')),
      ∫ x in cube xU (2 * H'), vecDot (matVecMul (c x) (V₁.grad x)) (φ.grad x) = 0 := by
    intro φ
    simpa only [Pi.zero_apply, add_zero, zero_mul, integral_zero] using (heq₀ φ).2.2
  have hm := hsumA
  have heL : (eLpNorm (fun _ : PDE.Vec d => (0 : ℝ)) 2
      (volume.restrict (cube xU (2 * H')))).toReal = 0 := by simp
  simp only [Set.disjoint_empty, true_and, heL, mul_zero, add_zero] at hm
  have hB := PB hstand hfill hflat hH h0 h100 hgap hsupp xU hl h40 ⟨hσ1, hσ2⟩ hlam he0 hDB hu
    c pp G V₁ W₁ hGeq hz rfl hV4 hclose hfloor hq hq₀ y₀ hm
  obtain ⟨hB1, hB2⟩ := hB
  have hH' : 0 < H' := (mul_pos (by norm_num) hl).trans_le h40
  have hs : 0 ≤ Real.sqrt eS + θ + (l / H') ^ (1 / 2 : ℝ) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg _) hθ) (Real.rpow_nonneg (div_nonneg hl.le hH'.le) _)
  have hK : CB * κ.C * (E.cDepth / (CB * κ.C)) ^ (N + 1) *
      (Real.sqrt eS + θ + (l / H') ^ (1 / 2 : ℝ)) ≤ κ' :=
    mul_le_mul_of_nonneg_right hpowB hs
  have hKH : CB * κ.C * (E.cDepth / (CB * κ.C)) ^ (N + 1) *
      (Real.sqrt eS + θ + (l / H') ^ (1 / 2 : ℝ)) * H' * vecEuclideanNorm pp ≤
      κ' * H' * vecEuclideanNorm pp :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hH'.le) (vecEuclideanNorm_nonneg _)
  refine ⟨hB1.trans (ENNReal.ofReal_le_ofReal hKH), fun t => (hB2 t).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hKH (Real.sqrt_nonneg _)

end IsotropicDrift.Foundations.ConstitutiveCore
