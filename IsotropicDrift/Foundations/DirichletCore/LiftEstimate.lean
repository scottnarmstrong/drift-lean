/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.FormEnergy
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
import IsotropicDrift.Foundations.DirichletCore.LiftEnergy
import IsotropicDrift.Foundations.DirichletCore.CutFillEnergy
import IsotropicDrift.Foundations.DirichletCore.WeightedSobolev
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower
import PDEFoundation.Ambient.EllipticNormalization

/-!
# Energy of the drift-free lift and its flattening

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.Truncation
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

private theorem formMagnitude_bound_two {d : ℕ} {S : Mat d} {v : Vec d}
    (h : vecEuclideanNorm (matVecMul S v) ≤ 2 * vecEuclideanNorm v) :
    formMagnitude S v ≤ 2 * vecEuclideanNorm v := by
  apply (Real.sqrt_le_left (mul_nonneg two_pos.le (vecEuclideanNorm_nonneg _))).mpr
  exact ((le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)).trans
    ((mul_le_mul_of_nonneg_left h (vecEuclideanNorm_nonneg _)).trans (by
      nlinarith only [sq_nonneg (vecEuclideanNorm v)]))

private theorem scalar_two_eq_sqrt {d : ℕ} {U : Set (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    (eLpNorm f 2 (volume.restrict U)).toReal = Real.sqrt (∫ x in U, f x ^ 2) := by
  rw [← toReal_eLpNorm_two_sq_eq_integral_sq hf, Real.sqrt_sq ENNReal.toReal_nonneg]

private theorem energy_root_le {A G D F : ℝ} (hG : 0 ≤ G)
    (hD : 0 ≤ D) (hF : 0 ≤ F)
    (h : A ^ 2 ≤ 3 * G * A + F * (D * (A + 2 * G))) :
    A ≤ 3 * (G + D * F) := by
  by_cases hg : A ≤ G
  · have hh := mul_nonneg hD hF
    linarith only [hg, hh, hG]
  · have hAp : 0 < A := hG.trans_lt (lt_of_not_ge hg)
    apply le_of_mul_le_mul_right _ hAp
    calc
      A * A = A ^ 2 := (pow_two _).symm
      _ ≤ 3 * G * A + F * (D * (A + 2 * G)) := h
      _ ≤ 3 * G * A + F * (D * (3 * A)) := by
        have h1 : D * (A + 2 * G) ≤ D * (3 * A) :=
          mul_le_mul_of_nonneg_left (by linarith only [lt_of_not_ge hg]) hD
        have h2 := mul_le_mul_of_nonneg_left h1 hF
        linarith only [h2]
      _ = _ := by ring

/-- The two energy bounds of e.end.energy follow from the cut-fill estimate
and the lift energy test. The alternative in the proof is exactly the zero
source case or the empty exceptional cover case. -/
theorem exists_lift_and_flat_energy_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
      (xU : Vec d) {R : ℝ}, 0 < R →
      let U := cube xU R
      IsAdmissibleHierarchy p.S n H →
      Bornology.IsBounded
        (⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y) →
      ∀ {gap : ℝ}, 0 ≤ gap → gap ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ gap * (cRad d * γ.radius)) →
      ∀ {κ : KitConstants d} {kit : Kit d}, FillIISpec κ p kit.fillComp → κ.Standing p →
      ∀ {r M L : ℝ}, 0 < r → 8 * uStar H U < r → 1 ≤ M → 1 ≤ L →
      κ.C ^ (n + 1) ≤ M → L ^ 2 * r ≤ R →
      ∀ {c : Vec d → Mat d} {k B : ℝ}, 0 < k → RoughDrift.IsBoundedCoercive c U k B →
      (∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
        (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
          3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2) →
      ∀ {F : Vec d → ℝ}, MemLp F 2 (volume.restrict U) →
      ((F =ᵐ[volume.restrict U] 0) ∨ ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
        vecEuclideanNorm v ≤ L * formMagnitude (symmPart (c x)) v) →
      ∀ (V G Vflat : H1Function U),
      SameTrace V G → IsWeakSolution U c 0 F V →
      (∀ᵐ x ∂volume.restrict (U ∩ fillBalls H 3.20), G.grad x = 0) →
      (Vflat.toFun = fun x => G.toFun x +
        cutFill kit H U (fun y => V.toFun y - G.toFun y) x) →
      let D := Real.sqrt (∫ x in U, vecNormSq (G.grad x)) + R * Real.sqrt (∫ x in U, F x ^ 2)
      Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))) ≤ C * M * D ∧
      Real.sqrt (∫ x in U, vecNormSq (Vflat.grad x)) ≤ C * M ^ 2 * D := by
  obtain ⟨Cs, hCs, hS⟩ := exists_weighted_cutFill_sobolev d hd
  let C₁ := 3 * max 1 Cs
  let C := 7 + 3 * C₁
  have hC₁ : 3 ≤ C₁ := by dsimp only [C₁]; linarith only [le_max_left 1 Cs]
  have hCs' : 3 * Cs ≤ C₁ := by dsimp only [C₁]; linarith only [le_max_right 1 Cs]
  have hC : 0 ≤ C := by dsimp only [C]; linarith only [hC₁]
  refine ⟨C, hC, ?_⟩
  intro p n H xU R hR U hH hAb gap hg hg' hgap κ kit hfill hStanding r M L hr hrad hM hL hk hscale
    c k B hk₀ hc hOff F hF hFloor V G Vflat hVG hV hG₀ hVflat D
  let A := Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
  let Gn := Real.sqrt (∫ x in U, vecNormSq (G.grad x))
  let Fn := Real.sqrt (∫ x in U, F x ^ 2)
  have hMn := zero_le_one.trans hM
  have hGn : 0 ≤ Gn := Real.sqrt_nonneg _
  have hFn : 0 ≤ Fn := Real.sqrt_nonneg _
  have hAn : 0 ≤ A := Real.sqrt_nonneg _
  have hU : IsOpen U := PoincareForms.isOpen_cube xU R
  have hWin : IsFillWindow U := ⟨hU, Or.inl ⟨xU, R, hR, rfl⟩⟩
  let P := fillBalls H 3.20
  have hPo : IsOpen P := isOpen_biUnion fun β _ => isOpen_eBall β.center _
  have hOut : ∀ᵐ x ∂volume.restrict U, x ∈ U \ P →
      (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
        3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2 :=
    ae_restrict_of_ae ((ae_restrict_iff' (hU.measurableSet.diff hPo.measurableSet)).mp hOff)
  have hZero : ∀ᵐ x ∂volume.restrict U, x ∈ U ∩ P → G.grad x = 0 :=
    ae_restrict_of_ae ((ae_restrict_iff' (hU.inter hPo).measurableSet).mp hG₀)
  have hFlux : ∀ᵐ x ∂volume.restrict U, G.grad x ≠ 0 →
      vecEuclideanNorm (matVecMul (c x) (V.grad x)) ≤
        3 * Real.sqrt (vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))) := by
    filter_upwards [hOut, hZero, ae_restrict_mem hU.measurableSet] with x ho hz hx hn
    have hNP : x ∉ P := fun hp => hn (hz ⟨hx, hp⟩)
    exact (le_add_of_nonneg_left (vecEuclideanNorm_nonneg _)).trans ((ho ⟨hx, hNP⟩).1 _)
  let A_G := fun x => formMagnitude (symmPart (c x)) (G.grad x)
  have hA_G := (memLp_formMagnitude_energy hc hk₀.le G.gradMemL2).1
  have hGbound : (eLpNorm A_G 2 (volume.restrict U)).toReal ≤ 2 * Gn := by
    have hp : ∀ᵐ x ∂volume.restrict U, ‖A_G x‖ ≤ 2 * ‖vecEuclideanNorm (G.grad x)‖ := by
      filter_upwards [hOut, hZero, ae_restrict_mem hU.measurableSet] with x ho hz hx
      have hAG : 0 ≤ A_G x := Real.sqrt_nonneg _
      rw [Real.norm_of_nonneg hAG, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      by_cases hp : x ∈ P
      · change formMagnitude (symmPart (c x)) (G.grad x) ≤ _
        rw [hz ⟨hx, hp⟩]
        simp [formMagnitude, vecDot, vecEuclideanNorm, vecNormSq]
      · exact formMagnitude_bound_two ((ho ⟨hx, hp⟩).2 _)
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hA_G.aestronglyMeasurable hp 2
    have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2)) G.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_ne_top
    have ht := ENNReal.toReal_mono hfin h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at ht
    exact ht.trans_eq (congrArg (2 * ·)
      (euclideanFieldLpNormOn_two_eq_sqrt_setIntegral_vecNormSq G.gradMemL2))
  have hVG' := hVG
  obtain ⟨w, hw, hwD⟩ := hVG
  let a := fun x => formMagnitude (symmPart (c x)) (w.grad x)
  have ha := (memLp_formMagnitude_energy hc hk₀.le w.gradMemL2).1
  have hVnorm := (memLp_formMagnitude_energy hc hk₀.le V.gradMemL2).2
  have haBound : (eLpNorm a 2 (volume.restrict U)).toReal ≤ A + 2 * Gn := by
    have hneg : MemVectorL2On U (fun x => -G.grad x) := fun j => (G.gradMemL2 j).neg
    have hh := formMagnitude_eLpNorm_add_le hc hk₀ V.gradMemL2 hneg
    have he : a =ᵐ[volume.restrict U] (fun x => formMagnitude (symmPart (c x)) (V.grad x + -G.grad x)) := by
      filter_upwards [hwD] with x hx
      dsimp only [a]
      rw [← sub_eq_add_neg, hx]
    have hnegF : (fun x => formMagnitude (symmPart (c x)) (-G.grad x)) = A_G := by
      funext x
      rw [← neg_one_smul ℝ (G.grad x), formMagnitude_smul, abs_neg, abs_one, one_mul]
    rw [← eLpNorm_congr_ae he, hnegF] at hh
    have hfin := ENNReal.add_ne_top.mpr ⟨(memLp_formMagnitude_energy hc hk₀.le V.gradMemL2).1.eLpNorm_ne_top,
      hA_G.eLpNorm_ne_top⟩
    have ht := ENNReal.toReal_mono hfin hh
    rw [ENNReal.toReal_add (memLp_formMagnitude_energy hc hk₀.le V.gradMemL2).1.eLpNorm_ne_top
      hA_G.eLpNorm_ne_top, hVnorm] at ht
    exact ht.trans (add_le_add le_rfl hGbound)
  have hwoff : ∀ᵐ x ∂volume.restrict (U \ P), vecEuclideanNorm (w.grad x) ≤ 3 * |a x| := by
    filter_upwards [hOff] with x hx
    rw [abs_of_nonneg (show 0 ≤ a x from Real.sqrt_nonneg _)]
    exact (le_add_of_nonneg_right (vecEuclideanNorm_nonneg _)).trans (hx.1 _)
  have hA₂ : A ≤ C₁ * M * D := by
    have hE := lift_energy_le_source hk₀.le hc hF hV hVG' hFlux
    have hE₀ := integral_nonneg_of_ae (hc.coercive.mono fun x hx =>
      (mul_nonneg hk₀.le (vecNormSq_nonneg (V.grad x))).trans
        ((hx (V.grad x)).trans_eq (vecDot_symmPart_matVecMul _ _).symm))
    have hE₂ : A ^ 2 ≤ 3 * Gn * A + Fn * Real.sqrt (∫ x in U, (V.toFun x - G.toFun x) ^ 2) := by
      dsimp only [A]
      rwa [Real.sq_sqrt hE₀]
    rcases hFloor with hZeroF | hLower
    · have hF0 : Fn = 0 := by
        dsimp only [Fn]
        rw [integral_congr_ae (hZeroF.mono fun x hx => congrArg (· ^ (2 : ℕ)) hx)]
        simp
      have hR₀ := energy_root_le hGn (le_refl (0 : ℝ)) hFn (D := 0) (A := A)
      have hh := hR₀ (by simpa only [hF0, zero_mul, add_zero] using hE₂)
      show A ≤ C₁ * M * (Gn + R * Fn)
      rw [hF0]
      nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hM) hGn,
        mul_nonneg (sub_nonneg.mpr hC₁) (mul_nonneg hMn hGn), hGn]
    · have hFloor' : ∀ᵐ x ∂volume.restrict (U \ (∅ : Set (Vec d))),
          vecEuclideanNorm (w.grad x) ≤ L * |a x| := by
        rw [sdiff_empty]
        exact hLower.mono fun x hx => (hx _).trans_eq
          (congrArg (L * ·) (abs_of_nonneg (Real.sqrt_nonneg _)).symm)
      obtain ⟨h₂, hq⟩ := hS xU hR hH hAb hg hg' hgap hfill hStanding w ∅
        (fun _ _ h => (h (disjoint_empty _)).elim) hr hrad hM hL hk hscale
        ha.aestronglyMeasurable hwoff hFloor'
      have hW := h₂.trans (mul_le_mul_right hq _)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hW
      have hcoef : Real.sqrt R * (Cs * M * Real.sqrt R) = Cs * M * R := by
        calc
          _ = Cs * M * (Real.sqrt R) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hR.le]
      rw [hcoef] at hW
      have hD₀ : 0 ≤ Cs * M * R := by positivity
      have hW' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha.eLpNorm_ne_top) hW
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD₀, scalar_two_eq_sqrt w.toH1Function.memL2] at hW'
      have hval : (∫ x in U, (V.toFun x - G.toFun x) ^ 2) = ∫ x in U, w.toFun x ^ 2 :=
        integral_congr_ae (hw.mono fun _ hx => congrArg (· ^ (2 : ℕ)) hx)
      have h := hE₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_of_eq hval)) hFn))
      have hh := energy_root_le hGn hD₀ hFn (h.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hW'.trans (mul_le_mul_of_nonneg_left haBound hD₀)) hFn)))
      have hG' := mul_le_mul_of_nonneg_right (show 3 ≤ C₁ * M from
        hC₁.trans (le_mul_of_one_le_right (zero_le_three.trans hC₁) hM)) hGn
      have hF' := mul_le_mul_of_nonneg_right hCs' (mul_nonneg hMn (mul_nonneg hR.le hFn))
      dsimp only [D]
      linarith only [hh, hG', hF']
  have hD₀ : 0 ≤ D := add_nonneg hGn (mul_nonneg hR.le hFn)
  have hGD : Gn ≤ D := le_add_of_nonneg_right (mul_nonneg hR.le hFn)
  have hA_D : (eLpNorm a 2 (volume.restrict U)).toReal ≤ (C₁ + 2) * M * D := by
    have hD' := hGD.trans (le_mul_of_one_le_left hD₀ hM)
    linarith only [haBound, hA₂, hD']
  let wOrig := V - G
  have wEq : w.toH1Function.toFun =ᵐ[volume.restrict U] wOrig.toFun := hw.mono fun x hx => hx.symm
  have wDEq : w.toH1Function.grad =ᵐ[volume.restrict U] wOrig.grad := hwD.mono fun x hx => hx.symm
  let aOrig := fun x => formMagnitude (symmPart (c x)) (wOrig.grad x)
  have haEq : a =ᵐ[volume.restrict U] aOrig := wDEq.mono fun x hx => by dsimp only [a, aOrig]; rw [hx]
  have hwoffOrig : ∀ᵐ x ∂volume.restrict (U \ P), vecEuclideanNorm (wOrig.grad x) ≤ 3 * |aOrig x| := by
    filter_upwards [hOff] with x hx
    rw [abs_of_nonneg (show 0 ≤ aOrig x from Real.sqrt_nonneg _)]
    exact (le_add_of_nonneg_right (vecEuclideanNorm_nonneg _)).trans (hx.1 _)
  obtain ⟨tw, htw_eq, hTw⟩ := exists_h10_cutFill_weighted_gradient_le hH hWin hAb hfill hStanding
    wOrig ⟨w, wEq⟩ hM hk (ha.ae_eq haEq).aestronglyMeasurable hwoffOrig
  rw [← eLpNorm_congr_ae haEq] at hTw
  have hVal : Vflat.toFun =ᵐ[volume.restrict U] (G + tw.toH1Function).toFun := by
    filter_upwards [htw_eq] with x hx
    rw [hVflat, H1Function.add_toFun]
    change G.toFun x + cutFill kit H U _ x = G.toFun x + tw.toFun x
    rw [hx]
    rfl
  have hGrad := RoughDrift.grad_ae_eq_of_ae_eq hU Vflat (G + tw.toH1Function) hVal
  have hTwN : Real.sqrt (∫ x in U, vecNormSq (tw.grad x)) ≤
      3 * M * (eLpNorm a 2 (volume.restrict U)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha.eLpNorm_ne_top) hTw
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    exact (euclideanFieldLpNormOn_two_eq_sqrt_setIntegral_vecNormSq tw.gradMemL2).symm.le.trans h
  have hFlt : Real.sqrt (∫ x in U, vecNormSq (Vflat.grad x)) ≤ Gn + 3 * M * (eLpNorm a 2
      (volume.restrict U)).toReal := by
    have he : (∫ x in U, vecNormSq (Vflat.grad x)) =
        ∫ x in U, vecNormSq (G.grad x + tw.grad x) :=
      integral_congr_ae (hGrad.mono fun _ hx => congrArg vecNormSq hx)
    rw [he]
    exact (sqrt_setIntegral_vecNormSq_add_le G.gradMemL2 tw.gradMemL2).trans (add_le_add le_rfl hTwN)
  constructor
  · exact hA₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hC₁]) hMn) hD₀)
  · have hg₂ : Gn ≤ M ^ 2 * D := hGD.trans (le_mul_of_one_le_left hD₀ (one_le_pow₀ hM))
    have h := mul_le_mul_of_nonneg_left hA_D (show 0 ≤ 3 * M by positivity)
    linarith only [hFlt, hg₂, h, show C = 7 + 3 * C₁ from rfl]

end IsotropicDrift.Foundations.DirichletCore
