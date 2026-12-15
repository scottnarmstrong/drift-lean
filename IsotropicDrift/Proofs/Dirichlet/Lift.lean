/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.DirichletCore.FreeFill
import IsotropicDrift.Foundations.DirichletCore.Reflection
import IsotropicDrift.Foundations.DirichletCore.FreeFillGradient
import IsotropicDrift.Foundations.DirichletCore.FreeFillOscillation
import IsotropicDrift.Foundations.DirichletDual.DualBridge
import IsotropicDrift.Foundations.PoincareForms.Morrey
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
import PDEFoundation.Sobolev.W1p.Mean
import PDEFoundation.Sobolev.W1p.Algebra

/-!
# The lift of the datum in the Dirichlet comparison

The paper, Section 15.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology
open IsotropicDrift.Construction IsotropicDrift.Foundations IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Proofs.Dirichlet

variable {d : ℕ}

/-- The plain `L^p` norm of the gradient on a cube is `R^{d/p}` times the normalized one. -/
private theorem eLpNorm_toReal_eq_avg {x : Vec d} {R pp : ℝ} (hR : 0 < R) (hpp : 0 < pp)
    (f : Vec d → ℝ) :
    (eLpNorm f (ENNReal.ofReal pp) (volume.restrict (cube x R))).toReal =
      R ^ ((d : ℝ) / pp) * (avgLpNorm (ENNReal.ofReal pp) (cube x R) f).toReal := by
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ (PoincareForms.volume_cube_lt_top x hR).ne,
    PoincareForms.volume_cube x hR, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), ← mul_assoc]
  have h1 : ((R ^ d)⁻¹) ^ (1 / (ENNReal.ofReal pp)).toReal = (R ^ ((d : ℝ) / pp))⁻¹ := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpp.le,
      Real.inv_rpow (by positivity), ← Real.rpow_natCast R d, ← Real.rpow_mul hR.le, div_eq_mul_inv]
  rw [h1, mul_inv_cancel₀ (by positivity), one_mul]

/-- Hölder from `L^p` to `L²` on a cube of side `L`. -/
private theorem toReal_vecLpNorm_two_le {x : Vec d} {L pp : ℝ} (hL : 0 < L) (hpp : 2 ≤ pp)
    (F : Vec d → ℝ) (hF : AEStronglyMeasurable F (volume.restrict (cube x L)))
    (hFin : eLpNorm F (ENNReal.ofReal pp) (volume.restrict (cube x L)) ≠ ∞) :
    (eLpNorm F 2 (volume.restrict (cube x L))).toReal ≤
      L ^ ((d : ℝ) / 2 - (d : ℝ) / pp) *
        (eLpNorm F (ENNReal.ofReal pp) (volume.restrict (cube x L))).toReal := by
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal pp := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hpp
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (cube x L)) hp2 hF
  rw [Measure.restrict_apply_univ, PoincareForms.volume_cube x hL] at h
  have hexp : (1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal pp).toReal) =
      1 / 2 - 1 / pp := by
    rw [ENNReal.toReal_ofReal (by linarith only [hpp])]
    norm_num
  rw [hexp] at h
  have hne : eLpNorm F (ENNReal.ofReal pp) (volume.restrict (cube x L)) *
      ENNReal.ofReal (L ^ d) ^ (1 / 2 - 1 / pp) ≠ ∞ :=
    ENNReal.mul_ne_top hFin (ENNReal.rpow_ne_top_of_nonneg
      (by rw [sub_nonneg]; exact one_div_le_one_div_of_le (by norm_num) hpp) ENNReal.ofReal_ne_top)
  refine (ENNReal.toReal_mono hne h).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity), mul_comm]
  congr 1
  rw [← Real.rpow_natCast L d, ← Real.rpow_mul hL.le]
  congr 1
  ring

/-- The lift of the datum: shift by a Morrey value, reflect evenly, and fill. -/
theorem exists_dirichlet_lift (d : ℕ) (hd : 3 ≤ d) {pp : ℝ} (hpp : (d : ℝ) < pp) :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
    ∀ {P : ConstructionParams d} {n : ℕ} {H : Set (Label d)},
      IsAdmissibleHierarchy P.S n H →
      ∀ {gap : ℝ}, 0 ≤ gap → gap ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ gap * (cRad d * γ.radius)) →
      ∀ {κ : KitConstants d} {kit : Kit d}, FillIISpec κ P kit.fillComp → κ.Standing P →
      ∀ (xU : Vec d) {R r M : ℝ}, 0 < R → 0 < r →
      8 * uStar H (cube xU R) ≤ R → 8 * uStar H (cube xU R) ≤ r → 1 ≤ M → κ.C ^ (n + 1) ≤ M →
      ∀ g : W1pFunction (cube xU R) (ENNReal.ofReal pp),
      let U := cube xU R
      let a0 := (avgLpNorm (ENNReal.ofReal pp) U (fun x => vecEuclideanNorm (g.grad x))).toReal
      ∃ (gt G : H1Function U) (t : ℝ),
        gt.toFun = (fun x => g.toFun x - t) ∧ gt.grad = g.grad ∧
        G.toFun = freeFill kit H xU R gt.toFun ∧
        (∀ᵐ x ∂volume.restrict (U ∩ fillBalls H 3.20), G.grad x = 0) ∧
        Real.sqrt (∫ x in U, vecNormSq (G.grad x)) ≤ C₁ * M * R ^ ((d : ℝ) / 2) * a0 ∧
        (∀ᵐ x ∂volume.restrict U,
          |G.toFun x - gt.toFun x| ≤ C₂ * R * (r / R) ^ (1 - (d : ℝ) / pp) * a0) ∧
        (∀ᵐ x ∂volume.restrict U, |G.toFun x| ≤ C₃ * R * a0) := by
  have hd2 : 2 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have pp0 : 0 < pp := hd0.trans hpp
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : 1 ≤ pp := by linarith only [hd3, hpp]
  have hp2' : (2 : ℝ) ≤ pp := by linarith only [hpp, hd3]
  have ha : 0 ≤ 1 - (d : ℝ) / pp :=
    sub_nonneg.mpr ((div_le_iff₀ pp0).mpr (by simpa only [one_mul] using hpp.le))
  obtain ⟨Cref, hCref, hrefl⟩ := exists_evenReflection_for_freeFill d (by omega)
  obtain ⟨CM, hCM, hMor⟩ := PoincareForms.exists_morrey_cube_avg hd2 hpp
  obtain ⟨Cf, hCf, hosc⟩ := exists_freeFill_morrey_bounds d hd hpp
  refine ⟨2 * 3 ^ ((d : ℝ) / 2 - (d : ℝ) / pp) * Cref, Cf * Cref, Cf * Cref + CM,
    by positivity, by positivity, by positivity, ?_⟩
  intro P n H hH gap hg hg' hgap κ kit hfill hst xU R r M hR hr hRu hru hM1 hκ g U a0
  have : Fact (1 ≤ ENNReal.ofReal pp) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hR3 : 0 < 3 * R := by positivity
  have hUtop : volume U ≠ ⊤ := (PoincareForms.volume_cube_lt_top xU hR).ne
  have hWtop : volume (cube xU (3 * R)) ≠ ⊤ := (PoincareForms.volume_cube_lt_top xU hR3).ne
  have : IsFiniteMeasure (volumeOn U) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hUtop.lt_top⟩
  have : IsFiniteMeasure (volumeOn (cube xU (3 * R))) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hWtop.lt_top⟩
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal pp := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp2'
  obtain ⟨g', hg'W, hg'U, -, hg'N⟩ := hrefl pp hp1 xU R hR g
  obtain ⟨v, hvae, -, -, hosc', -⟩ := hMor xU R hR g a0 rfl
  let t := v xU
  let gt := SobolevAdapt.w1pToH1 hUtop hp2 (g - W1pFunction.const t)
  let gref := SobolevAdapt.w1pToH1 hWtop hp2 (g' - W1pFunction.const t)
  have hgt_fun : gt.toFun = fun x => g.toFun x - t := rfl
  have hgref_fun : gref.toFun = fun x => g'.toFun x - t := rfl
  have hgt_grad : gt.grad = g.grad := by
    funext x i
    simp [gt, SobolevAdapt.w1pToH1]
  have hgref_grad : gref.grad = g'.grad := by
    funext x i
    simp [gref, SobolevAdapt.w1pToH1]
  have href' : EqOn gref.toFun (gt.toFun ∘ foldCube xU R) (cube xU (3 * R)) := fun x hx => by
    simp only [hgref_fun, hgt_fun, Function.comp_apply]
    rw [hg'W hx]
    rfl
  have hfix' : EqOn gref.toFun gt.toFun U := fun x hx => by
    simp only [hgref_fun, hgt_fun]
    rw [hg'U hx]
  have hlocal := active_fill_subset_triple hH hg hg' hgap xU hR hRu
  obtain ⟨G, hGf, hGz, hGn⟩ :=
    exists_h1_freeFill_gradient_le hH hfill hst xU hR gt gref href' hfix' hlocal hM1 hκ
  -- norms
  have hE0 : eLpNorm (fun x => vecEuclideanNorm (g.grad x)) (ENNReal.ofReal pp)
      (volume.restrict U) ≠ ∞ := g.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_lt_top.ne
  have hE1 : eLpNorm (fun x => vecEuclideanNorm (g'.grad x)) (ENNReal.ofReal pp)
      (volume.restrict (cube xU (3 * R))) ≠ ∞ := g'.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_lt_top.ne
  set N := (eLpNorm (fun x => vecEuclideanNorm (g'.grad x)) (ENNReal.ofReal pp)
      (volume.restrict (cube xU (3 * R)))).toReal with hNdef
  have ha0 : 0 ≤ a0 := ENNReal.toReal_nonneg
  have hN : N ≤ Cref * (R ^ ((d : ℝ) / pp) * a0) := by
    rw [← eLpNorm_toReal_eq_avg hR pp0]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE0) hg'N
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCref.le] at this
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hRe : R ^ ((d : ℝ) / 2 - (d : ℝ) / pp) * R ^ ((d : ℝ) / pp) = R ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hR, sub_add_cancel]
  -- gradient bound
  have hgrad : Real.sqrt (∫ x in U, vecNormSq (G.grad x)) ≤
      2 * 3 ^ ((d : ℝ) / 2 - (d : ℝ) / pp) * Cref * M * R ^ ((d : ℝ) / 2) * a0 := by
    rw [← DirichletDual.vecLpNorm_two_toReal G.gradMemL2]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      gref.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_lt_top.ne) hGn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith only [hM1])] at h1
    have h2 := toReal_vecLpNorm_two_le (x := xU) hR3 hp2'
      (fun x => vecEuclideanNorm (g'.grad x)) g'.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable hE1
    have h3 : (vecLpNorm 2 (cube xU (3 * R)) gref.grad).toReal ≤
        (3 * R) ^ ((d : ℝ) / 2 - (d : ℝ) / pp) * N := by
      rw [hgref_grad]; exact h2
    have h4 : (3 * R) ^ ((d : ℝ) / 2 - (d : ℝ) / pp) * N ≤
        3 ^ ((d : ℝ) / 2 - (d : ℝ) / pp) * R ^ ((d : ℝ) / 2 - (d : ℝ) / pp) *
          (Cref * (R ^ ((d : ℝ) / pp) * a0)) := by
      rw [Real.mul_rpow (by norm_num) hR.le]
      exact mul_le_mul_of_nonneg_left hN (by positivity)
    calc _ ≤ 2 * M * ((3 * R) ^ ((d : ℝ) / 2 - (d : ℝ) / pp) * N) :=
          h1.trans (mul_le_mul_of_nonneg_left h3 (by linarith only [hM1]))
      _ ≤ 2 * M * (3 ^ ((d : ℝ) / 2 - (d : ℝ) / pp) * R ^ ((d : ℝ) / 2 - (d : ℝ) / pp) *
          (Cref * (R ^ ((d : ℝ) / pp) * a0))) :=
          mul_le_mul_of_nonneg_left h4 (by linarith only [hM1])
      _ = _ := by rw [← hRe]; ring
  -- oscillation
  set a := 1 - (d : ℝ) / pp with hadef
  have hgrad' : (g' - W1pFunction.const (U := cube xU (3 * R)) (p := ENNReal.ofReal pp) t).grad =
      g'.grad := hgref_grad
  obtain ⟨t', hosc1, -⟩ := hosc hH hg hg' hgap hfill hst xU hR (lt_min hr hR) hRu (le_min hru hRu)
    gt.toFun (g' - W1pFunction.const t) href' hfix'
  simp only [hgrad'] at hosc1
  have hGfun : G.toFun = freeFill kit H xU R gt.toFun := hGf
  have hscale (s : ℝ) (hs : 0 < s) : Cf * N * s ^ a ≤ Cf * Cref * R * (s / R) ^ a * a0 := by
    have h1 : s ^ a = R ^ a * (s / R) ^ a := by
      rw [← Real.mul_rpow hR.le (by positivity), mul_div_cancel₀ _ hR.ne']
    have h2 : R ^ ((d : ℝ) / pp) * R ^ a = R := by
      rw [← Real.rpow_add hR, hadef, add_sub_cancel, Real.rpow_one]
    calc Cf * N * s ^ a ≤ Cf * (Cref * (R ^ ((d : ℝ) / pp) * a0)) * s ^ a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hCf) (by positivity)
      _ = Cf * Cref * (R ^ ((d : ℝ) / pp) * R ^ a) * (s / R) ^ a * a0 := by rw [h1]; ring
      _ = _ := by rw [h2]
  have hmin : min r R / R ≤ r / R := div_le_div_of_nonneg_right (min_le_left _ _) hR.le
  have hmin1 : min r R / R ≤ 1 := by rw [div_le_one hR]; exact min_le_right _ _
  have hmin0 : 0 < min r R := lt_min hr hR
  have hOsc : ∀ᵐ x ∂volume.restrict U, |G.toFun x - gt.toFun x| ≤ Cf * Cref * R * (min r R / R) ^ a * a0 := by
    filter_upwards [hosc1] with x hx
    rw [hGfun]
    exact hx.trans (hscale _ hmin0)
  have hgt : ∀ᵐ x ∂volume.restrict U, |gt.toFun x| ≤ CM * R * a0 := by
    filter_upwards [hvae, ae_restrict_mem (PoincareForms.isOpen_cube xU R).measurableSet] with x hx hxU
    rw [hgt_fun]
    show |g.toFun x - v xU| ≤ _
    rw [← hx]
    exact hosc' x hxU xU (PoincareForms.center_mem_cube xU hR)
  refine ⟨gt, G, t, hgt_fun, hgt_grad, hGfun, hGz, hgrad.trans_eq (by ring), ?_, ?_⟩
  · filter_upwards [hOsc] with x hx
    refine hx.trans ?_
    have : (min r R / R) ^ a ≤ (r / R) ^ a := Real.rpow_le_rpow (by positivity) hmin ha
    have h0 : 0 ≤ Cf * Cref * R := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) ha0
  · filter_upwards [hOsc, hgt] with x hx hx'
    have h1 : (min r R / R) ^ a ≤ 1 := Real.rpow_le_one (by positivity) hmin1 ha
    have h0 : 0 ≤ Cf * Cref * R := by positivity
    have h2 : Cf * Cref * R * (min r R / R) ^ a * a0 ≤ Cf * Cref * R * a0 := by
      have := mul_le_mul_of_nonneg_left h1 h0
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this ha0
    calc |G.toFun x| = |(G.toFun x - gt.toFun x) + gt.toFun x| := by rw [sub_add_cancel]
      _ ≤ |G.toFun x - gt.toFun x| + |gt.toFun x| := abs_add_le _ _
      _ ≤ _ := by linarith only [hx, hx', h2]

end IsotropicDrift.Proofs.Dirichlet
