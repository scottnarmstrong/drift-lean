/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.LiftEstimate
public import IsotropicDrift.Foundations.ConstitutiveCore.StripBudget
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
import IsotropicDrift.Foundations.ConstitutiveCore.Core
import IsotropicDrift.Foundations.ConstitutiveCore.Thresholds
import IsotropicDrift.Foundations.ConstitutiveCore.L2Sizes
import IsotropicDrift.Foundations.DirichletCore.GridDuality
import IsotropicDrift.Foundations.DirichletCore.CurrentEquation
import IsotropicDrift.Foundations.DirichletCore.CurrentEnergy
import IsotropicDrift.Foundations.DirichletCore.SamplingGeometry
import IsotropicDrift.Foundations.DirichletCore.CutFillTrace
import IsotropicDrift.Foundations.DirichletCore.WellPosed
import IsotropicDrift.Foundations.DirichletDual.DualAssemble
import IsotropicDrift.Foundations.DirichletDual.DualBridge
import IsotropicDrift.Foundations.DirichletDual.DualScale
import IsotropicDrift.Foundations.DirichletDual.DualVolume
import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Ambient.EllipticNormalization
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The duality estimate (e.end.dual)

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.Truncation
open IsotropicDrift.Foundations.ConstitutiveCore IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Foundations.DirichletDual

/-- The duality estimate e.end.dual (Section 15), unnormalized `L²(U)` norms:
`‖V^♭ - w_G‖ ≤ C M² R 𝖣 (ε^{1/2} + (r_N/R)^{1/2} + k^{1/2} R^{-τ/8})`,
`U = cube xU R`, `R = 3^m`, `l = r_N`, `N = n(m)`, `ρ_* = 4 √d R^{1-τ/8}`, `λ_* = R^{-δ}`,
`ε = eS`, `M ≥ C_d^{N+1}`, `k = #centers`. The constitutive theorem (a) is used through
`constitutive_core`. -/
theorem end_dual_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C C₀ : ℝ, 0 ≤ C ∧ 1 ≤ C₀ ∧
    ∀ (κ : KitConstants d) (K : DimensionalConstants d) {α : ℝ}, 1 < α →
      K.cEff ≤ κ.cStar → κ.RStar ≤ K.rSep / (2 * cRad d * cAttach d) - 1 →
      90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep →
      ∀ E : ExtraConstants d,
      C₀ * max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) * κ.C ^ 2 ≤ E.cDepth →
      ∃ m₀ : ℕ, ∀ S : ScaleParameters K α, m₀ ≤ S.mBase → ∀ (η Lam : ℝ) (kit : Kit d),
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      FillIISpec κ p kit.fillComp → FlatSpec κ kit.currentRep →
      ∃ R₀ : ℝ, ∀ m : ℕ, R₀ ≤ (3 : ℝ) ^ m →
      let R : ℝ := (3 : ℝ) ^ m
      let N := S.stage m
      let l := S.r N
      ∀ (H : Set (Label d)) (xU : Vec d) {σ eS M : ℝ} (centers : Finset (Vec d)),
      1 ≤ M → E.cDepth ^ (N + 1) ≤ M →
      let rs := 4 * Real.sqrt d * R ^ (1 - K.tau α / 8)
      let lamS := R ^ (-K.delta α)
      let U := cube xU R
      ∀ {c : Vec d → Mat d},
      ConstitutiveHyp p N H xU R l σ lamS eS c (U ∩ closure (⋃ o ∈ centers, eBall o rs)) →
      (∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
        (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
          3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2) →
      (∀ᵐ x ∂volume.restrict (U \ (⋃ o ∈ centers, eBall o rs)), ∀ v : Vec d,
        lamS * vecNormSq v ≤ vecDot v (matVecMul (symmPart (c x)) v)) →
      ∀ {F : Vec d → ℝ}, MemLp F 2 (volume.restrict U) →
      (¬ F =ᵐ[volume.restrict U] 0 → centers = ∅) →
      ∀ (g G V Vflat wG : H1Function U),
      G.toFun = freeFill kit H xU R g.toFun →
      SameTrace V G → IsWeakSolution U c 0 F V →
      (∀ᵐ x ∂volume.restrict (U ∩ fillBalls H 3.20), G.grad x = 0) →
      (Vflat.toFun = fun x => G.toFun x +
        cutFill kit H U (fun y => V.toFun y - G.toFun y) x) →
      SameTrace wG G → IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 F wG →
      let D := Real.sqrt (∫ x in U, vecNormSq (G.grad x)) + R * Real.sqrt (∫ x in U, F x ^ 2)
      (eLpNorm (fun x => Vflat.toFun x - wG.toFun x) 2 (volume.restrict U)).toReal ≤
        C * M ^ 2 * R * D * (Real.sqrt eS + Real.sqrt (l / R) +
          Real.sqrt centers.card * R ^ (-(K.tau α / 8))) := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C₀, hC₀, PC⟩ := constitutive_core hd
  obtain ⟨C₁, hC₁, hEn⟩ := exists_lift_and_flat_energy_bound d hd
  obtain ⟨Cg, hCg, hGrid⟩ := exists_poisson_grid_comparison_norm_le d hd
  obtain ⟨Cv, hCv, hVol⟩ := exists_volume_root_enlarged_cover_le d (by omega)
  have hCb : 0 ≤ Cv * (4 * Real.sqrt d) := by positivity
  refine ⟨dualAssembleConst Cg C₁ (Cv * (4 * Real.sqrt d)), C₀,
    dualAssembleConst_nonneg hCg hC₁ hCb, hC₀, ?_⟩
  intro κ K α hα hcs hRs hsep E hE
  obtain ⟨M₁, hM₁⟩ := exists_constitutive_scale_threshold hd hα κ hsep
  obtain ⟨Mc, hMc⟩ := PC κ K hα hcs hRs hsep E hE
  obtain ⟨mQ, hQ⟩ := exists_constitutiveQhat_dirichlet_threshold hd hα hsep
  obtain ⟨mF, hFl⟩ := exists_flatHyp_threshold hd hα hsep
  obtain ⟨bS, hS⟩ := exists_dual_stage_scales hd hα
  refine ⟨max (max (max Mc M₁) (κ.mThr K α)) (max (max mQ mF) bS), ?_⟩
  intro S hSb η Lam kit p hfill hflat
  have hSb1 : Mc ≤ S.mBase := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hSb))
  have hSb2 : M₁ ≤ S.mBase := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hSb))
  have hSb3 : κ.mThr K α ≤ S.mBase := (le_max_right _ _).trans ((le_max_left _ _).trans hSb)
  have hSb4 : mQ ≤ S.mBase := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hSb))
  have hSb5 : mF ≤ S.mBase := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hSb))
  have hSb6 : bS ≤ S.mBase := (le_max_right _ _).trans ((le_max_right _ _).trans hSb)
  obtain ⟨R₀, hR₀⟩ := hS p rfl rfl hSb6
  refine ⟨R₀, ?_⟩
  intro m hm R N l H xU σ eS M centers hM1 hMd rs lamS U c hh hOff hFloorLam F hF hF0 g G V Vflat wG
    hG hVG hV hG₀ hVflat hwGt hwG D
  obtain ⟨h0g, h100g, hgS, hsum, hsumle, hadm⟩ := hM₁ S hSb2
  have hstand : κ.Standing p := ⟨hd, hcs, hRs, hgS, hsum, hsumle, hSb3⟩
  have hH : IsAdmissibleHierarchy p.S N H := hh.2.2.2.2.2.2.2.2.1
  obtain ⟨hgap, -⟩ := hadm N H hH
  obtain ⟨hu0, hR1, hl0, h8l, hdl, hu22, hθ⟩ := hR₀ m hm H hH U
  replace hl0 : 0 < l := hl0
  replace h8l : 8 * l ≤ R := h8l
  replace hdl : Real.sqrt d * l < rs := hdl
  replace hu22 : 22 * R ^ (K.delta α) * uStar H U < l := hu22
  replace hθ : R ^ (K.delta α / 2) * Real.sqrt ((1 + uStar H U) / l) ≤ Real.sqrt (l / R) := hθ
  have hUo : IsOpen U := PoincareForms.isOpen_cube xU R
  have hUb : Bornology.IsBounded U :=
    (PoincareForms.isOpenBoundedConvexDomain_cube xU R).isBoundedDomain.isBounded
  have hWin : IsFillWindow U := ⟨hUo, Or.inl ⟨xU, R, by linarith only [hR1], rfl⟩⟩
  have hAb := isBounded_active_fill hH hUb h0g h100g hgap
  have hhc := hh
  obtain ⟨⟨j, hj⟩, -, hσ1, hσ2, hlam, hlam1, he0, he1, -, hu22', hmeas, ⟨Mco, hMco⟩,
    ⟨lam₀, hlam₀, hcoer⟩, hclose, hZ, hgrid⟩ := hh
  have hc : RoughDrift.IsBoundedCoercive c U lam₀ (max Mco 0) :=
    RoughDrift.isBoundedCoercive_of hmeas hMco (hcoer.mono fun _ hx ξ =>
      (hx ξ).trans_eq (vecDot_symmPart_matVecMul _ _))
  have hδ0 : 0 ≤ K.delta α := by
    rw [K.delta_eq]
    have := K.tau_pos hα
    positivity
  have hR0 : 0 < R := by linarith only [hR1]
  -- the constitutive theorem
  have hsolD : IsDirichletSolution U c (fun _ => 0) F (freeFill kit H xU R g.toFun) G.grad
      V.toFun V.grad := by
    rw [← hG]
    exact isDirichletSolution_of_driftFree hVG hV
  have hconcl := hMc S hSb1 η Lam kit hfill hflat N H xU R l σ lamS eS c
    (U ∩ closure (⋃ o ∈ centers, eBall o rs)) hhc g F G.grad V.toFun V.grad hF hsolD
  obtain ⟨⟨y₀, DVf, hV1, hV2, hV3, hsumA⟩, -⟩ := hconcl
  let Vf : H1Function U := ⟨fun y => freeFill kit H xU R g.toFun y +
    cutFill kit H U (fun y' => V.toFun y' - freeFill kit H xU R g.toFun y') y,
    DVf, hV1, hV2, hV3⟩
  have hVf : Vf.toFun = fun x => G.toFun x + cutFill kit H U (fun y => V.toFun y - G.toFun y) x := by
    rw [hG]
  have hVfV : Vf.toFun = Vflat.toFun := by rw [hVf, hVflat]
  -- the energy bounds
  let L : ℝ := R ^ (K.delta α / 2)
  have hL1 : 1 ≤ L := Real.one_le_rpow hR1 (by positivity)
  have hRd : 0 < R ^ (K.delta α) := Real.rpow_pos_of_pos hR0 _
  let r : ℝ := l / (2 * R ^ (K.delta α))
  have hr : 0 < r := by positivity
  have hrad : 8 * uStar H U < r := by
    have h1 : 16 * R ^ (K.delta α) * uStar H U < l := by linarith only [hu22, mul_nonneg hRd.le hu0]
    have h2 : uStar H U * (2 * R ^ (K.delta α)) * 8 < l := by linarith only [h1]
    change 8 * uStar H U < l / (2 * R ^ (K.delta α))
    rw [lt_div_iff₀ (by positivity)]
    linarith only [h2]
  have hLsq : L ^ 2 = R ^ (K.delta α) := by
    change (R ^ (K.delta α / 2)) ^ 2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    congr 1
    push_cast
    ring
  have hscale : L ^ 2 * r ≤ R := by
    rw [hLsq]
    change R ^ (K.delta α) * (l / (2 * R ^ (K.delta α))) ≤ R
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [h8l, hR0, hRd]
  have hkM : κ.C ^ (N + 1) ≤ M := by
    refine le_trans ?_ hMd
    have hκ1 := κ.one_le_C
    have h1 : κ.C ≤ E.cDepth := by
      refine le_trans ?_ hE
      have hmax : 1 ≤ max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) := le_max_left _ _
      have hcm : 1 ≤ C₀ * max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) :=
        one_le_mul_of_one_le_of_one_le hC₀ hmax
      have h2 : κ.C ≤ κ.C ^ 2 := by nlinarith only [hκ1]
      exact h2.trans (by
        have := le_mul_of_one_le_left (sq_nonneg κ.C) hcm
        linarith only [this])
    exact pow_le_pow_left₀ (zero_le_one.trans hκ1) h1 _
  have hFl' : (F =ᵐ[volume.restrict U] 0) ∨ ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecEuclideanNorm v ≤ L * formMagnitude (symmPart (c x)) v := by
    by_cases h0 : F =ᵐ[volume.restrict U] 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hcen := hF0 h0
      have hBs : (⋃ o ∈ centers, eBall o rs) = ∅ := by
        rw [hcen]
        simp
      rw [hBs, sdiff_empty] at hFloorLam
      have hL' : lamS ^ (-(1 / 2 : ℝ)) = L := by
        change (R ^ (-K.delta α)) ^ (-(1 / 2 : ℝ)) = R ^ (K.delta α / 2)
        rw [← Real.rpow_mul hR0.le]
        congr 1
        ring
      filter_upwards [hFloorLam] with x hx v
      rw [← hL']
      exact vecEuclideanNorm_le_of_floor hlam (hx v)
  have hE := hEn xU hR0 hH hAb h0g h100g hgap hfill hstand hr hrad hM1 hL1 hkM hscale hlam₀ hc hOff
    hF hFl' V G Vf hVG hV hG₀ hVf
  dsimp only at hE
  obtain ⟨hA, hHf⟩ := hE
  -- the current
  have hsolD0 : IsDirichletSolution U c 0 F G.toFun G.grad V.toFun V.grad :=
    isDirichletSolution_of_driftFree hVG hV
  obtain ⟨hqm, hqeq⟩ := hQ p rfl rfl hSb4 N H hH U hUo hUb κ kit hflat c lam₀ (max Mco 0) hc F
    G.toFun V.toFun G.grad V.grad hF hsolD0
  have hVm := memLp_formMagnitude_energy hc hlam₀.le V.gradMemL2
  let a : Vec d → ℝ := fun x => formMagnitude (symmPart (c x)) (V.grad x)
  have hq0 : MemVectorL2On U (fun x => matVecMul (c x) (V.grad x)) :=
    hc.memVectorL2On_matVecMul V.gradMemL2
  have hq0eq : ∀ t : H10Function U, (∫ x in U, vecDot (matVecMul (c x) (V.grad x)) (t.grad x)) =
      ∫ x in U, F x * t x := by
    intro t
    simpa only [Pi.zero_apply, add_zero] using (hsolD0.2.2.2.2.2.2.2 t).2.2
  have hcE : 2 * p.K.cEff ≤ 1 / 8 := by
    have := K.cEff_le
    change 2 * K.cEff ≤ 1 / 8
    linarith only [this]
  have hOffq : ∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H),
      vecEuclideanNorm (matVecMul (c x) (V.grad x)) ≤ 3 * |a x| := by
    filter_upwards [hclose] with x hx
    rw [abs_of_nonneg (show 0 ≤ a x from Real.sqrt_nonneg _)]
    exact vecEuclideanNorm_matVecMul_le_three_mul_sqrt
      (fun v => (hx v).trans (mul_le_mul_of_nonneg_right hcE (vecEuclideanNorm_nonneg _))) (V.grad x)
  have hl21 : 21 * uStar H (cube xU R) ≤ l := by
    have h1 : 1 ≤ R ^ (K.delta α) := Real.one_le_rpow hR1 hδ0
    have := mul_le_mul_of_nonneg_right h1 hu0
    change 21 * uStar H U ≤ l
    linarith only [hu22, this, hu0]
  have hQn := sqrt_constitutiveQhat_le_of_depth hH h0g h100g hgap xU R l hl21 κ kit hflat
    (fun x => matVecMul (c x) (V.grad x)) F a
  have hQn' := hQn hq0 hF hVm.1 hq0eq hOffq (hFl p rfl rfl hSb5 N H hH U hUb)
  -- scalar bookkeeping
  have hκ1 := κ.one_le_C
  have hκM : κ.C ≤ M := le_trans (le_self_pow₀ hκ1 (Nat.succ_ne_zero N)) hkM
  let A := Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
  let Gn := Real.sqrt (∫ x in U, vecNormSq (G.grad x))
  let Fn := Real.sqrt (∫ x in U, F x ^ 2)
  have hFn : (eLpNorm F 2 (volume.restrict U)).toReal = Fn := toReal_eLpNorm_two_eq_sqrt_sq hF
  have haA : Real.sqrt (∫ x in U, a x ^ 2) = A :=
    (toReal_eLpNorm_two_eq_sqrt_sq hVm.1).symm.trans hVm.2
  rw [haA] at hQn'
  have hGn0 : 0 ≤ Gn := Real.sqrt_nonneg _
  have hFn0 : 0 ≤ Fn := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := add_nonneg hGn0 (mul_nonneg hR0.le hFn0)
  have hGnD : Gn ≤ D := le_add_of_nonneg_right (mul_nonneg hR0.le hFn0)
  have hRFD : R * Fn ≤ D := le_add_of_nonneg_left hGn0
  have hRd1 : 1 ≤ R ^ (K.delta α) := Real.one_le_rpow hR1 hδ0
  have huSR : uStar H U ≤ R := by
    have := mul_le_mul_of_nonneg_right hRd1 hu0
    linarith only [hu22, this, h8l, hl0]
  -- the scale s = (l/R)^{1/2}
  let s : ℝ := Real.sqrt (l / R)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hlR1 : l / R ≤ 1 := by
    rw [div_le_one hR0]
    linarith only [h8l, hl0]
  have hs1 : s ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlR1
  have hls : l ≤ s * R := by
    have h1 : l / R ≤ s := by
      apply Real.le_sqrt_of_sq_le
      have := div_nonneg hl0.le hR0.le
      nlinarith only [hlR1, this]
    have h2 := mul_le_mul_of_nonneg_right h1 hR0.le
    rwa [div_mul_cancel₀ _ hR0.ne'] at h2
  have hsqrt : Real.sqrt (l * R) = R * s := by
    have : l * R = R ^ 2 * (l / R) := by field_simp
    rw [this, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR0.le]
  have hLlam : lamS ^ (-(1 / 2 : ℝ)) = L := by
    change (R ^ (-K.delta α)) ^ (-(1 / 2 : ℝ)) = R ^ (K.delta α / 2)
    rw [← Real.rpow_mul hR0.le]
    congr 1
    ring
  have hθs : (if uStar H U = 0 then (0 : ℝ) else
      lamS ^ (-(1 / 2 : ℝ)) * ((1 + uStar H U) / l) ^ (1 / 2 : ℝ)) ≤ s := by
    split_ifs
    · exact hs0
    · rw [hLlam, ← Real.sqrt_eq_rpow]
      exact hθ
  have hθ0 : 0 ≤ (if uStar H U = 0 then (0 : ℝ) else
      lamS ^ (-(1 / 2 : ℝ)) * ((1 + uStar H U) / l) ^ (1 / 2 : ℝ)) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg (by positivity) _)
  have hSrc : l + uStar H U * lamS ^ (-(1 / 2 : ℝ)) ≤ 2 * l := by
    rw [hLlam]
    have h1 : L ≤ R ^ (K.delta α) := by
      change R ^ (K.delta α / 2) ≤ R ^ (K.delta α)
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith only [hδ0])
    have h2 := mul_le_mul_of_nonneg_left h1 hu0
    nlinarith only [hu22, h2, hu0, hRd, hl0, mul_nonneg hRd.le hu0]
  -- the grid comparison
  have hsame : SameTrace Vf wG :=
    sameTrace_of_cutFill hH hWin hUb h0g h100g hgap hfill hstand hVG hwGt hVf
  obtain ⟨vt, hvt1, hvt2⟩ := hsame
  have hgrid' := hGrid xU y₀ hl0 (by linarith only [h8l, hl0]) hdl (by linarith only [hσ1]) hσ2
    centers hF hqm hqeq Vf wG (fun t => poisson_equation_of_weakSolution hwG t)
    ⟨vt, hvt1.mono fun x hx => hx.symm, hvt2.mono fun x hx => hx.symm⟩
  dsimp only at hgrid'
  rw [hsqrt] at hgrid'
  -- the exceptional cover
  have hrs0 : 0 < rs := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
    have h2 : 0 < R ^ (1 - K.tau α / 8) := Real.rpow_pos_of_pos hR0 _
    change 0 < 4 * Real.sqrt d * R ^ (1 - K.tau α / 8)
    positivity
  obtain ⟨hVfin, hVb⟩ := hVol centers hrs0
  have hbB : (volume (U ∩ ⋃ c ∈ centers, eBall c (2 * rs))).toReal ^ (1 / (d : ℝ)) ≤
      (Cv * (4 * Real.sqrt d)) * (Real.sqrt centers.card * R * R ^ (-(K.tau α / 8))) := by
    refine le_trans (Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hVfin (measure_mono inter_subset_right)) (by positivity)) ?_
    refine hVb.trans (le_of_eq ?_)
    have : R ^ (1 - K.tau α / 8) = R * R ^ (-(K.tau α / 8)) := by
      rw [sub_eq_add_neg, Real.rpow_add hR0, Real.rpow_one]
    change Cv * Real.sqrt centers.card * (4 * Real.sqrt d * R ^ (1 - K.tau α / 8)) = _
    rw [this]
    ring
  -- the grid sum
  have hsumA' : Real.sqrt (∑ᶠ z ∈ {z : Fin d → ℤ |
        cube (latticePoint y₀ + l • latticePoint z) l ⊆ U ∧
        Disjoint (cube (latticePoint y₀ + l • latticePoint z) l)
          (U ∩ closure (⋃ o ∈ centers, eBall o rs)) ∧
        ∀ q ∈ cube (latticePoint y₀ + l • latticePoint z) l, ∀ b ∈ frontier U, 2 * l ≤ dist q b},
      l ^ d * vecNormSq (⨍ x in cube (latticePoint y₀ + l • latticePoint z) l,
        (constitutiveQhat kit H U (fun x => matVecMul (c x) (V.grad x)) F x - σ • Vf.grad x))) ≤
      E.cDepth ^ (N + 1) * ((Real.sqrt eS + (if uStar H U = 0 then (0 : ℝ) else
        lamS ^ (-(1 / 2 : ℝ)) * ((1 + uStar H U) / l) ^ (1 / 2 : ℝ))) *
          (A + Gn + uStar H U * Fn) +
        (l + uStar H U * lamS ^ (-(1 / 2 : ℝ))) * Fn) := by
    refine hsumA.trans (le_of_eq ?_)
    rw [vecLpNorm_two_toReal G.gradMemL2, hFn]
  have hBr : 0 ≤ (Real.sqrt eS + (if uStar H U = 0 then (0 : ℝ) else
        lamS ^ (-(1 / 2 : ℝ)) * ((1 + uStar H U) / l) ^ (1 / 2 : ℝ))) *
          (A + Gn + uStar H U * Fn) +
        (l + uStar H U * lamS ^ (-(1 / 2 : ℝ))) * Fn :=
    add_nonneg (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) hθ0)
      (add_nonneg (add_nonneg hA0 hGn0) (mul_nonneg hu0 hFn0)))
      (mul_nonneg (add_nonneg hl0.le (mul_nonneg hu0 (Real.rpow_nonneg hlam.le _))) hFn0)
  have hMs := hsumA'.trans (mul_le_mul_of_nonneg_right hMd hBr)
  -- the defect `J` on the inner cube
  let E' : Set (Vec d) := {x ∈ U | l < Metric.infDist x (frontier U)}
  have hE'U : E' ⊆ U := fun x hx => hx.1
  have hqmE : MemVectorL2On E' (constitutiveQhat kit H U (fun x => matVecMul (c x) (V.grad x)) F) :=
    fun i => (hqm i).mono_measure (Measure.restrict_mono_set volume hE'U)
  have hVfE : MemVectorL2On E' Vf.grad :=
    fun i => (Vf.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hE'U)
  have hPle := sqrt_setIntegral_smul_sub_le hqmE hVfE (a := σ) (by linarith only [hσ1])
  have hVfm : Real.sqrt (∫ x in E', vecNormSq (Vf.grad x)) ≤
      Real.sqrt (∫ x in U, vecNormSq (Vf.grad x)) :=
    sqrt_setIntegral_vecNormSq_mono Vf.gradMemL2 hE'U
  have hP2 : Real.sqrt (∫ x in E', vecNormSq (σ • Vf.grad x -
      constitutiveQhat kit H U (fun x => matVecMul (c x) (V.grad x)) F x)) ≤
      Real.sqrt (∫ x in E', vecNormSq (constitutiveQhat kit H U
        (fun x => matVecMul (c x) (V.grad x)) F x)) +
        2 * Real.sqrt (∫ x in U, vecNormSq (Vf.grad x)) := by
    refine hPle.trans (add_le_add le_rfl ?_)
    calc σ * Real.sqrt (∫ x in E', vecNormSq (Vf.grad x))
        ≤ σ * Real.sqrt (∫ x in U, vecNormSq (Vf.grad x)) :=
          mul_le_mul_of_nonneg_left hVfm (by linarith only [hσ1])
      _ ≤ 2 * Real.sqrt (∫ x in U, vecNormSq (Vf.grad x)) :=
          mul_le_mul_of_nonneg_right hσ2 (Real.sqrt_nonneg _)
  -- the conclusion
  have hN0 : (eLpNorm (fun x => Vflat.toFun x - wG.toFun x) 2 (volume.restrict U)).toReal =
      Real.sqrt (∫ x in U, (Vf.toFun x - wG.toFun x) ^ 2) := by
    rw [← hVfV]
    exact toReal_eLpNorm_two_eq_sqrt_sq (Vf.memL2.sub wG.memL2)
  rw [hN0]
  have hHf' : Real.sqrt (∫ x in U, vecNormSq (Vf.grad x)) ≤ C₁ * M ^ 2 * D := hHf
  exact dual_assemble (Cg := Cg) (C₁ := C₁) (Cb := Cv * (4 * Real.sqrt d)) (M := M) (R := R) (l := l)
    (s := s) (e := Real.sqrt eS) (D := D) (Gn := Gn) (Fn := Fn) (A := A) (uS := uStar H U)
    (D₀ := A + Gn + uStar H U * Fn) (k' := Real.sqrt centers.card)
    (t := R ^ (-(K.tau α / 8))) (κC := κ.C)
    hCg hC₁ hCb hM1 hR0 hs0 hs1 hls (Real.sqrt_nonneg _) hD0 hFn0 (Real.sqrt_nonneg _)
    (Real.rpow_nonneg hR0.le _) (add_nonneg (add_nonneg hA0 hGn0) (mul_nonneg hu0 hFn0))
    hgrid' hMs hSrc hθs le_rfl hA hGnD hRFD huSR hHf' hQn' hκM hA0 hu0 hP2 le_rfl hbB
    (Real.sqrt_nonneg _)

end IsotropicDrift.Foundations.DirichletDual
