/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Foundations.ConstitutiveCore.StripBudget
import IsotropicDrift.Construction.EndgameDefs
import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.ConstitutiveCore.Core
import IsotropicDrift.Proofs.Dirichlet.Lift
import IsotropicDrift.Proofs.Dirichlet.Chain
import IsotropicDrift.Proofs.Dirichlet.Assemble
import IsotropicDrift.Proofs.Dirichlet.Scales
import IsotropicDrift.Proofs.Dirichlet.CoreAux
import IsotropicDrift.Foundations.DirichletCore.TraceComparison
import IsotropicDrift.Foundations.DirichletDrift.EndDrift
import IsotropicDrift.Foundations.DirichletDual.FlatBound
import IsotropicDrift.Foundations.DirichletDual.DualBound
import IsotropicDrift.Foundations.DirichletDual.DualBridge
import IsotropicDrift.Foundations.DirichletCore.LiftEstimate
import IsotropicDrift.Foundations.DirichletCore.StageCoefficients
import IsotropicDrift.Foundations.DirichletCore.StructureComparison
import IsotropicDrift.Foundations.ConstitutiveCore.Thresholds
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The comparison argument of `t.dirichlet`: lift, trace, flattening and duality terms

The paper, Section 15. For the data of stage `n(m)` on the
cube `□_m`, the lift `G` of the trace of `g`, the comparison solutions `u_G`, `V`, `w_G` and the
flattening `V♭` are built, and `‖u - w‖` is bounded by `‖u_G - V‖` plus the trace, flattening and
duality terms. The drift term `‖u_G - V‖` is treated in `DriftApply`.
-/


public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology
open IsotropicDrift.Construction IsotropicDrift.Foundations IsotropicDrift.Foundations.ConstitutiveCore
open IsotropicDrift.Foundations.DirichletCore IsotropicDrift.Foundations.DirichletDual

namespace IsotropicDrift.Proofs.Dirichlet

variable {d : ℕ}

/-- The part of the proof of `t.dirichlet` shared by the two source classes: lifts, the
comparison objects, and the flattening, duality and trace terms (Section 15). -/
theorem dirichlet_core (d : ℕ) (hd : 3 ≤ d) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (κ : KitConstants d) (kit : Kit d), (∀ p, KitSpec κ p kit) →
    ∀ (K : DimensionalConstants d) {α : ℝ}, 1 < α → K.cEff ≤ κ.cStar →
      κ.RStar ≤ K.rSep / (2 * cRad d * cAttach d) - 1 →
      90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep →
    ∀ E : ExtraConstants d,
      C₀ * max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) * κ.C ^ 2 ≤ E.cDepth →
    ∃ m₀ : ℕ, ∀ S : ScaleParameters K α, m₀ ≤ S.mBase →
    ∃ R₀ : ℝ, ∀ {pp : ℝ}, (d : ℝ) < pp → ∃ C Cg Ce : ℝ, 0 ≤ C ∧ 0 ≤ Cg ∧ 0 ≤ Ce ∧
    ∀ m : ℕ, R₀ ≤ (3 : ℝ) ^ m →
    ∀ {Lam : ℝ}, 1 ≤ Lam → ∀ {a : Vec d → Mat d} {b : Vec d → Vec d},
      InRealizationSpace Lam ⟨a, fun _ => b⟩ →
    ∀ {σ : ℝ} {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d} {h : Vec d → Mat d}
      {Dh : Fin d → Fin d → Vec d → Vec d} {H : Set (Label d)},
      IsStageData S (S.stage m) σ ρ Dρ h Dh H →
    ∀ (centers : Finset (Vec d)) {CB : ℝ},
      StructureBounds S CB a b (S.stage m) σ ρ Dρ h Dh H m
        (⋃ x ∈ centers, eBall x (4 * Real.sqrt d * (3 : ℝ) ^ ((1 - K.tau α / 8) * m))) →
    ∀ {Fu Fw : Vec d → ℝ}, MemLp Fu 2 (volume.restrict (triadicCube d m)) →
      MemLp Fw 2 (volume.restrict (triadicCube d m)) →
      (¬ Fu =ᵐ[volume.restrict (triadicCube d m)] 0 → centers = ∅) →
      (¬ Fw =ᵐ[volume.restrict (triadicCube d m)] 0 → centers = ∅) →
    ∀ g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal pp),
    ∀ u w : H1Function (triadicCube d m),
      HasBoundaryValues u g →
      IsWeakSolution (triadicCube d m) (gaugedCoeff a ρ h) (gaugedDrift a b ρ Dρ Dh) Fu u →
      HasBoundaryValues w g →
      IsWeakSolution (triadicCube d m) (fun _ => σ • (1 : Mat d)) 0 Fw w →
      let U := triadicCube d m
      let R : ℝ := (3 : ℝ) ^ m
      let M : ℝ := E.cDepth ^ (S.stage m + 1)
      let c := gaugedCoeff a ρ h
      let e := gaugedDrift a b ρ Dρ Dh
      let a0 := (avgLpNorm (ENNReal.ofReal pp) U (fun x => vecEuclideanNorm (g.grad x))).toReal
      let Fn := Real.sqrt (∫ x in U, Fw x ^ 2)
      ∃ (G uG V : H1Function U) (Γ : ℝ), 0 ≤ Γ ∧
        SameTrace uG G ∧ SameTrace V G ∧ IsWeakSolution U c e Fu uG ∧
        IsWeakSolution U c 0 Fw V ∧
        (centers.Nonempty → ∀ᵐ x ∂volume.restrict U, |uG.toFun x| ≤ Γ ∧ |V.toFun x| ≤ Γ) ∧
        Γ ≤ Cg * R * a0 ∧
        Real.sqrt (∫ x in U, vecNormSq (G.grad x)) ≤ Cg * M * R ^ ((d : ℝ) / 2) * a0 ∧
        Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))) ≤
          Ce * M * (Real.sqrt (∫ x in U, vecNormSq (G.grad x)) + R * Fn) ∧
        (eLpNorm (fun x => u.toFun x - w.toFun x) 2 (volume.restrict U)).toReal ≤
          (eLpNorm (fun x => uG.toFun x - V.toFun x) 2 (volume.restrict U)).toReal +
          C * M ^ 3 * R ^ ((d : ℝ) / 2) * R *
            (a0 + R * (Fn / R ^ ((d : ℝ) / 2))) *
            ((1 + Real.sqrt centers.card) * R ^ (-(K.tau α / 16)) +
              R ^ (-(K.tau α * (1 - (d : ℝ) / pp) / 4))) := by
  classical
  obtain ⟨Cfl, hCfl, hFl⟩ := end_flat_bound d hd
  obtain ⟨Cdu, C₀, hCdu, hC₀, hDu⟩ := end_dual_bound d hd
  obtain ⟨Ce, hCe, hEn⟩ := exists_lift_and_flat_energy_bound d hd
  refine ⟨C₀, hC₀, ?_⟩
  intro κ kit hKit K α hα hcs hRs hsep E hE
  obtain ⟨b1, hb1⟩ := exists_constitutive_scale_threshold hd hα κ hsep
  obtain ⟨b2, hb2⟩ := exists_dirichlet_scale_bundle hd hα (K := K)
  obtain ⟨b3, hb3⟩ := hDu κ K hα hcs hRs hsep E hE
  refine ⟨max (max b1 b2) (max b3 (κ.mThr K α)), fun S hS => ?_⟩
  have hS1 : b1 ≤ S.mBase := (le_max_left _ _).trans ((le_max_left _ _).trans hS)
  have hS2 : b2 ≤ S.mBase := (le_max_right _ _).trans ((le_max_left _ _).trans hS)
  have hS3 : b3 ≤ S.mBase := (le_max_left _ _).trans ((le_max_right _ _).trans hS)
  have hS4 : κ.mThr K α ≤ S.mBase := (le_max_right _ _).trans ((le_max_right _ _).trans hS)
  let p0 : ConstructionParams d := ⟨K, E, α, S, 1, 1⟩
  have hfill0 : FillIISpec κ p0 kit.fillComp := (hKit p0).2.2.2.1
  have hflat0 : FlatSpec κ kit.currentRep := (hKit p0).2.2.2.2.2.2.1
  obtain ⟨h0g, h100g, hgS, hsum, hsumle, hadm⟩ := hb1 S hS1
  have hstand : κ.Standing p0 := ⟨hd, hcs, hRs, hgS, hsum, hsumle, hS4⟩
  obtain ⟨Rd, hRdual⟩ := hb3 S hS3 1 1 kit hfill0 hflat0
  obtain ⟨Rs, hRs'⟩ := hb2 p0 rfl rfl hS2
  refine ⟨max Rd Rs, fun {pp} hpp => ?_⟩
  obtain ⟨C1l, C2l, C3l, hC1l, hC2l, hC3l, hLift⟩ := exists_dirichlet_lift d hd hpp
  obtain ⟨Cas, hCas, hAs⟩ :=
    assemble_flat_dual d hd hpp Cfl Cdu C1l C2l C3l hCfl hCdu hC1l hC2l hC3l
  refine ⟨Cas, max C1l C3l, Ce, hCas, hC1l.trans (le_max_left _ _), hCe, fun m hm => ?_⟩
  have hmd : Rd ≤ (3 : ℝ) ^ m := (le_max_left _ _).trans hm
  have hms : Rs ≤ (3 : ℝ) ^ m := (le_max_right _ _).trans hm
  intro Lam hLam a b hReal σ ρ Dρ h Dh H hStage centers CB hSB Fu Fw hFu hFw hFu0 hF0 g u w hug hueq
    hwg hweq U R M c e a0 Fn
  obtain ⟨hσ1, hσ2, hρCont, hρPos, hρW, hsk, hhW, hH⟩ := hStage
  have hR0 : (0 : ℝ) < R := by positivity
  have hUd := PoincareForms.isOpenBoundedConvexDomain_cube (0 : Vec d) R
  have hUo : IsOpen U := hUd.isOpen
  have hUb : Bornology.IsBounded U := hUd.isBoundedDomain.isBounded
  have hne : U.Nonempty := ⟨0, PoincareForms.center_mem_cube 0 hR0⟩
  obtain ⟨hu0, hR1, hl0, hlR, h8l, h100, hrsR, hdl, hu22, hlab, hSm, hθ⟩ := hRs' m hms H hH U
  obtain ⟨hρTop, he, hρfloor, hcm, k0, M0, hk0, hbc⟩ :=
    stage_coefficients_qualitative hd hUo hUb hne hLam hReal hρPos hρCont hρW hhW hsk
  let l : ℝ := S.r (S.stage m)
  let rs : ℝ := 4 * Real.sqrt d * R ^ (1 - K.tau α / 8)
  have hrsE : rs = 4 * Real.sqrt d * (3 : ℝ) ^ ((1 - K.tau α / 8) * (m : ℝ)) := by
    have he : R ^ (1 - K.tau α / 8) = (3 : ℝ) ^ ((1 - K.tau α / 8) * (m : ℝ)) := by
      change ((3 : ℝ) ^ m) ^ (1 - K.tau α / 8) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    change 4 * Real.sqrt d * R ^ (1 - K.tau α / 8) = _
    rw [he]
  have hSB' : StructureBounds S CB a b (S.stage m) σ ρ Dρ h Dh H m
      (⋃ o ∈ centers, eBall o rs) := by rw [hrsE]; exact hSB
  have hBmeas : MeasurableSet (⋃ o ∈ centers, eBall o rs) :=
    (isOpen_biUnion fun o _ => isOpen_eBall o _).measurableSet
  have hδ0 : 0 ≤ K.delta α := by rw [K.delta_eq]; have := K.tau_pos hα; positivity
  have hRδ : (1 : ℝ) ≤ R ^ (K.delta α) := Real.one_le_rpow hR1 hδ0
  have hu22' : 22 * uStar H U < l := by
    have := mul_le_mul_of_nonneg_right hRδ hu0
    linarith only [hu22, this]
  obtain ⟨hCH, hOff, hFloorB⟩ := constitutiveHyp_of_structureBounds p0 m hH hσ1 hσ2 hρPos hBmeas
    hSB' hk0 hcm hbc hρfloor h8l hu22'
  -- the depth factor
  have hκ1 := κ.one_le_C
  have hCdep : κ.C ≤ E.cDepth := by
    refine le_trans ?_ hE
    have hmax : 1 ≤ max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) := le_max_left _ _
    have hcm1 : 1 ≤ C₀ * max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) :=
      one_le_mul_of_one_le_of_one_le hC₀ hmax
    have h2 : κ.C ≤ κ.C ^ 2 := by nlinarith only [hκ1]
    exact h2.trans (by
      have := le_mul_of_one_le_left (sq_nonneg κ.C) hcm1
      linarith only [this])
  have hM1 : 1 ≤ M := one_le_pow₀ (hκ1.trans hCdep)
  have hkM : κ.C ^ (S.stage m + 1) ≤ M :=
    pow_le_pow_left₀ (zero_le_one.trans hκ1) hCdep _
  obtain ⟨hgap, -⟩ := hadm (S.stage m) H hH
  have hAb := isBounded_active_fill (p := p0) hH hUb h0g h100g hgap
  have hWin : IsFillWindow U := ⟨hUo, Or.inl ⟨0, R, hR0, rfl⟩⟩
  -- the scales of the flattening and the cutoff
  let L : ℝ := R ^ (K.delta α / 2)
  have hL1 : 1 ≤ L := Real.one_le_rpow hR1 (by positivity)
  have hRd : 0 < R ^ (K.delta α) := Real.rpow_pos_of_pos hR0 _
  let r : ℝ := l / (2 * R ^ (K.delta α))
  have hr : 0 < r := by positivity
  have hrad : 8 * uStar H U < r := by
    have h1 : 16 * R ^ (K.delta α) * uStar H U < l := by
      linarith only [hu22, mul_nonneg hRd.le hu0]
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
    nlinarith only [h8l, hR0, hRd, hl0]
  have hLr : L * r ≤ l := by
    have hLle : L ≤ R ^ (K.delta α) := by
      change R ^ (K.delta α / 2) ≤ R ^ (K.delta α)
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith only [hδ0])
    change L * (l / (2 * R ^ (K.delta α))) ≤ l
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [hLle, hl0, hRd]
  have hrl : r ≤ l := by
    change l / (2 * R ^ (K.delta α)) ≤ l
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hl0, hRd, hRδ]
  have hsd : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]; exact_mod_cast (show 1 ≤ d by omega)
  have hlrs : l ≤ rs := by
    have := mul_le_mul_of_nonneg_right hsd hl0.le
    change l ≤ 4 * Real.sqrt d * R ^ (1 - K.tau α / 8)
    nlinarith only [this, hdl, hl0]
  have hrs0 : 0 < rs := lt_of_lt_of_le hl0 hlrs
  -- the lift
  have h8l' : 8 * uStar H U ≤ l := by linarith only [hu22', hu0]
  have h8R : 8 * uStar H (cube (0 : Vec d) R) ≤ R := by
    have : 8 * uStar H U ≤ 8 * l := by linarith only [h8l', hl0]
    exact this.trans h8l
  have h8r : 8 * uStar H (cube (0 : Vec d) R) ≤ l := h8l'
  obtain ⟨gt, G, t, hgtF, hgtG, hGfill, hG0, hGn, hGB, hGΓ⟩ :=
    hLift (P := p0) hH h0g h100g hgap hfill0 hstand 0 hR0 hl0 h8R h8r hM1 hkM g
  -- solutions and the flattening
  have hfin : IsFiniteMeasure (volumeOn U) := finiteMeasure_volumeOn_cube 0 hR0
  have hσpos : 0 < σ := by linarith only [hσ1]
  obtain ⟨⟨uG, huGt, huGeq⟩, ⟨V, hVt, hVeq⟩, ⟨wG, hwGt, hwGeq⟩⟩ :=
    exists_comparison_solutions hd hUo hUb hcm hk0 hbc.bound hbc.coercive he hσpos hFu hFw G
  obtain ⟨Vf, hVf⟩ := exists_vflat (p := p0) hH hWin hAb hfill0 hstand G V hVt
  -- the shifted solutions
  let ut : H1Function U := u - PDE.H1Function.const (U := U) t
  let wt : H1Function U := w - PDE.H1Function.const (U := U) t
  have hut : SameTrace ut gt := sameTrace_shift hug t hgtF hgtG
  have hwt : SameTrace wt gt := sameTrace_shift hwg t hgtF hgtG
  have hueq' : IsWeakSolution U c e Fu ut :=
    DirichletDrift.isWeakSolution_congr_grad
      (Filter.EventuallyEq.of_eq (grad_sub_const u t).symm) hueq
  have hweq' : IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 Fw wt :=
    DirichletDrift.isWeakSolution_congr_grad
      (Filter.EventuallyEq.of_eq (grad_sub_const w t).symm) hweq
  have hB : ∀ᵐ x ∂volume.restrict U, |gt.toFun x - G.toFun x| ≤
      C2l * R * (l / R) ^ (1 - (d : ℝ) / pp) * a0 :=
    hGB.mono fun x hx => by rw [abs_sub_comm]; exact hx
  have hTri := trace_triangle hd hUo hUb hcm hk0 hbc.bound hbc.coercive he hσpos hFu hFw
    (gt := gt) (G := G) (u := ut) (w := wt) (uG := uG) (wG := wG) (V := V) (Vf := Vf)
    hut hwt huGt hwGt hueq' huGeq hweq' hwGeq hB
  have hN2 : (fun x => ut.toFun x - wt.toFun x) = fun x => u.toFun x - w.toFun x := by
    funext x
    change (u.toFun x - t) - (w.toFun x - t) = _
    ring
  rw [hN2] at hTri
  -- the floors
  have hlam : 0 < R ^ (-K.delta α) := Real.rpow_pos_of_pos hR0 _
  have hlamE : R ^ (-K.delta α) = (3 : ℝ) ^ (-(K.delta α * m)) := by
    change ((3 : ℝ) ^ m) ^ (-K.delta α) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hL' : (R ^ (-K.delta α)) ^ (-(1 / 2 : ℝ)) = L := by
    change (R ^ (-K.delta α)) ^ (-(1 / 2 : ℝ)) = R ^ (K.delta α / 2)
    rw [← Real.rpow_mul hR0.le]
    congr 1
    ring
  have hFloorLam : ∀ᵐ x ∂volume.restrict (U \ ⋃ o ∈ centers, eBall o rs), ∀ v : Vec d,
      R ^ (-K.delta α) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (c x)) v) := by
    filter_upwards [hFloorB] with x hx v
    rw [hlamE]
    exact hx v
  have hFloorL : ∀ᵐ x ∂volume.restrict (U \ ⋃ o ∈ centers, eBall o rs), ∀ v : Vec d,
      vecEuclideanNorm v ≤ L * Truncation.formMagnitude (symmPart (c x)) v := by
    filter_upwards [hFloorLam] with x hx v
    rw [← hL']
    exact vecEuclideanNorm_le_of_floor hlam (hx v)
  have hFl' : (Fw =ᵐ[volume.restrict U] 0) ∨ ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecEuclideanNorm v ≤ L * Truncation.formMagnitude (symmPart (c x)) v := by
    by_cases h0 : Fw =ᵐ[volume.restrict U] 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hBs : (⋃ o ∈ centers, eBall o rs) = ∅ := by rw [hF0 h0]; simp
      have := hFloorL
      rwa [hBs, sdiff_empty] at this
  -- the sup bounds in the exceptional case
  have hFu0' : centers.Nonempty → Fu =ᵐ[volume.restrict U] 0 := fun hne => by
    by_contra h
    exact (Finset.not_nonempty_iff_eq_empty.mpr (hFu0 h)) hne
  have hFw0' : centers.Nonempty → Fw =ᵐ[volume.restrict U] 0 := fun hne => by
    by_contra h
    exact (Finset.not_nonempty_iff_eq_empty.mpr (hF0 h)) hne
  have hb0 : ∀ i : Fin d, MemLp (fun x => (0 : Vec d → Vec d) x i) (2 * d : ℕ)
      (volume.restrict U) := fun i => by
    simp
  have hΓ : centers.Nonempty → ∀ᵐ x ∂volume.restrict U,
      |V.toFun x| ≤ C3l * R * a0 ∧ |G.toFun x| ≤ C3l * R * a0 := fun hne =>
    (ae_abs_le_of_homogeneous hd hUo hUb hcm hk0 hbc.bound hbc.coercive hb0
      (isWeakSol_zero_of_ae_zero (hFw0' hne) hVeq) hVt hGΓ).mp
      (hGΓ.mono fun x hx hv => ⟨hv, hx⟩)
  have hΓu : centers.Nonempty → ∀ᵐ x ∂volume.restrict U,
      |uG.toFun x| ≤ C3l * R * a0 ∧ |V.toFun x| ≤ C3l * R * a0 := fun hne =>
    (ae_abs_le_of_homogeneous hd hUo hUb hcm hk0 hbc.bound hbc.coercive he
      (isWeakSol_zero_of_ae_zero (hFu0' hne) huGeq) huGt hGΓ).mp
      ((hΓ hne).mono fun x hx hu => ⟨hu, hx.1⟩)
  have hΓ0 : 0 ≤ C3l * R * a0 := by
    have : 0 ≤ a0 := ENNReal.toReal_nonneg
    positivity
  -- the flattening term
  have hFlat := hFl (p := p0) (n := S.stage m) (H := H) 0 hR0 hH hAb h0g h100g hgap hfill0 hstand
    hr hrad hM1 hL1 hkM hscale hLr centers hrs0 (hrl.trans hlrs) hk0 hbc hOff hFloorL hFw hF0
    V G Vf hVt hVeq hG0 hVf hΓ0 hΓ
  -- the duality term
  have hCH' : ConstitutiveHyp p0 (S.stage m) H 0 R l σ (R ^ (-K.delta α))
      ((3 : ℝ) ^ (-(K.tau α * m / 2))) c (U ∩ closure (⋃ o ∈ centers, eBall o rs)) := by
    rw [hlamE]
    exact hCH
  have hDual := hRdual m hmd H 0 centers hM1 le_rfl hCH' hOff hFloorLam hFw hF0 gt G V Vf wG hGfill
    hVt hVeq hG0 hVf hwGt hwGeq
  -- the energy bound
  obtain ⟨hVe, -⟩ := hEn (p := p0) 0 hR0 hH hAb h0g h100g hgap hfill0 hstand hr hrad hM1 hL1 hkM
    hscale hk0 hbc hOff hFw hFl' V G Vf hVt hVeq hG0 hVf
  -- the real bookkeeping
  have hτ := K.tau_pos hα
  have hτ1 : K.tau α ≤ 1 := K.tau_bounds.1.trans (by norm_num)
  have hsqv : Real.sqrt (volume.real U) = R ^ ((d : ℝ) / 2) := sqrt_volume_real_cube 0 hR0
  have hVV : 0 < R ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hR0 _
  have ha0 : 0 ≤ a0 := ENNReal.toReal_nonneg
  have hFn0 : 0 ≤ Fn := Real.sqrt_nonneg _
  have hGn0 : 0 ≤ Real.sqrt (∫ x in U, vecNormSq (G.grad x)) := Real.sqrt_nonneg _
  have heb : Real.sqrt ((3 : ℝ) ^ (-(K.tau α * m / 2))) ≤ R ^ (-(K.tau α / 4)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    change _ ≤ ((3 : ℝ) ^ m) ^ (-(K.tau α / 4))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply le_of_eq
    congr 1
    ring
  have hFnb : Fn ≤ R ^ ((d : ℝ) / 2) * (Fn / R ^ ((d : ℝ) / 2)) := by
    rw [mul_div_cancel₀ _ hVV.ne']
  have hTr : 2 * Real.sqrt (volume.real U) * (C2l * R * (l / R) ^ (1 - (d : ℝ) / pp) * a0) ≤
      2 * R ^ ((d : ℝ) / 2) * (C2l * R * (l / R) ^ (1 - (d : ℝ) / pp) * a0) := by
    rw [hsqv]
  have hAss := hAs (R := R) (M := M) (l := l) (k := (centers.card : ℝ)) (τ := K.tau α)
    (a0 := a0) (aF := Fn / R ^ ((d : ℝ) / 2))
    (Gn := Real.sqrt (∫ x in U, vecNormSq (G.grad x))) (Fn := Fn)
    (D := Real.sqrt (∫ x in U, vecNormSq (G.grad x)) + R * Fn) (Γ := C3l * R * a0) (rs := rs)
    (e := (3 : ℝ) ^ (-(K.tau α * m / 2)))
    (Tr := 2 * Real.sqrt (volume.real U) * (C2l * R * (l / R) ^ (1 - (d : ℝ) / pp) * a0))
    (Fl := (eLpNorm (fun x => V.toFun x - Vf.toFun x) 2 (volume.restrict U)).toReal)
    (Du := (eLpNorm (fun x => Vf.toFun x - wG.toFun x) 2 (volume.restrict U)).toReal)
    hR1 hM1 hl0 hτ hτ1 hlR (Nat.cast_nonneg _) ha0 (div_nonneg hFn0 hVV.le) hGn0 hFn0 rfl rfl
    (by positivity) heb hGn hFnb hΓ0 le_rfl hTr hFlat hDual
  refine ⟨G, uG, V, C3l * R * a0, hΓ0, huGt, hVt, huGeq, hVeq, hΓu, ?_, ?_, hVe, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hR0.le) ha0
  · refine hGn.trans ?_
    have h1 : C1l ≤ max C1l C3l := le_max_left _ _
    have hM0 : 0 ≤ M := zero_le_one.trans hM1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 hM0) hVV.le) ha0
  · linarith only [hTri, hAss]

end IsotropicDrift.Proofs.Dirichlet
