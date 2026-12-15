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
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Frozen.Defs.NegNorm
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Frozen.Defs.CRad
import IsotropicDrift.Construction.EndgameDefs
import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.ConstitutiveCore.Core
import IsotropicDrift.Foundations.DirichletDrift.EndDrift
import IsotropicDrift.Foundations.Truncation.WeightedNorm
import IsotropicDrift.Proofs.Dirichlet.Scales
import IsotropicDrift.Proofs.Dirichlet.FinalAux
import IsotropicDrift.Foundations.DirichletDual.DualBridge
import IsotropicDrift.Foundations.DirichletCore.StageCoefficients
import IsotropicDrift.Foundations.DirichletCore.StructureComparison
import IsotropicDrift.Foundations.ConstitutiveCore.Thresholds
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The drift estimate at the comparison stage

The paper, Section 15. The library estimate `end_drift_bound`
is instantiated with the data of stage `n(m)` on the cube `□_m`: the coefficient, the drift and
the cutoff of the exceptional cover come from `t.structure`, and the scale relations from the
bundle of `Scales`. The factor `ϑ` is replaced by its bound `Y` from `t.structure`(ii).
-/


public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology
open IsotropicDrift.Construction IsotropicDrift.Foundations IsotropicDrift.Foundations.ConstitutiveCore
open IsotropicDrift.Foundations.Truncation IsotropicDrift.Foundations.RoughDrift
open IsotropicDrift.Foundations.DirichletCore IsotropicDrift.Foundations.DirichletDual
open IsotropicDrift.Foundations.DirichletDrift

namespace IsotropicDrift.Proofs.Dirichlet

variable {d : ℕ}

open Classical in
/-- The drift estimate e.end.drift (Section 15) at the comparison stage, for a
Hölder source: the library `end_drift_bound` with the stage data inserted. `Y` replaces `ϑ`. -/
theorem dirichlet_drift (d : ℕ) (hd : 3 ≤ d) :
    ∃ C cD : ℝ, 0 ≤ C ∧ 0 < cD ∧
    ∀ (κ : KitConstants d) (kit : Kit d), (∀ p, KitSpec κ p kit) →
    ∀ (K : DimensionalConstants d) {α : ℝ}, 1 < α → K.cEff ≤ κ.cStar →
      κ.RStar ≤ K.rSep / (2 * cRad d * cAttach d) - 1 →
      90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep →
    ∀ E : ExtraConstants d, κ.C ≤ E.cDepth →
    ∃ m₀ : ℕ, ∀ S : ScaleParameters K α, m₀ ≤ S.mBase →
    ∃ R₀ : ℝ, ∀ m : ℕ, R₀ ≤ (3 : ℝ) ^ m →
    ∀ {Lam : ℝ}, 1 ≤ Lam → ∀ {a : Vec d → Mat d} {b : Vec d → Vec d},
      InRealizationSpace Lam ⟨a, fun _ => b⟩ →
    ∀ {σ : ℝ} {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d} {h : Vec d → Mat d}
      {Dh : Fin d → Fin d → Vec d → Vec d} {H : Set (Label d)},
      IsStageData S (S.stage m) σ ρ Dρ h Dh H →
    ∀ (centers : Finset (Vec d)) {CB : ℝ},
      StructureBounds S CB a b (S.stage m) σ ρ Dρ h Dh H m
        (⋃ x ∈ centers, eBall x (4 * Real.sqrt d * (3 : ℝ) ^ ((1 - K.tau α / 8) * m))) →
    E.cDepth ^ (S.stage m + 1) * (max CB 0 * (3 : ℝ) ^ (-(K.tau α * m / 5))) ≤ cD →
    ∀ {f : Vec d → ℝ} {ρbar : ℝ},
      MemLp (fun x => (ρ x - ρbar) * f x) 2 (volume.restrict (triadicCube d m)) →
    ∀ (uG V G : H1Function (triadicCube d m)), SameTrace uG G → SameTrace V G →
      IsWeakSolution (triadicCube d m) (gaugedCoeff a ρ h) (gaugedDrift a b ρ Dρ Dh)
        (fun x => ρ x * f x) uG →
      IsWeakSolution (triadicCube d m) (gaugedCoeff a ρ h) 0 (fun x => ρbar * f x) V →
    ∀ {Γ : ℝ}, 0 ≤ Γ →
      (centers.Nonempty → ∀ᵐ x ∂volume.restrict (triadicCube d m),
        |uG.toFun x| ≤ Γ ∧ |V.toFun x| ≤ Γ) →
    ∀ {μ s : ℝ},
      (¬ f =ᵐ[volume.restrict (triadicCube d m)] 0 →
        centers = ∅ ∧ 0 < μ ∧ μ ≤ 1 ∧ 0 < s ∧ s ≤ 1 ∧
        ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
          negNorm (triadicCube d m) (fun x => ρ x - ρbar) ≤ ENNReal.ofReal μ ∧
        MemLp (fun x => ρ x - ρbar) ⊤ (volume.restrict (triadicCube d m)) ∧
        Real.sqrt (∫ x in triadicCube d m, (ρ x - ρbar) ^ 2) ≤
          5 * Real.sqrt (volume.real (triadicCube d m)) ∧
        holderSeminorm (closure (triadicCube d m)) s f < ⊤) →
      let U := triadicCube d m
      let R : ℝ := (3 : ℝ) ^ m
      let M : ℝ := E.cDepth ^ (S.stage m + 1)
      let c := gaugedCoeff a ρ h
      let L : ℝ := R ^ (K.delta α / 2)
      let rs := 4 * Real.sqrt d * R ^ (1 - K.tau α / 8)
      let Y : ℝ := max CB 0 * (3 : ℝ) ^ (-(K.tau α * m / 5))
      let Vₑ := Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
      let Sf := if f =ᵐ[volume.restrict U] 0 then 0 else
        C * M * R * (μ * L * Real.sqrt (∫ x in U, f x ^ 2) +
          μ ^ s * (R ^ s * (holderSeminorm U s f).toReal) * Real.sqrt (volume.real U))
      (eLpNorm (fun x => uG.toFun x - V.toFun x) 2 (volume.restrict U)).toReal ≤
        C * M ^ 2 * R * Y * Vₑ + C * M * R * Sf +
        C * M * R * Real.sqrt centers.card * rs ^ ((d : ℝ) / 2 - 1) * Γ := by
  obtain ⟨C, cD, hC, hcD, hMain⟩ := end_drift_bound d hd
  refine ⟨C, cD, hC, hcD, ?_⟩
  intro κ kit hKit K α hα hcs hRs hsep E hE
  obtain ⟨m₁, hm₁⟩ := hMain K hα hsep
  obtain ⟨b1, hb1⟩ := exists_constitutive_scale_threshold hd hα κ hsep
  obtain ⟨b2, hb2⟩ := exists_dirichlet_scale_bundle hd hα (K := K)
  refine ⟨max (max m₁ b1) (max b2 (κ.mThr K α)), fun S hS => ?_⟩
  have hS1 : m₁ ≤ S.mBase := (le_max_left _ _).trans ((le_max_left _ _).trans hS)
  have hS2 : b1 ≤ S.mBase := (le_max_right _ _).trans ((le_max_left _ _).trans hS)
  have hS3 : b2 ≤ S.mBase := (le_max_left _ _).trans ((le_max_right _ _).trans hS)
  have hS4 : κ.mThr K α ≤ S.mBase := (le_max_right _ _).trans ((le_max_right _ _).trans hS)
  let p0 : ConstructionParams d := ⟨K, E, α, S, 1, 1⟩
  have hfill0 : FillIISpec κ p0 kit.fillComp := (hKit p0).2.2.2.1
  obtain ⟨h0g, h100g, hgS, hsum, hsumle, hadm⟩ := hb1 S hS2
  have hstand : κ.Standing p0 := ⟨hd, hcs, hRs, hgS, hsum, hsumle, hS4⟩
  obtain ⟨Rs, hRs'⟩ := hb2 p0 rfl rfl hS3
  refine ⟨Rs, fun m hms Lam hLam a b hReal σ ρ Dρ h Dh H hStage centers CB hSB hMY f ρbar hF uG V G
    huGt hVt huG hV Γ hΓ0 hΓ μ s hsrc => ?_⟩
  obtain ⟨hσ1, hσ2, hρCont, hρPos, hρW, hsk, hhW, hH⟩ := hStage
  have hR0 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hUd := PoincareForms.isOpenBoundedConvexDomain_cube (0 : Vec d) ((3 : ℝ) ^ m)
  have hUo : IsOpen (triadicCube d m) := hUd.isOpen
  have hUb : Bornology.IsBounded (triadicCube d m) := hUd.isBoundedDomain.isBounded
  have hne : (triadicCube d m).Nonempty := ⟨0, PoincareForms.center_mem_cube 0 hR0⟩
  obtain ⟨hu0, hR1, hl0, hlR, h8l, h100, hrsR, hdl, hu22, hlab, hSm, hθ⟩ :=
    hRs' m hms H hH (triadicCube d m)
  obtain ⟨hρTop, he, hρfloor, hcm, k0, M0, hk0, hbc⟩ :=
    stage_coefficients_qualitative hd hUo hUb hne hLam hReal hρPos hρCont hρW hhW hsk
  let R : ℝ := (3 : ℝ) ^ m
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
  have hu22' : 22 * uStar H (triadicCube d m) < l := by
    have := mul_le_mul_of_nonneg_right hRδ hu0
    linarith only [hu22, this]
  obtain ⟨hCH, hOff, hFloorB⟩ := constitutiveHyp_of_structureBounds p0 m hH hσ1 hσ2 hρPos hBmeas
    hSB' hk0 hcm hbc hρfloor h8l hu22'
  have hκ1 := κ.one_le_C
  have hM1 : 1 ≤ E.cDepth ^ (S.stage m + 1) := one_le_pow₀ (hκ1.trans hE)
  have hkM : κ.C ^ (S.stage m + 1) ≤ E.cDepth ^ (S.stage m + 1) :=
    pow_le_pow_left₀ (zero_le_one.trans hκ1) hE _
  obtain ⟨hgap, -⟩ := hadm (S.stage m) H hH
  have hAb := isBounded_active_fill (p := p0) hH hUb h0g h100g hgap
  let L : ℝ := R ^ (K.delta α / 2)
  have hL1 : 1 ≤ L := Real.one_le_rpow hR1 (by positivity)
  have hRd : 0 < R ^ (K.delta α) := Real.rpow_pos_of_pos hR0 _
  let r : ℝ := l / (2 * R ^ (K.delta α))
  have hr : 0 < r := by positivity
  have hrad : 8 * uStar H (triadicCube d m) < r := by
    have h1 : 16 * R ^ (K.delta α) * uStar H (triadicCube d m) < l := by
      linarith only [hu22, mul_nonneg hRd.le hu0]
    have h2 : uStar H (triadicCube d m) * (2 * R ^ (K.delta α)) * 8 < l := by linarith only [h1]
    change 8 * uStar H (triadicCube d m) < l / (2 * R ^ (K.delta α))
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
  have hFloorL : ∀ᵐ x ∂volume.restrict (triadicCube d m \ ⋃ o ∈ centers, eBall o rs),
      ∀ v : Vec d, vecEuclideanNorm v ≤ L * formMagnitude (symmPart (gaugedCoeff a ρ h x)) v := by
    filter_upwards [hFloorB] with x hx v
    rw [← hL']
    exact vecEuclideanNorm_le_of_floor hlam (by rw [hlamE]; exact hx v)
  have hrs0 : 0 < rs := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
    have h2 : 0 < R ^ (1 - K.tau α / 8) := Real.rpow_pos_of_pos hR0 _
    change 0 < 4 * Real.sqrt d * R ^ (1 - K.tau α / 8)
    positivity
  have hradc : ∀ β ∈ H, 3.6 * (cRad d * β.radius) ≤ rs / 30 := hlab
  -- the bound on `ϑ`
  have hθ4 := hSB.2.2.2
  have hYnn : 0 ≤ max CB 0 * (3 : ℝ) ^ (-(K.tau α * m / 5)) := by positivity
  have hϑ : R * (avgLpNorm (driftExponent d) (triadicCube d m)
      ((triadicCube d m \ ⋃ o ∈ centers, eBall o rs).indicator
        (fun x => fluxMagnitude (gaugedCoeff a ρ h x) (gaugedDrift a b ρ Dρ Dh x)))).toReal ≤
      max CB 0 * (3 : ℝ) ^ (-(K.tau α * m / 5)) := by
    refine theta_toReal_le hR0 hYnn ?_
    have hθ4' : ENNReal.ofReal ((3 : ℝ) ^ m) *
        avgLpNorm ((2 * d : ℕ) : ℝ≥0∞) (triadicCube d m)
          ((triadicCube d m \ ⋃ o ∈ centers, eBall o rs).indicator fun x =>
            Real.sqrt (vecDot (gaugedDrift a b ρ Dρ Dh x)
              (matVecMul (symmPart (gaugedCoeff a ρ h x))⁻¹ (gaugedDrift a b ρ Dρ Dh x)))) ≤
        ENNReal.ofReal (CB * (3 : ℝ) ^ (-(K.tau α * m / 5))) := by
      rw [hrsE]; exact hθ4
    refine hθ4'.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hMϑ : E.cDepth ^ (S.stage m + 1) * (R * (avgLpNorm (driftExponent d) (triadicCube d m)
      ((triadicCube d m \ ⋃ o ∈ centers, eBall o rs).indicator
        (fun x => fluxMagnitude (gaugedCoeff a ρ h x) (gaugedDrift a b ρ Dρ Dh x)))).toReal) ≤ cD :=
    (mul_le_mul_of_nonneg_left hϑ (by positivity)).trans hMY
  have hmain := hm₁ p0 rfl rfl hS1 (n := S.stage m) (H := H) 0 hR0 hH hAb h0g h100g hgap hfill0
    hstand hr hrad hM1 hL1 hkM hscale centers hrs0 hrsR hradc hk0 hbc hOff hFloorL
    (memDriftLpOn_of_components he) hF uG V G huGt hVt huG hV hΓ0 hΓ hsrc hMϑ
  intro U R' M c L' rs' Y Ve Sf
  have hVe0 : 0 ≤ Ve := Real.sqrt_nonneg _
  have hM0 : 0 ≤ M := by positivity
  refine hmain.trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hϑ (by positivity)) hVe0

end IsotropicDrift.Proofs.Dirichlet
