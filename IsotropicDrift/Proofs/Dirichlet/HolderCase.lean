/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Dirichlet.Claims
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Foundations.ConstitutiveCore.StripBudget
import IsotropicDrift.Foundations.ConstitutiveCore.Core
import IsotropicDrift.Proofs.Dirichlet.Core
import IsotropicDrift.Proofs.Dirichlet.DriftApply
import IsotropicDrift.Proofs.Dirichlet.FinalAux
import IsotropicDrift.Proofs.Dirichlet.Assemble
import IsotropicDrift.Proofs.Dirichlet.Rate2
import IsotropicDrift.Proofs.Dirichlet.Combine
import IsotropicDrift.Proofs.Dirichlet.Total
import IsotropicDrift.Proofs.Dirichlet.Finite
import IsotropicDrift.Proofs.Dirichlet.CoreAux
import IsotropicDrift.Foundations.MainDeduction.Stage
import IsotropicDrift.Foundations.DirichletCore.DepthRate
import IsotropicDrift.Foundations.DirichletCore.StageCoefficients
import IsotropicDrift.Foundations.DirichletCore.StageSolvability
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Params.Exponents

/-!
# `t.dirichlet` for a Hölder source

The paper, Section 15 and Section 4. The
thresholds `m₀`, `R_D` and the multiplier `C(p, s)` for the conclusion `HolderClaim`: the
comparison core (`dirichlet_core`) and the drift estimate (`dirichlet_drift`) are combined, the
polynomial factors in `m` are absorbed into `3^{-γ m}` (`rate_total`), and the bound is
normalized.
-/


public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology
open IsotropicDrift.Construction IsotropicDrift.Foundations IsotropicDrift.Foundations.ConstitutiveCore
open IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Proofs.Dirichlet

variable {d : ℕ}

/-- `t.dirichlet` for a Hölder source: the thresholds and the multiplier. -/
theorem holder_claim (d : ℕ) (hd : 3 ≤ d) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (κ : KitConstants d) (kit : Kit d), (∀ p, KitSpec κ p kit) →
    ∀ (K : DimensionalConstants d) {α : ℝ}, 1 < α → K.cEff ≤ κ.cStar →
      κ.RStar ≤ K.rSep / (2 * cRad d * cAttach d) - 1 →
      90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep →
    ∀ E : ExtraConstants d,
      C₀ * max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) * κ.C ^ 2 ≤ E.cDepth →
    ∃ m₀ : ℕ, ∀ S : ScaleParameters K α, m₀ ≤ S.mBase → ∀ CB : ℝ, ∃ RD : ℝ,
    ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 → ∃ Cp : ℝ, 0 ≤ Cp ∧
    ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + K.c0 →
    ∀ (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d),
      InRealizationSpace Lam ⟨a, fun _ => b⟩ →
    ∀ m : ℕ, 1 ≤ m → RD ≤ (3 : ℝ) ^ m →
    ∀ (σ ρbar : ℝ) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
      (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d)
      (H : Set (Label d)),
      IsStageData S (S.stage m) σ ρ Dρ h Dh H → 1 / 2 ≤ ρbar → ρbar ≤ 2 →
      StructureBoundsAt S CB a b σ ρ Dρ h Dh H m →
    ∀ g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p),
      HolderClaim S CB a b σ ρbar ρ Dρ h Dh H m p s Cp g := by
  classical
  obtain ⟨Cd, cD, hCd, hcD, hDrift⟩ := dirichlet_drift d hd
  obtain ⟨C₀, hC₀, hCore⟩ := dirichlet_core d hd
  refine ⟨C₀, hC₀, ?_⟩
  intro κ kit hKit K α hα hcs hRs hsep E hE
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
  have hcd1 : 1 ≤ E.cDepth := hκ1.trans hCdep
  obtain ⟨m₁, hm₁⟩ := hCore κ kit hKit K hα hcs hRs hsep E hE
  obtain ⟨m₂, hm₂⟩ := hDrift κ kit hKit K hα hcs hRs hsep E hCdep
  obtain ⟨Bp, hBp0, hBp⟩ := depth_pow_le_polynomial (K := K) hα hcd1
  refine ⟨max m₁ m₂, fun S hS CB => ?_⟩
  obtain ⟨R₁, hR₁⟩ := hm₁ S ((le_max_left _ _).trans hS)
  obtain ⟨R₂, hR₂⟩ := hm₂ S ((le_max_right _ _).trans hS)
  have hτ := K.tau_pos hα
  have hCB0 : 0 < max CB 0 + 1 := by positivity
  have hCB1 : 0 < max CB 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨T1, hT1⟩ := exists_small_poly Bp (a := K.tau α / 5)
    (ε := cD / (E.cDepth * (max CB 0 + 1))) (by positivity) (by positivity)
  obtain ⟨T2, hT2⟩ := exists_small_poly 0 (a := K.tau α ^ 2 / 4) (ε := 1 / max CB 1)
    (by positivity) (by positivity)
  obtain ⟨R₃, hR₃⟩ := MainDeduction.stage_bounds S
  refine ⟨max (max (max R₁ R₂) R₃) (max ((3 : ℝ) ^ T1) ((3 : ℝ) ^ T2)),
    fun p s hp hs hs1 => ?_⟩
  obtain ⟨Cas, Cg, Ce, hCas, hCg, hCe, hCoreP⟩ := hR₁ hp
  obtain ⟨Cad, hCad, hTot⟩ := total_real d hd Cd Ce Cg Cas hCd hCe hCg hCas
  obtain ⟨Cθ, hCθ, hRate⟩ := rate_total (K := K) hd hα hp hs hs1 (2 * Cas) (2 * Cad) Cad (Cd ^ 2)
    (by positivity) (by positivity) hCad (by positivity) E.cDepth Bp CB (by linarith only [hcd1])
    hBp0
  refine ⟨Cθ, hCθ, ?_⟩
  intro Lam hLam hLam' a b hReal m hm1 hRD σ ρbar ρ Dρ h Dh H hStage hρ1 hρ2 hSBAt g
  unfold HolderClaim
  intro U c e lhs dg Solves f hfH hsrcImp
  have hR0 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hmR1 : R₁ ≤ (3 : ℝ) ^ m :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hRD
  have hmR2 : R₂ ≤ (3 : ℝ) ^ m :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hRD
  have hmR3 : R₃ ≤ (3 : ℝ) ^ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hRD
  have hmT1 : T1 ≤ m := by
    have : (3 : ℝ) ^ T1 ≤ 3 ^ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hRD
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp this
  have hmT2 : T2 ≤ m := by
    have : (3 : ℝ) ^ T2 ≤ 3 ^ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hRD
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp this
  have hStage0 := hStage
  obtain ⟨hσ1, hσ2, hρCont, hρPos, hρW, hsk, hhW, hH⟩ := hStage
  have hUd := PoincareForms.isOpenBoundedConvexDomain_cube (0 : Vec d) ((3 : ℝ) ^ m)
  have hne : U.Nonempty := ⟨0, PoincareForms.center_mem_cube 0 hR0⟩
  obtain ⟨hρTop, he, hρfloor, hcm, k0, M0, hk0, hbc⟩ :=
    stage_coefficients_qualitative hd hUd.isOpen hUd.isBoundedDomain.isBounded hne hLam hReal
      hρPos hρCont hρW hhW hsk
  have hfc : ContinuousOn f (closure U) := continuousOn_of_holderSeminorm_lt_top' hs hfH
  have hf2 : MemLp f 2 (volume.restrict U) := memLp_two_of_continuousOn_cube 0 hR0 hfc
  have hp2 : 2 ≤ ENNReal.ofReal p := by
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hp, hd3])
  obtain ⟨Sol1, Sol2⟩ := stage_dirichlet_uniquelySolvable hd S m hLam hReal hStage0 hp2 g hf2
  refine ⟨⟨Sol1, Sol2⟩, ?_⟩
  intro u w hug hueq hwg hweq
  have hFu : MemLp (fun x => ρ x * f x) 2 (volume.restrict U) := hρTop.fun_mul hf2
  have hFw : MemLp (fun x => ρbar * f x) 2 (volume.restrict U) := hf2.const_mul ρbar
  have hsrcB : ¬ f =ᵐ[volume.restrict U] 0 →
      StructureSourceBoundsAt S CB a b σ ρ Dρ h Dh H ρbar m := by
    intro hnz
    apply hsrcImp
    by_contra hall
    exact hnz ((ae_restrict_iff' hUd.isOpen.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx =>
        not_not.mp fun hne => hall ⟨x, subset_closure hx, hne⟩))
  obtain ⟨centers, hcard, hSBc, hzc⟩ : ∃ centers : Finset (Vec d),
      (centers.card : ℝ) ≤ max CB 0 * (m : ℝ) ^ 2 ∧
      StructureBounds S CB a b (S.stage m) σ ρ Dρ h Dh H m
        (⋃ x ∈ centers, eBall x (4 * Real.sqrt d * (3 : ℝ) ^ ((1 - K.tau α / 8) * m))) ∧
      (¬ f =ᵐ[volume.restrict U] 0 → centers = ∅) := by
    by_cases hz : f =ᵐ[volume.restrict U] 0
    · obtain ⟨centers, hcard, hSBc⟩ := hSBAt
      exact ⟨centers, hcard.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
        hSBc, fun hn => absurd hz hn⟩
    · refine ⟨∅, by simp; positivity, ?_, fun _ => rfl⟩
      have hemp : (⋃ x ∈ (∅ : Finset (Vec d)), eBall x (4 * Real.sqrt d *
          (3 : ℝ) ^ ((1 - K.tau α / 8) * m))) = ∅ := by simp
      rw [hemp]
      exact (hsrcB hz).1
  have hFu0 : ¬ (fun x => ρ x * f x) =ᵐ[volume.restrict U] 0 → centers = ∅ := fun hn =>
    hzc fun hz => hn (hz.mono fun x hx => by simp [hx])
  have hFw0 : ¬ (fun x => ρbar * f x) =ᵐ[volume.restrict U] 0 → centers = ∅ := fun hn =>
    hzc fun hz => hn (hz.mono fun x hx => by simp [hx])
  obtain ⟨G, uG, V, Γ, hΓ0, huGt, hVt, huGeq, hVeq, hΓu, hΓC, hGnC, hVe, hMain⟩ :=
    hCoreP m hmR1 hLam hReal hStage0 centers hSBc hFu hFw hFu0 hFw0 g u w hug hueq hwg hweq
  -- the drift term
  have hSm : S.m (S.stage m) ≤ m := by
    have h1 := (hR₃ m hmR3).1
    have h2 : (1 - K.tau α / 4) * (m : ℝ) ≤ m := by
      nlinarith only [hτ, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact_mod_cast h1.trans h2
  have hMpoly := hBp S (S.stage m) m hSm
  have hMY : E.cDepth ^ (S.stage m + 1) * (max CB 0 * (3 : ℝ) ^ (-(K.tau α * m / 5))) ≤ cD := by
    have hq := hT1 m hmT1
    have hexp : (3 : ℝ) ^ (-(K.tau α * m / 5)) = (3 : ℝ) ^ (-(K.tau α / 5 * m)) := by
      congr 1; ring
    rw [hexp]
    have hpos : 0 < E.cDepth := by linarith only [hcd1]
    calc E.cDepth ^ (S.stage m + 1) * (max CB 0 * (3 : ℝ) ^ (-(K.tau α / 5 * m)))
        ≤ (E.cDepth * (m : ℝ) ^ Bp) * (max CB 0 * (3 : ℝ) ^ (-(K.tau α / 5 * m))) :=
          mul_le_mul_of_nonneg_right hMpoly (by positivity)
      _ = E.cDepth * max CB 0 * ((m : ℝ) ^ Bp * (3 : ℝ) ^ (-(K.tau α / 5 * m))) := by ring
      _ ≤ E.cDepth * max CB 0 * (cD / (E.cDepth * (max CB 0 + 1))) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ cD := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith only [hcD, hpos, le_max_right CB 0]
  have hρb : MemLp (fun x => ρ x - ρbar) ⊤ (volume.restrict U) :=
    memLp_top_of_continuousOn_cube 0 hR0 ((hρCont.sub continuous_const).continuousOn)
  have hFmem : MemLp (fun x => (ρ x - ρbar) * f x) 2 (volume.restrict U) := hρb.fun_mul hf2
  have hρL2 : MemLp ρ 2 (volume.restrict U) :=
    memLp_two_of_continuousOn_cube 0 hR0 hρCont.continuousOn
  have hμ1 : max CB 1 * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4)) ≤ 1 := by
    have hq := hT2 m hmT2
    have hexp : (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4)) = (3 : ℝ) ^ (-(K.tau α ^ 2 / 4 * m)) := by
      congr 1; ring
    rw [hexp]
    rw [Real.rpow_zero, one_mul] at hq
    calc max CB 1 * (3 : ℝ) ^ (-(K.tau α ^ 2 / 4 * m)) ≤ max CB 1 * (1 / max CB 1) :=
          mul_le_mul_of_nonneg_left hq hCB1.le
      _ = 1 := by field_simp
  have hsrcD : ¬ f =ᵐ[volume.restrict U] 0 → centers = ∅ ∧
      0 < max CB 1 * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4)) ∧
      max CB 1 * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4)) ≤ 1 ∧ 0 < s ∧ s ≤ 1 ∧
      ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * negNorm U (fun x => ρ x - ρbar) ≤
        ENNReal.ofReal (max CB 1 * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4))) ∧
      MemLp (fun x => ρ x - ρbar) ⊤ (volume.restrict U) ∧
      Real.sqrt (∫ x in U, (ρ x - ρbar) ^ 2) ≤ 5 * Real.sqrt (volume.real U) ∧
      holderSeminorm (closure U) s f < ⊤ := by
    intro hnz
    obtain ⟨-, hneg, hrho⟩ := hsrcB hnz
    refine ⟨hzc hnz, by positivity, hμ1, hs, hs1, ?_, hρb, ?_, hfH⟩
    · refine hneg.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact sqrt_integral_sub_const_le 0 hR0 hρL2 (by rw [abs_of_pos (by linarith only [hρ1])]; exact hρ2) hrho
  have hDr := hR₂ m hmR2 hLam hReal hStage0 centers hSBc hMY hFmem uG V G huGt hVt huGeq hVeq hΓ0 hΓu hsrcD
  dsimp only at hDr
  -- the real bookkeeping
  have hτ1 : K.tau α ≤ 1 := K.tau_bounds.1.trans (by norm_num)
  have hR1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hpos : 0 < E.cDepth := by linarith only [hcd1]
  have hM1 : 1 ≤ E.cDepth ^ (S.stage m + 1) := one_le_pow₀ hcd1
  have hM0 : 0 ≤ E.cDepth ^ (S.stage m + 1) := pow_nonneg hpos.le _
  have hVV : 0 < ((3 : ℝ) ^ m) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hR0 _
  have hfn : Real.sqrt (∫ x in U, f x ^ 2) =
      ((3 : ℝ) ^ m) ^ ((d : ℝ) / 2) * (avgLpNorm 2 U f).toReal :=
    sqrt_integral_sq_eq_mul_avg 0 hR0 hf2
  have hFn : Real.sqrt (∫ x in U, (ρbar * f x) ^ 2) =
      ρbar * (((3 : ℝ) ^ m) ^ ((d : ℝ) / 2) * (avgLpNorm 2 U f).toReal) := by
    have h1 : (∫ x in U, (ρbar * f x) ^ 2) = ρbar ^ 2 * ∫ x in U, f x ^ 2 := by
      simp only [mul_pow]
      exact integral_const_mul _ _
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hρ1]), hfn]
  have hsqv : Real.sqrt (volume.real (triadicCube d m)) = ((3 : ℝ) ^ m) ^ ((d : ℝ) / 2) :=
    sqrt_volume_real_cube 0 hR0
  have hRate' := hRate m hm1 (E.cDepth ^ (S.stage m + 1)) (centers.card : ℝ) hM0 hMpoly
    (Nat.cast_nonneg _) hcard
  have hμ0 : 0 ≤ max CB 1 * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4)) :=
    mul_nonneg hCB1.le (Real.rpow_nonneg (by norm_num) _)
  have hfin : (eLpNorm (fun x => u.toFun x - w.toFun x) 2
      (volume.restrict (triadicCube d m))).toReal ≤
      ((3 : ℝ) ^ m) ^ ((d : ℝ) / 2) * (3 : ℝ) ^ m *
        (Cθ * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
        ((avgLpNorm (ENNReal.ofReal p) U (fun x => vecEuclideanNorm (g.grad x))).toReal +
          (3 : ℝ) ^ m * (avgLpNorm 2 U f).toReal +
          ((3 : ℝ) ^ m) ^ s * (3 : ℝ) ^ m * (holderSeminorm U s f).toReal) := by
    refine hTot hR1 hM1 hτ hτ1 (Nat.cast_nonneg _) ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hΓ0 ?_ (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ?_ ?_ ?_ ?_ (by linarith only [hρ1]) hρ2 rfl hFn hGnC hΓC hVe hMain
      hDr ?_ hRate'
    · exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _)
    · exact add_nonneg (mul_nonneg (by linarith only [Real.sqrt_nonneg (centers.card : ℝ)])
        (Real.rpow_nonneg hR0.le _)) (Real.rpow_nonneg hR0.le _)
    · exact mul_nonneg hμ0 (Real.rpow_nonneg hR0.le _)
    · exact Real.rpow_nonneg hμ0 _
    · exact Real.rpow_nonneg hR0.le _
    · by_cases hz : f =ᵐ[volume.restrict (triadicCube d m)] 0
      · exact Or.inl (by simp only [hz, ↓reduceIte])
      · refine Or.inr ?_
        simp only [hz, ↓reduceIte]
        rw [hsqv, hfn]
  -- the normalized form
  have hdg : dg ≠ ⊤ := avgLpNorm_grad_ne_top 0 hR0 g
  have hA2' : avgLpNorm 2 U f ≠ ⊤ := avgLpNorm_ne_top_of_memLp 0 hR0 hf2
  have hHs : holderSeminorm U s f ≠ ⊤ :=
    ((holderSeminorm_mono' subset_closure s f).trans_lt hfH).ne
  have hX : MemLp (fun x => u.toFun x - w.toFun x) 2 (volume.restrict U) :=
    u.memL2.sub w.memL2
  have hRs : (3 : ℝ) ^ ((1 + s) * (m : ℝ)) = ((3 : ℝ) ^ m) ^ s * (3 : ℝ) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hθ : 0 ≤ Cθ * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m)) :=
    mul_nonneg hCθ (Real.rpow_nonneg (by norm_num) _)
  have hRs0 : (0 : ℝ) ≤ (3 : ℝ) ^ ((1 + s) * (m : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hnorm := normalize_estimate 0 hR0 hX hdg hA2' hHs hRs0 hθ (by rw [hRs]; exact hfin)
  exact hnorm

end IsotropicDrift.Proofs.Dirichlet
