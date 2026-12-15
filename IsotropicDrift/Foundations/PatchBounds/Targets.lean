/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.PatchBounds.Assembly
import IsotropicDrift.Foundations.PatchBounds.DbarBound
import IsotropicDrift.Foundations.PatchBounds.AnnulusVolume
import IsotropicDrift.Foundations.PatchCore.ParamsBridge
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Foundations.PatchCore.Transfer
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The bounds of Lemma `l.patch`(a), separately and together

"Bounds", Section 11, over the outputs of `IsPatchOut`:
* `patch_dbar_bound`: `‖d_F - d̄_i‖_{L^{2d}(A_i ∖ K)} ≤ C R_i ‖1_{V_ext}∇d_F‖_{L^{2d}(A_i⁺)}`,
  with `|A_i ∖ K| > 0`;
* `patch_error_bound`: `‖𝓔F‖ ≤ C² n r^{δ₁} ‖F‖`, and the estimate of Section 11 with `C_d/2`;
* `patch_P_bound`: the sup bound of `P`, Section 11;
* `patch_a_bounds`: the last two conclusions of the statement of Lemma `l.patch`(a).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore

variable {d : ℕ}

/-- **The estimate of `d_F - d̄_i`** (Section 11), for the solution `d_F` and every other
hole `D_i` meeting `B_{1.4}`; `d̄_i` is the mean over `A_i ∖ K`, a set of positive measure. -/
theorem patch_dbar_bound (hd : 3 ≤ d) :
    ForParamsK (d := d) fun _ C p _ => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      let R := D.rootRadius
      ∀ F : PDE.Vec d → PDE.Vec d, VecMemLp (2 * d : ℕ) D.carrier F →
      ∀ (dF : PDE.Vec d → ℝ) (DdF : PDE.Vec d → PDE.Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
          (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF →
      ∀ D' ∈ holes p H, D' ≠ D → (D'.carrier ∩ eBall D.rootCenter (1.4 * R)).Nonempty →
        let A := clearA D'.rootCenter D'.rootRadius \ obstacleSet (holeBalls p H)
        0 < volume A ∧
        eLpNorm (fun x => dF x - ⨍ y in A, dF y) (2 * d : ℕ) (volume.restrict A) ≤
          ENNReal.ofReal (C * D'.rootRadius) *
            vecLpNorm (2 * d : ℕ) (clearAplus D'.rootCenter D'.rootRadius)
              (vecIndicator (Vext p H) DdF) := by
  refine patch_forParamsK fun κ => ?_
  obtain ⟨CO, hCO, hosc⟩ := patch_dbar_core hd κ
  obtain ⟨Cd, _, hdF⟩ := patch_dF_facts hd κ
  refine ⟨CO + 1, 0, by linarith only [hCO], _,
    ForHierarchyScales.and (patch_geometry hd) (ForHierarchyScales.and (patch_standing hd κ)
      (ForHierarchyScales.and hdF (patch_clearA_sdiff_volume_pos hd))), ?_⟩
  intro K α S E η Lam kit ⟨hGeo, hSt, hdF, hVol⟩ _ hKit n H hH D tr hD htr a ρ Dρ h Dh hp c R F
    hF dF DdF hsol D' hD' hne hmeet A
  have g := hGeo E η Lam n H hH D hD
  have hj : D' ∈ insert D (patchNeighbors ⟨K, E, α, S, η, Lam⟩ H D) :=
    mem_insert_of_mem _ ⟨hD', hne, hmeet⟩
  have hC1 : 1 ≤ CO + 1 := by linarith only [hCO]
  have hreg := (hdF E η Lam (CO + 1) hC1 n H hH D hD tr htr (hSt E η Lam) kit.ext hKit.2.1
    a ρ Dρ h Dh hp F hF dF DdF hsol).1
  refine ⟨hVol E η Lam n H hH D g D' hj, ?_⟩
  refine (hosc _ kit.ext hKit.2.1 (hSt E η Lam) n H D g dF DdF hreg D' hj).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact mul_le_mul_of_nonneg_right (by linarith only) (g.radius_pos D' (g.hole D' hj)).le

/-- **The estimates of `d_F` and `𝓔F`** (Section 11): `‖𝓔F‖ ≤ C² n r^{δ₁} ‖F‖`, and
the first estimate of `l.patch`(a) with `C_d / 2` in place of `C_d`, for the solution `d_F`
extended by zero off `B_{1.8}`. -/
theorem patch_error_bound (hd : 3 ≤ d)
    (hG : ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p →
        ∀ (y : PDE.Vec d) (R : ℝ),
        0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
          (u : PDE.H1Function (eBall y (2 * R))),
          (∀ ψ : PDE.H10Function (eBall y (2 * R)),
            ∫ x in eBall y (2 * R),
              PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x) = 0) →
          (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
            NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
            ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
              VecMemLp q (eBall y (2 * R)) F →
              VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
              vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
                ENNReal.ofReal κ.C *
                  (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                    avgLpNorm q (eBall y (2 * R)) (sourceSize a F))) ∧
          (∀ (n : ℕ) (Us Vs : Set (Label d)), IsIncreasingPairBalls p n Us Vs →
            NearIdentityOff p (eBall y (2 * R)) (ballsSet Us) a →
            VecMemLp (2 * d : ℕ) (eBall y (2 * R)) F →
            VecMemLp (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ∧
            vecAvgLpNorm (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2)) *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (ballsSet Us)ᶜ u.grad) +
                  avgLpNorm (2 * d : ℕ) (eBall y (2 * R)) (sourceSize a F)))) :
    ForParamsK (d := d) fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      let R := D.rootRadius
      ∀ (F : PDE.Vec d → PDE.Vec d) (v : PDE.Vec d → ℝ) (Dv ξ : PDE.Vec d → PDE.Vec d),
        PatchData D c F v Dv ξ →
      ∀ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out →
      ∀ (dF : PDE.Vec d → ℝ) (DdF : PDE.Vec d → PDE.Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
          (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF →
        (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.8 * R) → dF x = 0) →
        IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * R)) (2 * d : ℕ) dF DdF ∧
        vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
          ENNReal.ofReal (C ^ 2 * n * p.S.r n ^ (p.K.delta1 p.α)) *
            vecLpNorm (2 * d : ℕ) D.carrier F ∧
        ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF ⊤ volume +
            vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * R))
              (vecIndicator (Vext p H) DdF) +
            ENNReal.ofReal (p.E.cDepth ^ (n + 1))⁻¹ * vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
          ENNReal.ofReal (p.E.cDepth / 2 * p.S.r n ^ (2 * p.K.delta1 p.α)) *
            vecLpNorm (2 * d : ℕ) D.carrier F := by
  refine patch_forParamsK fun κ => ?_
  obtain ⟨C, T, hC, P, hP, h⟩ := patch_bounds_constants hd hG κ
  refine ⟨C, T, hC, P, hP, ?_⟩
  intro K α S E η Lam kit hPS hT hKit n H hH D tr hD htr a ρ Dρ h' Dh hp c R F v Dv ξ _ out hout
    dF DdF hsol hzero
  exact (h K α S E η Lam kit hPS hT hKit n H hH D tr hD htr a ρ Dρ h' Dh hp F v Dv ξ out
    hout).1 dF DdF hsol hzero

/-- **The sup bound of `P`** (Section 11). -/
theorem patch_P_bound (hd : 3 ≤ d)
    (hG : ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p →
        ∀ (y : PDE.Vec d) (R : ℝ),
        0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
          (u : PDE.H1Function (eBall y (2 * R))),
          (∀ ψ : PDE.H10Function (eBall y (2 * R)),
            ∫ x in eBall y (2 * R),
              PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x) = 0) →
          (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
            NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
            ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
              VecMemLp q (eBall y (2 * R)) F →
              VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
              vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
                ENNReal.ofReal κ.C *
                  (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                    avgLpNorm q (eBall y (2 * R)) (sourceSize a F))) ∧
          (∀ (n : ℕ) (Us Vs : Set (Label d)), IsIncreasingPairBalls p n Us Vs →
            NearIdentityOff p (eBall y (2 * R)) (ballsSet Us) a →
            VecMemLp (2 * d : ℕ) (eBall y (2 * R)) F →
            VecMemLp (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ∧
            vecAvgLpNorm (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2)) *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (ballsSet Us)ᶜ u.grad) +
                  avgLpNorm (2 * d : ℕ) (eBall y (2 * R)) (sourceSize a F)))) :
    ForParamsK (d := d) fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      let R := D.rootRadius
      ∀ (F : PDE.Vec d → PDE.Vec d) (v : PDE.Vec d → ℝ) (Dv ξ : PDE.Vec d → PDE.Vec d),
        PatchData D c F v Dv ξ →
      ∀ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out →
        ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * R) \
            (D.carrier ∩ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
          ENNReal.ofReal (matNorm (out.P x)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * R ^ (1 / 2 : ℝ)) *
              (ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) * vecLpNorm (2 * d : ℕ) D.carrier F +
                vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator
                  (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
                  (fun y => matTVec (c y) (Dv y) + ξ y))) := by
  refine patch_forParamsK fun κ => ?_
  obtain ⟨C, T, hC, P, hP, h⟩ := patch_bounds_constants hd hG κ
  refine ⟨C, T, hC, P, hP, ?_⟩
  intro K α S E η Lam kit hPS hT hKit n H hH D tr hD htr a ρ Dρ h' Dh hp c R F v Dv ξ _ out hout
  exact (h K α S E η Lam kit hPS hT hKit n H hH D tr hD htr a ρ Dρ h' Dh hp F v Dv ξ out
    hout).2

/-- **The last two conclusions of Lemma `l.patch`(a)** (Section 11), in the form of
the statement `patch_a`, with one constant for both: for every output of `IsPatchOut`
there is a solution `d_F` with `W^{1,2d}_loc` regularity satisfying the estimate of `d_F`,
`∇d_F` and `𝓔F`, and `P` satisfies the sup bound. -/
theorem patch_a_bounds (hd : 3 ≤ d)
    (hG : ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p →
        ∀ (y : PDE.Vec d) (R : ℝ),
        0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
          (u : PDE.H1Function (eBall y (2 * R))),
          (∀ ψ : PDE.H10Function (eBall y (2 * R)),
            ∫ x in eBall y (2 * R),
              PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x) = 0) →
          (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
            NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
            ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
              VecMemLp q (eBall y (2 * R)) F →
              VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
              vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
                ENNReal.ofReal κ.C *
                  (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                    avgLpNorm q (eBall y (2 * R)) (sourceSize a F))) ∧
          (∀ (n : ℕ) (Us Vs : Set (Label d)), IsIncreasingPairBalls p n Us Vs →
            NearIdentityOff p (eBall y (2 * R)) (ballsSet Us) a →
            VecMemLp (2 * d : ℕ) (eBall y (2 * R)) F →
            VecMemLp (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ∧
            vecAvgLpNorm (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2)) *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (ballsSet Us)ᶜ u.grad) +
                  avgLpNorm (2 * d : ℕ) (eBall y (2 * R)) (sourceSize a F)))) :
    ForParamsK (d := d) fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      let R := D.rootRadius
      ∀ (F : PDE.Vec d → PDE.Vec d) (v : PDE.Vec d → ℝ) (Dv ξ : PDE.Vec d → PDE.Vec d),
        PatchData D c F v Dv ξ →
      ∀ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out →
        ∃ (dF : PDE.Vec d → ℝ) (DdF : PDE.Vec d → PDE.Vec d),
          IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
            (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
          IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * R)) (2 * d : ℕ) dF DdF ∧
          ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF ⊤ volume +
              vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * R))
                (vecIndicator (Vext p H) DdF) +
              ENNReal.ofReal (p.E.cDepth ^ (n + 1))⁻¹ * vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
            ENNReal.ofReal (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
              vecLpNorm (2 * d : ℕ) D.carrier F ∧
            ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * R) \
                (D.carrier ∩ ballsSet
                  (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
              ENNReal.ofReal (matNorm (out.P x)) ≤
                ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * R ^ (1 / 2 : ℝ)) *
                  (ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) *
                      vecLpNorm (2 * d : ℕ) D.carrier F +
                    vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator
                      (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
                      (fun y => matTVec (c y) (Dv y) + ξ y))) := by
  refine patch_forParamsK fun κ => ?_
  obtain ⟨C, T, hC, P, hP, h⟩ := patch_bounds_constants hd hG κ
  refine ⟨C, T, hC, P, hP, ?_⟩
  intro K α S E η Lam kit hPS hT hKit n H hH D tr hD htr a ρ Dρ h' Dh hp c R F v Dv ξ _ out hout
  obtain ⟨herr, hpot⟩ := h K α S E η Lam kit hPS hT hKit n H hH D tr hD htr a ρ Dρ h' Dh hp
    F v Dv ξ out hout
  obtain ⟨dF, DdF, hsol, hzero⟩ := patch_exists_dF_zero_extension hout
  obtain ⟨hreg, _, hbound⟩ := herr dF DdF hsol hzero
  refine ⟨dF, DdF, hsol, hreg, hbound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _),
    hpot⟩
  have hr : 0 ≤ S.r n ^ (2 * K.delta1 α) := by
    refine Real.rpow_nonneg (le_of_lt ?_) _
    unfold ScaleParameters.r
    positivity
  have hcD : 0 ≤ E.cDepth := zero_le_one.trans E.one_le_cDepth
  exact mul_le_mul_of_nonneg_right (half_le_self hcD) hr

end IsotropicDrift.Foundations.PatchBounds
