/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.KitSpec
import IsotropicDrift.Foundations.PatchBounds.ErrorCore
import IsotropicDrift.Foundations.PatchBounds.PotentialCore
import IsotropicDrift.Foundations.PatchCore.Enlargements
import IsotropicDrift.Foundations.PatchCore.GradientBounds
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Foundations.PatchCore.Transfer
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# The two bounds of the compact correction for an arbitrary floor constant

"Bounds", Section 11, with the floor `(2 C₀)⁻¹ r^{-δ₁}` on `D` kept as a parameter
`C₀ ≥ 1` and one constant `A = A(d)` chosen from the kit constants and those of `t.gradient`
(an explicit hypothesis, the statement `t_gradient`) before all other data. The statements of
Lemma `l.patch`(a) under the quantifier prefix are derived from this one.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore

variable {d : ℕ}

private theorem patch_ofReal_mul_le {a b c : ℝ} (ha : 0 ≤ a) (h : a * b ≤ c) (X : ℝ≥0∞) :
    ENNReal.ofReal a * (ENNReal.ofReal b * X) ≤ ENNReal.ofReal c * X := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul ha]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

/-- The real arithmetic of the bound on `P`: the four terms collected against
`r^{2δ₁} ‖F‖ + Z`. -/
private theorem patch_potential_arith {A B g r1 r2 F Z E k C0 : ℝ≥0∞} {M : ℝ≥0∞}
    (hA : A ≤ g * (r1 * F)) (hr12 : r1 ≤ r2) (hr2 : 1 ≤ r2) (hC0 : 1 ≤ C0)
    (hE : E ≤ k * (r1 * F)) (hF : B = F)
    (hM : 2 * g + 1 + k ≤ M) (hM1 : 1 ≤ M) :
    2 * (C0 * A) + B + Z + C0 * E ≤ C0 * M * (r2 * F + Z) := by
  have hFr : F ≤ r2 * F := le_mul_of_one_le_left' hr2
  have h1 : 2 * (C0 * A) ≤ C0 * (2 * g) * (r2 * F) := by
    calc 2 * (C0 * A) ≤ 2 * (C0 * (g * (r2 * F))) := by
          gcongr
          exact hA.trans (by gcongr)
      _ = _ := by ring
  have h2 : B ≤ C0 * 1 * (r2 * F) := by
    rw [hF, mul_one]
    exact hFr.trans (le_mul_of_one_le_left' hC0)
  have h3 : C0 * E ≤ C0 * k * (r2 * F) := by
    rw [mul_assoc]
    gcongr
    exact hE.trans (by gcongr)
  have h4 : Z ≤ C0 * M * Z := le_mul_of_one_le_left' (one_le_mul hC0 hM1)
  calc 2 * (C0 * A) + B + Z + C0 * E
      = (2 * (C0 * A) + B + C0 * E) + Z := by ring
    _ ≤ (C0 * (2 * g) * (r2 * F) + C0 * 1 * (r2 * F) + C0 * k * (r2 * F)) + C0 * M * Z :=
        add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = C0 * (2 * g + 1 + k) * (r2 * F) + C0 * M * Z := by ring
    _ ≤ C0 * M * (r2 * F) + C0 * M * Z := by gcongr
    _ = C0 * M * (r2 * F + Z) := by ring

/-- **The bounds of Lemma `l.patch`(a)** (Section 11) for the floor constant `C₀`.
With `m = (n + 10)²`:
* `R^{-1/2} ‖d_F‖_∞ + ‖1_{V_ext} ∇d_F‖ ≤ A C₀ r^{δ₁} ‖F‖`,
* `‖𝓔F‖ ≤ A C₀ n r^{δ₁} ‖F‖`,
* `|P| ≤ C₀ 2^{A m} R^{1/2} (r^{2δ₁} ‖F‖ + ‖1_{ℝ^d ∖ V}(cᵗ∇v + ξ)‖)` off `D ∩ U'`.
The hypothesis `hG` is the statement `t_gradient` (Section 8), verbatim. -/
theorem patch_bounds_core (hd : 3 ≤ d)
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
                  avgLpNorm (2 * d : ℕ) (eBall y (2 * R)) (sourceSize a F))))
    (κ : KitConstants d) :
    ∃ A : ℝ, 1 ≤ A ∧ ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam C₀ : ℝ), 1 ≤ C₀ →
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      ∀ kit : Kit d, KitSpec κ p kit →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C₀ n H tr D a ρ Dρ h Dh →
      ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d) (out : PatchOut d),
        IsPatchOut p kit n H tr D (gaugedCoeff a ρ h) F v Dv ξ out →
      ∀ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF →
        IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) dF DdF ∧
        ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) *
              eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) +
            vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
              (vecIndicator (Vext p H) DdF) ≤
          ENNReal.ofReal (A * C₀ * S.r n ^ (K.delta1 α)) *
            vecLpNorm (2 * d : ℕ) D.carrier F ∧
        vecLpNorm (2 * d : ℕ) univ out.E ≤
          ENNReal.ofReal (A * C₀ * n * S.r n ^ (K.delta1 α)) *
            vecLpNorm (2 * d : ℕ) D.carrier F ∧
        ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
              (D.carrier ∩ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
            ENNReal.ofReal (matNorm (out.P x)) ≤
              ENNReal.ofReal (C₀ * (2 : ℝ) ^ (A * ((n : ℝ) + 10) ^ 2) *
                  D.rootRadius ^ (1 / 2 : ℝ)) *
                (ENNReal.ofReal (S.r n ^ (2 * K.delta1 α)) * vecLpNorm (2 * d : ℕ) D.carrier F +
                  vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator
                    (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
                    (fun y => matTVec (gaugedCoeff a ρ h y) (Dv y) + ξ y))) := by
  obtain ⟨Cd, hCd, hdF⟩ := patch_dF_facts hd κ
  obtain ⟨κt, C₁, hC₁, hgrad⟩ := patch_gradient_estimates hd hG
  obtain ⟨CE, hCE, herr⟩ := patch_error_core hd κ
  obtain ⟨CP, hCP, hpot⟩ := patch_P_core hd κ
  have hκt : 0 < κt.C := zero_lt_one.trans_le κt.one_le_C
  have hκ0 : 0 < κ.C := zero_lt_one.trans_le κ.one_le_C
  -- the constants
  let G : ℝ := κt.C * C₁
  have hGpos : 0 < G := mul_pos hκt hC₁
  let M : ℝ := 2 * C₁ + 1 + CP * G
  have hM1 : 1 ≤ M := by
    have h1 := mul_nonneg hCP.le hGpos.le
    dsimp only [M]
    linarith only [h1, hC₁]
  let A : ℝ := Cd + G + 28 * Cd + CE * G + κ.C + κt.C + 1 + 2 * M + 1
  have hA1 : 1 ≤ A := by
    have h1 := mul_nonneg hCE.le hGpos.le
    dsimp only [A]
    linarith only [h1, hCd, hGpos, hκ0, hκt, hM1]
  refine ⟨A, hA1, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (patch_standing hd κ)
    (ForHierarchyScales.and (patch_standing hd κt)
    (ForHierarchyScales.and hdF (ForHierarchyScales.and hgrad
    (ForHierarchyScales.and (patch_geometry hd) (patch_enlargement_pairs hd))))))
  intro K α S ⟨hSt, hStt, hdF, hgrad, hGeo, hPairs⟩ E η Lam C₀ hC₀ p kit hKit n H hH D hD tr
    htr a ρ Dρ h Dh hp F v Dv ξ out hout dF DdF hsol
  have g : PatchGeometry p n H D := hGeo E η Lam n H hH D hD
  have hκs : κ.Standing p := hSt E η Lam
  have hκts : κt.Standing p := hStt E η Lam
  obtain ⟨_, hpair, hUV, hVU, hU'⟩ := hPairs E η Lam n H hH D hD tr htr
  have hF : VecMemLp (2 * d : ℕ) D.carrier F := hout.1.1
  have hR := g.radius_pos D hD
  have hrpos : 0 < S.r n := lt_of_lt_of_le one_pos (hierarchy_radius_one_le S n)
  have hr1 : 1 ≤ S.r n := hierarchy_radius_one_le S n
  have hδ : 0 ≤ K.delta1 α := by
    have hτ := hierarchy_tau_pos (K := K) S.one_lt_alpha
    unfold DimensionalConstants.delta1
    positivity
  obtain ⟨hreg, hsup⟩ := hdF E η Lam C₀ hC₀ n H hH D hD tr htr hκs kit.ext hKit.2.1 a ρ Dρ h Dh
    hp F hF dF DdF hsol
  -- the gradient estimates
  obtain ⟨u, hu, hug⟩ := patch_h10_of_dirichlet_solution hsol
  have hsolu := patch_isDirichletSolution_congr hsol hu.symm hug.symm
  obtain ⟨hg1, hg2⟩ := hgrad E η Lam C₀ hC₀ n H hH D hD tr htr hκts a ρ Dρ h Dh hp F hF u hsolu
  have hWB : eBall D.rootCenter (1.65 * D.rootRadius) ⊆
      eBall D.rootCenter (1.8 * D.rootRadius) := patch_ball_sub_equation g
  have hindae : ∀ T : Set (Vec d),
      vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) (vecIndicator T u.grad) =
        vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
          (vecIndicator T DdF) := by
    intro T
    classical
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWB hug] with x hx
    by_cases h : x ∈ T
    · simp only [vecIndicator, ite_eq_left h, hx]
    · simp only [vecIndicator, ite_eq_right h]
  rw [hindae] at hg1 hg2
  let r1 : ℝ := S.r n ^ (K.delta1 α)
  let FN := vecLpNorm (2 * d : ℕ) D.carrier F
  have hr1pos : 0 < r1 := Real.rpow_pos_of_pos hrpos _
  have hr11 : 1 ≤ r1 := Real.one_le_rpow hr1 hδ
  have hhalf : S.r n ^ (K.delta1 α / 2) ≤ r1 :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδ])
  have hsqrt : Real.sqrt C₀ ≤ C₀ := by
    rw [Real.sqrt_le_left (by linarith only [hC₀])]
    exact le_self_pow₀ hC₀ (by norm_num)
  have hC₀0 : 0 ≤ C₀ := zero_le_one.trans hC₀
  have hsqr : Real.sqrt C₀ * S.r n ^ (K.delta1 α / 2) ≤ C₀ * r1 :=
    mul_le_mul hsqrt hhalf (Real.rpow_nonneg hrpos.le _) hC₀0
  have hgr1 : vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
        (vecIndicator (Vext p H) DdF) ≤ ENNReal.ofReal (G * C₀ * r1) * FN := by
    refine hg1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    calc κt.C * C₁ * Real.sqrt C₀ * S.r n ^ (K.delta1 α / 2)
        = G * (Real.sqrt C₀ * S.r n ^ (K.delta1 α / 2)) := by simp only [G]; ring
      _ ≤ G * (C₀ * r1) := mul_le_mul_of_nonneg_left hsqr hGpos.le
      _ = _ := by ring
  have hsup' : ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) *
        eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) ≤
      ENNReal.ofReal (Cd * C₀ * r1) * FN := hsup
  refine ⟨hreg, ?_, ?_, ?_⟩
  · refine (add_le_add hsup' hgr1).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h1 : Cd + G ≤ A := by
      have h := mul_nonneg hCE.le hGpos.le
      dsimp only [A]
      linarith only [h, hCd, hκ0, hκt, hM1]
    calc Cd * C₀ * r1 + G * C₀ * r1 = (Cd + G) * (C₀ * r1) := by ring
      _ ≤ A * (C₀ * r1) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hC₀0 hr1pos.le)
      _ = A * C₀ * r1 := by ring
  · have he := herr p kit hKit hκs n H D g C₀ tr a ρ Dρ h Dh hp ((hUV.trans hVU).trans hU')
      F v Dv ξ out hout dF DdF hsol hreg
    have hn : (1 : ℝ) ≤ n := by
      have := g.stage
      exact_mod_cast (show 1 ≤ n by omega)
    refine he.trans ((add_le_add
      (mul_le_mul_right hsup' _) (mul_le_mul_right hgr1 _)).trans ?_)
    have h1 := patch_ofReal_mul_le (a := 28) (b := Cd * C₀ * r1)
      (c := 28 * Cd * C₀ * n * r1) (by norm_num) (by
        have h := mul_le_mul_of_nonneg_left hn
          (show 0 ≤ 28 * Cd * C₀ * r1 by positivity)
        linarith only [h]) FN
    have h2 := patch_ofReal_mul_le (a := CE * n) (b := G * C₀ * r1)
      (c := CE * G * C₀ * n * r1) (mul_nonneg hCE.le (Nat.cast_nonneg n))
      (le_of_eq (by ring)) FN
    refine (add_le_add h1 h2).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h3 : 28 * Cd + CE * G ≤ A := by
      dsimp only [A]
      linarith only [hCd, hGpos, hκ0, hκt, hM1]
    calc 28 * Cd * C₀ * n * r1 + CE * G * C₀ * n * r1
        = (28 * Cd + CE * G) * (C₀ * n * r1) := by ring
      _ ≤ A * (C₀ * n * r1) := mul_le_mul_of_nonneg_right h3
          (mul_nonneg (mul_nonneg hC₀0 (Nat.cast_nonneg n)) hr1pos.le)
      _ = A * C₀ * n * r1 := by ring
  · have he := hpot p kit hKit hκs n H D g C₀ tr a ρ Dρ h Dh hp hpair hUV hVU hU'
      F v Dv ξ out hout dF DdF hsol hreg
    filter_upwards [he] with x hx hxm
    refine (hx hxm).trans ?_
    let m : ℝ := ((n : ℝ) + 10) ^ 2
    have hm1 : 1 ≤ m := by
      have h : (1 : ℝ) ≤ (n : ℝ) + 10 := by
        linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact one_le_pow₀ h
    let r2 : ℝ := S.r n ^ (2 * K.delta1 α)
    have hr21 : 1 ≤ r2 := Real.one_le_rpow hr1 (by linarith only [hδ])
    have hr12 : r1 ≤ r2 := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδ])
    let gm : ℝ := (2 : ℝ) ^ (κt.C * m)
    have hgm1 : 1 ≤ gm := Real.one_le_rpow (by norm_num) (mul_nonneg hκt.le (by positivity))
    let Mm : ℝ := M * ((2 : ℝ) ^ ((κt.C + 1) * m))
    have h2n : (n : ℝ) ≤ (2 : ℝ) ^ m := by
      have h1 : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
      have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast h1
      refine h2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h : (n : ℝ) + 10 ≤ ((n : ℝ) + 10) ^ 2 :=
        le_self_pow₀ (by linarith only [hn0]) (by norm_num)
      dsimp only [m]
      linarith only [h]
    -- the gradient term off `V`
    have hAg : vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
          (vecIndicator (ballsSet (dilatedBalls p n H
            ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ DdF) ≤
        ENNReal.ofReal (gm * C₁) * (ENNReal.ofReal r1 * (ENNReal.ofReal C₀ * FN)) := by
      refine hg2.trans ?_
      rw [← mul_assoc (ENNReal.ofReal r1), ← mul_assoc,
        ← ENNReal.ofReal_mul hr1pos.le, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h := mul_le_mul_of_nonneg_left hsqr
        (show 0 ≤ gm * C₁ by positivity)
      calc (2 : ℝ) ^ (κt.C * ((n : ℝ) + 10) ^ 2) * C₁ * Real.sqrt C₀ *
              S.r n ^ (K.delta1 α / 2)
          = gm * C₁ * (Real.sqrt C₀ * S.r n ^ (K.delta1 α / 2)) := by
            simp only [gm, m]; ring
        _ ≤ gm * C₁ * (C₀ * r1) := h
        _ = _ := by ring
    have hEg : ENNReal.ofReal (CP * n) *
          vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
            (vecIndicator (Vext p H) DdF) ≤
        ENNReal.ofReal C₀ * (ENNReal.ofReal (CP * G * (2 : ℝ) ^ m) *
          (ENNReal.ofReal r1 * FN)) := by
      refine (mul_le_mul_right hgr1 _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← mul_assoc (ENNReal.ofReal (CP * G * (2 : ℝ) ^ m)),
        ← ENNReal.ofReal_mul (by positivity), ← mul_assoc (ENNReal.ofReal C₀),
        ← ENNReal.ofReal_mul hC₀0]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h := mul_le_mul_of_nonneg_left h2n
        (show 0 ≤ CP * G * C₀ * r1 by positivity)
      calc CP * n * (G * C₀ * r1) = CP * G * C₀ * r1 * n := by ring
        _ ≤ CP * G * C₀ * r1 * (2 : ℝ) ^ m := h
        _ = _ := by ring
    have hMm : 2 * (gm * C₁) + 1 + CP * G * (2 : ℝ) ^ m ≤ Mm := by
      have hsplit : (2 : ℝ) ^ ((κt.C + 1) * m) = gm * (2 : ℝ) ^ m := by
        rw [← Real.rpow_add two_pos]
        congr 1
        ring
      have h2m : 1 ≤ (2 : ℝ) ^ m := Real.one_le_rpow (by norm_num) (zero_le_one.trans hm1)
      have h1 : gm ≤ gm * (2 : ℝ) ^ m := le_mul_of_one_le_right (zero_le_one.trans hgm1) h2m
      have h2 : (2 : ℝ) ^ m ≤ gm * (2 : ℝ) ^ m :=
        le_mul_of_one_le_left (zero_le_one.trans h2m) hgm1
      have h3 : 1 ≤ gm * (2 : ℝ) ^ m := h2m.trans h2
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C₁ by positivity)
      have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ CP * G by positivity)
      change _ ≤ M * (2 : ℝ) ^ ((κt.C + 1) * m)
      rw [hsplit]
      dsimp only [M]
      linarith only [h3, h4, h5]
    have hMm1 : 1 ≤ Mm :=
      one_le_mul_of_one_le_of_one_le hM1
        (Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith only [hκt]) (by positivity)))
    -- collect
    have hbr : 2 * vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
              (vecIndicator (ballsSet (dilatedBalls p n H
                ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ DdF) + FN +
          vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator
            (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
            (fun y => matTVec (gaugedCoeff a ρ h y) (Dv y) + ξ y)) +
          ENNReal.ofReal (CP * n) *
            vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
              (vecIndicator (Vext p H) DdF) ≤
        ENNReal.ofReal C₀ * ENNReal.ofReal Mm *
          (ENNReal.ofReal r2 * FN +
            vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator
              (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
              (fun y => matTVec (gaugedCoeff a ρ h y) (Dv y) + ξ y))) := by
      have hAg' : vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
            (vecIndicator (ballsSet (dilatedBalls p n H
              ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ DdF) ≤
          ENNReal.ofReal C₀ *
            (ENNReal.ofReal (gm * C₁) * (ENNReal.ofReal r1 * FN)) :=
        hAg.trans (le_of_eq (by ring))
      refine le_trans (add_le_add (add_le_add (add_le_add (mul_le_mul_right hAg' _) le_rfl)
        le_rfl) hEg) ?_
      refine patch_potential_arith (g := ENNReal.ofReal (gm * C₁)) (r1 := ENNReal.ofReal r1)
        (k := ENNReal.ofReal (CP * G * (2 : ℝ) ^ m)) le_rfl (ENNReal.ofReal_le_ofReal hr12)
        (ENNReal.one_le_ofReal.mpr hr21) (ENNReal.one_le_ofReal.mpr hC₀) le_rfl rfl ?_
        (ENNReal.one_le_ofReal.mpr hMm1)
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) zero_le_one,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hMm
    refine (mul_le_mul_right hbr _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀0, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    -- the constants
    have h165 : (1.65 * D.rootRadius) ^ (1 / 2 : ℝ) ≤ 2 * D.rootRadius ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hR.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR.le _)
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
      norm_num
    have h2M : 2 * M ≤ (2 : ℝ) ^ (2 * M * m) := by
      have h1 : 2 * M ≤ (2 : ℝ) ^ (⌈2 * M⌉₊ - 1 : ℝ) := by
        have hc : 1 ≤ ⌈2 * M⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith only [hM1])
        have h2 : ⌈2 * M⌉₊ ≤ 2 ^ (⌈2 * M⌉₊ - 1) := by
          have := Nat.lt_two_pow_self (n := ⌈2 * M⌉₊ - 1)
          omega
        have h3 : (⌈2 * M⌉₊ : ℝ) - 1 = ((⌈2 * M⌉₊ - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hc, Nat.cast_one]
        rw [h3, Real.rpow_natCast]
        exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have h4 := Nat.ceil_lt_add_one (show 0 ≤ 2 * M by linarith only [hM1])
      have h5 := le_mul_of_one_le_right (show 0 ≤ 2 * M by linarith only [hM1]) hm1
      linarith only [h4, h5]
    have hpow : (2 : ℝ) ^ (κ.C * m) * (2 * M * (2 : ℝ) ^ ((κt.C + 1) * m)) ≤
        (2 : ℝ) ^ (A * m) := by
      calc (2 : ℝ) ^ (κ.C * m) * (2 * M * (2 : ℝ) ^ ((κt.C + 1) * m))
          ≤ (2 : ℝ) ^ (κ.C * m) *
              ((2 : ℝ) ^ (2 * M * m) * (2 : ℝ) ^ ((κt.C + 1) * m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2M (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ ((κ.C + 2 * M + κt.C + 1) * m) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1
            ring
        _ ≤ (2 : ℝ) ^ (A * m) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hm1))
            have h := mul_nonneg hCE.le hGpos.le
            dsimp only [A]
            linarith only [h, hCd, hGpos]
    change (2 : ℝ) ^ (κ.C * m) * (1.65 * D.rootRadius) ^ (1 / 2 : ℝ) * (C₀ * Mm) ≤
      C₀ * (2 : ℝ) ^ (A * m) * D.rootRadius ^ (1 / 2 : ℝ)
    have hRh : 0 ≤ D.rootRadius ^ (1 / 2 : ℝ) := Real.rpow_nonneg hR.le _
    calc (2 : ℝ) ^ (κ.C * m) * (1.65 * D.rootRadius) ^ (1 / 2 : ℝ) * (C₀ * Mm)
        ≤ (2 : ℝ) ^ (κ.C * m) * (2 * D.rootRadius ^ (1 / 2 : ℝ)) * (C₀ * Mm) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h165 (by positivity))
            (mul_nonneg hC₀0 (zero_le_one.trans hMm1))
      _ = C₀ * ((2 : ℝ) ^ (κ.C * m) * (2 * M * (2 : ℝ) ^ ((κt.C + 1) * m))) *
            D.rootRadius ^ (1 / 2 : ℝ) := by simp only [Mm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC₀0) hRh

end IsotropicDrift.Foundations.PatchBounds
