/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.PatchBounds.Core
import IsotropicDrift.Foundations.PatchBounds.Unpack
import IsotropicDrift.Foundations.PatchBounds.Current
import IsotropicDrift.Foundations.PatchCore.ParamsBridge
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The constants of the two bounds

The choice of `C(d)` and of the threshold for `C_d` (Section 11) under which
`patch_bounds_core` takes the form of the statement of Lemma `l.patch`(a). The statement
`t_gradient` (Section 8) is an explicit hypothesis.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore

variable {d : ℕ}

/-- The zero extension off `B_{1.8}` of the solution inside `IsPatchOut` is a solution of the
equation for `d_F`. -/
theorem patch_exists_dF_zero_extension {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
    {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F : Vec d → Vec d}
    {v : Vec d → ℝ} {Dv ξ : Vec d → Vec d} {out : PatchOut d}
    (hout : IsPatchOut p kit n H tr D c F v Dv ξ out) :
    ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius)) (fun x => (c x).transpose)
        (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
      ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.8 * D.rootRadius) → dF x = 0 := by
  obtain ⟨_, dF, DdF, _, _, hsol, _⟩ := patch_out_unpack hout
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  have hB : MeasurableSet B := (eBall_isOpen _ _).measurableSet
  have he : dF =ᵐ[volume.restrict B] B.indicator dF :=
    (ae_restrict_iff' hB).mpr (ae_of_all _ fun x hx => (indicator_of_mem hx dF).symm)
  exact ⟨B.indicator dF, DdF, patch_isDirichletSolution_congr hsol he ae_eq_rfl,
    ae_of_all _ fun x hx => indicator_of_notMem hx dF⟩

/-- The choice of `C(d)` and of the threshold for `C_d`, and both bounds. -/
theorem patch_bounds_constants (hd : 3 ≤ d)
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
    ∃ (C T : ℝ), 1 ≤ C ∧
      ∃ P : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop,
        ForHierarchyScales d P ∧
        ∀ (K : DimensionalConstants d) (α : ℝ) (S : ScaleParameters K α) (E : ExtraConstants d)
          (η Lam : ℝ) (kit : Kit d), P K α S → T ≤ E.cDepth →
          KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
          let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
          ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
          ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
          ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
            (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
            PatchHyp p C n H tr D a ρ Dρ h Dh →
          let c := gaugedCoeff a ρ h
          let R := D.rootRadius
          ∀ (F : PDE.Vec d → PDE.Vec d) (v : PDE.Vec d → ℝ) (Dv ξ : PDE.Vec d → PDE.Vec d)
            (out : PatchOut d), IsPatchOut p kit n H tr D c F v Dv ξ out →
            (∀ (dF : PDE.Vec d → ℝ) (DdF : PDE.Vec d → PDE.Vec d),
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
                  ENNReal.ofReal (p.E.cDepth ^ (n + 1))⁻¹ *
                    vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
                ENNReal.ofReal (p.E.cDepth / 2 * p.S.r n ^ (2 * p.K.delta1 p.α)) *
                  vecLpNorm (2 * d : ℕ) D.carrier F) ∧
            ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * R) \
                (D.carrier ∩
                  ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
              ENNReal.ofReal (matNorm (out.P x)) ≤
                ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * R ^ (1 / 2 : ℝ)) *
                  (ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) *
                      vecLpNorm (2 * d : ℕ) D.carrier F +
                    vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator
                      (ballsSet (dilatedBalls p n H
                        ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
                      (fun y => matTVec (c y) (Dv y) + ξ y))) := by
  obtain ⟨A, hA, hcore⟩ := patch_bounds_core hd hG κ
  let N : ℕ := ⌈2 * A + 2⌉₊
  let C : ℝ := N
  have hCA : 2 * A + 2 ≤ C := Nat.le_ceil _
  have hC1 : 1 ≤ C := by linarith only [hCA, hA]
  refine ⟨C, 4 * A * C + 2, hC1, _, ForHierarchyScales.and hcore (patch_geometry hd), ?_⟩
  intro K α S E η Lam kit hP hT hKit p n H hH D tr hD htr a ρ Dρ h Dh hp c R F v Dv ξ out hout
  have g : PatchGeometry p n H D := hP.2 E η Lam n H hH D hD
  have hR : 0 < D.rootRadius := g.radius_pos D hD
  have hrpos : 0 < S.r n := lt_of_lt_of_le one_pos (hierarchy_radius_one_le S n)
  have hr1 : 1 ≤ S.r n := hierarchy_radius_one_le S n
  have hδ : 0 ≤ K.delta1 α := by
    have hτ := hierarchy_tau_pos (K := K) S.one_lt_alpha
    unfold DimensionalConstants.delta1
    positivity
  have hr12 : S.r n ^ (K.delta1 α) ≤ S.r n ^ (2 * K.delta1 α) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδ])
  have hr1pos : 0 < S.r n ^ (K.delta1 α) := Real.rpow_pos_of_pos hrpos _
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hcore' := fun dF DdF hsol => hP.1 E η Lam C hC1 kit hKit n H hH D hD tr htr a ρ Dρ h Dh
    hp F v Dv ξ out hout dF DdF hsol
  refine ⟨fun dF DdF hsol hzero => ?_, ?_⟩
  · obtain ⟨hreg, h1, h2, _⟩ := hcore' dF DdF hsol
    have hAC : A * C ≤ C ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hCA, hA]) hC0
    refine ⟨hreg, h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _), ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC (Nat.cast_nonneg n))
        hr1pos.le
    let B := eBall D.rootCenter (1.8 * D.rootRadius)
    have hB : MeasurableSet B := (eBall_isOpen _ _).measurableSet
    have hsup : eLpNorm dF ⊤ volume = eLpNorm dF ⊤ (volume.restrict B) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hB]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hzero] with x hx
      by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB]
      · rw [indicator_of_notMem hxB, hx hxB]
    have hcD2 : 2 ≤ E.cDepth := by
      have h := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hA0) hC0
      linarith only [hT, h]
    have hcD : 0 < E.cDepth ^ (n + 1) := pow_pos (by linarith only [hcD2]) _
    have hncD : (n : ℝ) ≤ E.cDepth ^ (n + 1) := by
      have h1 : n ≤ 2 ^ (n + 1) :=
        (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
      exact (show (n : ℝ) ≤ 2 ^ (n + 1) by exact_mod_cast h1).trans
        (pow_le_pow_left₀ (by norm_num) hcD2 _)
    have h3 : ENNReal.ofReal (E.cDepth ^ (n + 1))⁻¹ *
          vecLpNorm (2 * d : ℕ) univ out.E ≤
        ENNReal.ofReal (A * C * S.r n ^ (K.delta1 α)) *
          vecLpNorm (2 * d : ℕ) D.carrier F := by
      refine (mul_le_mul_right h2 _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcD.le)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [inv_mul_le_iff₀ hcD]
      have h := mul_le_mul_of_nonneg_right hncD
        (show 0 ≤ A * C * S.r n ^ (K.delta1 α) from
          mul_nonneg (mul_nonneg hA0 hC0) hr1pos.le)
      calc A * C * n * S.r n ^ (K.delta1 α)
          = n * (A * C * S.r n ^ (K.delta1 α)) := by ring
        _ ≤ _ := h
    change ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) * eLpNorm dF ⊤ volume +
        vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
          (vecIndicator (Vext p H) DdF) +
        ENNReal.ofReal (E.cDepth ^ (n + 1))⁻¹ * vecLpNorm (2 * d : ℕ) univ out.E ≤
      ENNReal.ofReal (E.cDepth / 2 * S.r n ^ (2 * K.delta1 α)) *
        vecLpNorm (2 * d : ℕ) D.carrier F
    rw [hsup]
    refine (add_le_add h1 h3).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hA0 hC0) hr1pos.le)
      (mul_nonneg (mul_nonneg hA0 hC0) hr1pos.le)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hcoef : 2 * (A * C) ≤ E.cDepth / 2 := by linarith only [hT]
    calc A * C * S.r n ^ (K.delta1 α) + A * C * S.r n ^ (K.delta1 α)
        = 2 * (A * C) * S.r n ^ (K.delta1 α) := by ring
      _ ≤ E.cDepth / 2 * S.r n ^ (2 * K.delta1 α) :=
          mul_le_mul hcoef hr12 hr1pos.le (by linarith only [hcD2])
  · obtain ⟨dF, DdF, hsol, _⟩ := patch_exists_dF_zero_extension hout
    obtain ⟨_, _, _, h3⟩ := hcore' dF DdF hsol
    filter_upwards [h3] with x hx hxm
    refine (hx hxm).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR.le _)
    let m : ℝ := ((n : ℝ) + 10) ^ 2
    have hm : 2 ≤ m := by
      have h : (10 : ℝ) ≤ (n : ℝ) + 10 := by
        linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have := pow_le_pow_left₀ (by norm_num) h 2
      dsimp only [m]
      linarith only [this]
    have hC2 : C ≤ (2 : ℝ) ^ C := by
      change (N : ℝ) ≤ (2 : ℝ) ^ (N : ℝ)
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    have hexp : C ≤ (C - A) * m := by
      have h1 : C / 2 ≤ C - A := by linarith only [hCA]
      have h2 := mul_le_mul h1 hm (by norm_num) (by linarith only [hCA, h1, hA])
      linarith only [h2]
    change C * (2 : ℝ) ^ (A * m) ≤ (2 : ℝ) ^ (C * m)
    calc C * (2 : ℝ) ^ (A * m)
        ≤ (2 : ℝ) ^ ((C - A) * m) * (2 : ℝ) ^ (A * m) :=
          mul_le_mul_of_nonneg_right
            (hC2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp))
            (by positivity)
      _ = (2 : ℝ) ^ (C * m) := by
          rw [← Real.rpow_add two_pos]
          congr 1
          ring

end IsotropicDrift.Foundations.PatchBounds
