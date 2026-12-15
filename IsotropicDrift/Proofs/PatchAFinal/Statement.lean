/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.PatchAFinal.Main

/-!
# `l.patch`(a), the statement (Section 11)

`patch_a` is the case `C = C₁` of `patch_a_strong` (`PatchAFinal.Main`); the two bounds with `½ C_d`
and `½ · 2^{C(n+10)²}` imply those with `C_d` and `2^{C(n+10)²}`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Lemma `l.patch`(a)** (Section 11): the compact correction exists, is linear in `(F, v, ξ)`, and
`w = v + d_F` on `D`, `w` constant on every other hole and zero off `B_{1.45}`, `P ∈ W^{1,2d}_0(B_{1.65};
𝔰𝔬(d))`, `𝐜ᵗ∇w - ∇·P = -1_D F - ξ + 𝓔F`, `𝓔F = 0` off `B_{1.65} ∖ ⋃𝒟_n`, and the two bounds for every correction. The error depends only on `F`, with
`C_d = E.cDepth` and `Λ_n = C_d^{n+1}`, `C(d)` the constant `C` of the quantifier prefix. -/
theorem patch_a (hd : 3 ≤ d) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      let R := D.rootRadius
      -- linear in `(F, v, ξ)`
      (∀ (F F' : PDE.Vec d → PDE.Vec d) (v v' : PDE.Vec d → ℝ) (Dv Dv' ξ ξ' : PDE.Vec d → PDE.Vec d)
        (out out' : PatchOut d) (t : ℝ),
        PatchData D c F v Dv ξ → PatchData D c F' v' Dv' ξ' →
        IsPatchOut p kit n H tr D c F v Dv ξ out → IsPatchOut p kit n H tr D c F' v' Dv' ξ' out' →
        IsPatchOut p kit n H tr D c (fun x => F x + t • F' x) (fun x => v x + t * v' x)
          (fun x => Dv x + t • Dv' x) (fun x => ξ x + t • ξ' x)
          ⟨fun x => out.w x + t * out'.w x, fun x => out.P x + t • out'.P x,
            fun x => out.E x + t • out'.E x⟩) ∧
      ∀ (F : PDE.Vec d → PDE.Vec d) (v : PDE.Vec d → ℝ) (Dv ξ : PDE.Vec d → PDE.Vec d),
        PatchData D c F v Dv ξ →
        (∃ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out) ∧
        ∀ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out →
          (∀ (v' : PDE.Vec d → ℝ) (Dv' ξ' : PDE.Vec d → PDE.Vec d) (out' : PatchOut d),
            PatchData D c F v' Dv' ξ' → IsPatchOut p kit n H tr D c F v' Dv' ξ' out' →
              out'.E =ᵐ[volume] out.E) ∧
          ∃ (dF : PDE.Vec d → ℝ) (DdF Dw : PDE.Vec d → PDE.Vec d)
            (P₀ : PDE.Vec d → PDE.Mat d) (DP : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
            IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
              (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
            IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * R)) (2 * d : ℕ) dF DdF ∧
            (out.w =ᵐ[volume.restrict D.carrier] fun x => v x + dF x) ∧
            (∀ D' ∈ holes p H, D' ≠ D → ∃ c' : ℝ, out.w =ᵐ[volume.restrict D'.carrier] fun _ => c') ∧
            (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * R) → out.w x = 0) ∧
            out.P =ᵐ[volume] P₀ ∧
            IsW10pMat (2 * d : ℕ) (eBall D.rootCenter (1.65 * R)) P₀ DP ∧
            (∀ᵐ x ∂volume, IsSkew (out.P x)) ∧
            IsW1pMat (2 * d : ℕ) Set.univ out.P DP ∧
            MemLp out.w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) Set.univ Dw ∧
            PDE.HasWeakGradientOn Set.univ out.w Dw ∧
            (∀ᵐ x ∂volume, matTVec (c x) (Dw x) - colDiv DP x =
              -(vecIndicator D.carrier F x) - ξ x + out.E x) ∧
            (∀ᵐ x ∂volume, (x ∈ eBall D.rootCenter (1.65 * R) \ ⋃ D' ∈ holes p H, D'.carrier) ∨
              out.E x = 0) ∧
            ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF ⊤ volume +
              vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * R))
                (vecIndicator (Vext p H) DdF) +
              ENNReal.ofReal (p.E.cDepth ^ (n + 1))⁻¹ * vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
            ENNReal.ofReal (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
              vecLpNorm (2 * d : ℕ) D.carrier F ∧
            ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * R) \
                (D.carrier ∩ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
              ENNReal.ofReal (matNorm (out.P x)) ≤
                ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * R ^ (1 / 2 : ℝ)) *
                  (ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) * vecLpNorm (2 * d : ℕ) D.carrier F +
                    vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator
                      (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
                      (fun y => matTVec (c y) (Dv y) + ξ y))) := by
  intro κ
  obtain ⟨C₁, hC₁, h⟩ := patch_a_strong hd κ
  refine ⟨C₁, hC₁, ?_⟩
  have h := h C₁ le_rfl
  unfold EventuallyDim EventuallyScales at h ⊢
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [h K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd] with m hm
  filter_upwards [hm] with η hη
  intro S hS Lam h1 h2 kit hkit n H hH D tr hD htr a ρ Dρ h Dh hp c R
  obtain ⟨hlin, hrest⟩ := hη S hS Lam h1 h2 kit hkit n H hH D tr hD htr a ρ Dρ h Dh hp
  refine ⟨hlin, fun F v Dv ξ hdata => ?_⟩
  obtain ⟨hex, hall⟩ := hrest F v Dv ξ hdata
  refine ⟨hex, fun out hout => ?_⟩
  obtain ⟨hcongr, dF, DdF, Dw, P₀, DP, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, hb, hP⟩ := hall out hout
  refine ⟨hcongr, dF, DdF, Dw, P₀, DP, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _), ?_⟩
  · have hr : 0 ≤ S.r n ^ (2 * K.delta1 α) := by
      refine Real.rpow_nonneg (le_of_lt ?_) _
      unfold ScaleParameters.r
      positivity
    have hcD : 0 ≤ E.cDepth := zero_le_one.trans E.one_le_cDepth
    exact mul_le_mul_of_nonneg_right (by linarith only [hcD]) hr
  · filter_upwards [hP] with x hx hxm
    refine (hx hxm).trans (mul_le_mul_left ?_ _)
    have h2x : 0 ≤ (2 : ℝ) ^ (C₁ * ((n : ℝ) + 10) ^ 2) := by positivity
    rcases le_or_gt 0 (D.rootRadius ^ (1 / 2 : ℝ)) with hR | hR
    · exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith only [h2x]) hR)
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (by linarith only [h2x]) hR.le)]
      exact zero_le

end IsotropicDrift.Construction
