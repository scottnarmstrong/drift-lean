/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchBounds.Current
import IsotropicDrift.Foundations.PatchCore.AnnularLift
import IsotropicDrift.Foundations.PatchCore.LiftNorm
import IsotropicDrift.Foundations.PatchCore.Cutoff

/-!
# The annular lifts of the compact correction

For the data `f_j` and the lifts `a_j = L_{A_j}(-f_j)` of Section 11: the bound
`‖a_j‖_{L^{2d}} ≤ C ‖∇d_F‖_{L^{2d}(A_j ∖ K)}` of Section 11, the support in `A_j⁺`, and the identity
`∇·a_j = f_j` of Section 11, and
`a_j = 0` on `K`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore

variable {d : ℕ}

open scoped Classical in
/-- The data `f_D = ∇χ · Y` and `f_i = -χ(x_i) ∇ω_i · Y` of Section 11. -/
@[expose] noncomputable def patchDatum (p : ConstructionParams d) (H : Set (Label d))
    (D : Hole d) (Dχ : Vec d → Vec d) (Dω : Hole d → Vec d → Vec d) (Y : Vec d → Vec d)
    (j : Hole d) : Vec d → ℝ := fun x =>
  if j = D then vecDot (Dχ x) (Y x)
  else -(holeCutoff p H D j.rootCenter * vecDot (Dω j x) (Y x))

/-- **The lift terms** (Section 11). -/
theorem patch_lift_terms (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ConstructionParams d)
      (lift : Set (Label d) → Vec d → ℝ → ℕ → (Vec d → ℝ) → Vec d → Vec d),
      LiftSpec κ p lift → κ.Standing p →
      ∀ (n : ℕ) (H : Set (Label d)) (D : Hole d), PatchGeometry p n H D →
      ∀ (C₀ : ℝ) (tr : ℕ) (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C₀ n H tr D a ρ Dρ h Dh →
        ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩) ⊆
          (⋃ D' ∈ holes p H, D'.carrier) →
      ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d),
        PatchData D (gaugedCoeff a ρ h) F v Dv ξ →
      ∀ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF →
        VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) DdF →
      ∀ (Dχ : Vec d → Vec d) (Dω : Hole d → Vec d → Vec d),
        VecMemLp ⊤ univ Dχ → HasWeakGradientOn univ (holeCutoff p H D) Dχ →
        (∀ i ∈ patchNeighbors p H D, VecMemLp ⊤ univ (Dω i) ∧
          HasWeakGradientOn univ (fun x => holeCutoff p H i x *
            ∏ᶠ (j ∈ patchNeighbors p H D) (_ : holeGen p H i < holeGen p H j),
              (1 - holeCutoff p H j x)) (Dω i)) →
      ∀ j ∈ insert D (patchNeighbors p H D),
        let f := patchDatum p H D Dχ Dω (patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF) j
        let al := lift (holeBalls p H) j.rootCenter j.rootRadius (holeGen p H j)
          (fun x => -(f x))
        vecLpNorm (2 * d : ℕ) univ al ≤
            ENNReal.ofReal C * vecLpNorm (2 * d : ℕ)
              (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)) DdF ∧
          (∀ᵐ x ∂volume, x ∉ clearAplus j.rootCenter j.rootRadius → al x = 0) ∧
          VecMemLp (4 * d : ℕ) univ al ∧
          IsWeakDivergence al
            ((clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)).indicator f) ∧
          (∀ᵐ x ∂volume, x ∈ obstacleSet (holeBalls p H) → al x = 0) ∧
          MemLp f (2 * d : ℕ) (volume.restrict
            (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H))) := by
  obtain ⟨C, hC, hnorm⟩ := annular_lift_vecLpNorm_le hd κ
  refine ⟨C * 14, by positivity, ?_⟩
  intro p lift hLift hκ n H D g C₀ tr a ρ Dρ h Dh hp hU F v Dv ξ hdata dF DdF hsol hDdF Dχ Dω
    hχm hχw hω j hj f al
  have hR := g.radius_pos j (g.hole j hj)
  let E := clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)
  let Y := patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF
  classical
  -- the datum is a multiple of `∇ζ_j · Y`
  have hσ : ∃ σ : ℝ, |σ| ≤ 1 ∧ (fun x => -(f x)) =ᵐ[volume.restrict E]
      fun x => σ * vecDot (classicalGradient (holeCutoff p H j) x) (Y x) := by
    by_cases hjD : j = D
    · refine ⟨-1, by rw [abs_neg, abs_one], ?_⟩
      have he := patch_chi_gradient_ae g hχm hχw
      filter_upwards [ae_restrict_of_ae he] with x hx
      simp only [f, patchDatum, hx, hjD, neg_one_mul]
      rfl
    · have hjI : j ∈ patchNeighbors p H D := (mem_insert_iff.mp hj).resolve_left hjD
      have he := patch_omega_gradient_ae g hjI (hω j hjI).1 (hω j hjI).2
      have hb := patchFactor_nonneg_le_one g j
      have hχ := holeCutoff_nonneg_le_one (p := p) (H := H) (D := D) j.rootCenter
      refine ⟨holeCutoff p H D j.rootCenter * patchFactor p H D j, ?_, ?_⟩
      · rw [abs_of_nonneg (mul_nonneg hχ.1 hb.1)]
        exact (mul_le_mul hχ.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)
      · filter_upwards [ae_restrict_of_ae he] with x hx
        simp only [f, patchDatum, ite_eq_right hjD, neg_neg, hx, Y, mul_assoc]
        refine congrArg _ ?_
        simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  obtain ⟨σ, hσ1, hσe⟩ := hσ
  obtain ⟨hdom, hdn⟩ := patch_lift_datum hd g hj hp hU hdata hsol hDdF hσ1 hσe
  have hclear := g.clear j hj
  obtain ⟨h4d, hK, ⟨S, _, hSA, hsupp⟩, _, _⟩ :=
    (hLift hκ n _ g.fixed j.rootCenter j.rootRadius _ hclear).1 _ hdom
  have hfm : MemLp f (2 * d : ℕ) (volume.restrict E) := by
    have he : f = -fun x => -(f x) := by
      funext x
      simp only [Pi.neg_apply, neg_neg]
    rw [he]
    exact hdom.1.neg
  refine ⟨?_, ?_, h4d, ?_, hK, hfm⟩
  · have h1 := hnorm p lift hLift hκ n _ g.fixed j.rootCenter j.rootRadius _ hclear _ hdom
    refine h1.trans ((mul_le_mul_right hdn _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC.le hR.le)]
    congr 2
    field_simp
  · filter_upwards [hsupp] with x hx hxA
    exact hx fun hxS => hxA (hSA hxS)
  · have h1 := annular_lift_isWeakDivergence κ p hLift hκ n _ g.fixed j.rootCenter
      j.rootRadius _ hclear _ hdom
    have he : (-fun x => -(f x)) = f := by
      funext x
      simp only [Pi.neg_apply, neg_neg]
    rwa [he] at h1

end IsotropicDrift.Foundations.PatchBounds
