/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughGradient.Embedding
import PDEFoundation.Measure.LpPower

/-!
# Energy bounds for the difference of two solutions (Section 11)

The quadratic form of a bounded coercive coefficient dominates `μ |∇z|²` on the domain and
`λ |∇z|²` on the set where the floor holds.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchB

open Construction PDE RoughDrift

variable {d : ℕ}

/-- The squared `L²` norm of a vector field is the integral of `|G|²`. -/
theorem sq_toReal_vecLpNorm_two {S : Set (Vec d)} {G : Vec d → Vec d} (hG : MemVectorL2On S G) :
    (vecLpNorm 2 S G).toReal ^ 2 = ∫ x in S, vecNormSq (G x) := by
  have he := toReal_eLpNorm_two_sq_eq_integral_sq hG.memLp_vecEuclideanNorm
  simpa only [vecLpNorm, vecEuclideanNorm_sq] using he

/-- Lower bounds for the energy `∫_B ∇z·𝐜ᵗ∇z`: by `λ ‖∇z‖²_{L²(E)}` where the floor holds on `E`, and by
`μ ‖∇z‖²_{L²(B)}` from the qualitative coercivity. -/
theorem form_lower_bound {B E : Set (Vec d)} (hEB : E ⊆ B)
    {A : Vec d → Mat d} {μ Mc lam : ℝ} (hμ : 0 < μ) (hA : IsBoundedCoercive A B μ Mc)
    (hfloor : ∀ᵐ x ∂volume.restrict E, ∀ v : Vec d,
      lam * vecNormSq v ≤ vecDot v (matVecMul (A x) v))
    {G : Vec d → Vec d} (hG : MemVectorL2On B G) :
    lam * (vecLpNorm 2 E G).toReal ^ 2 ≤ ∫ x in B, vecDot (matVecMul (A x) (G x)) (G x) ∧
    μ * (vecLpNorm 2 B G).toReal ^ 2 ≤ ∫ x in B, vecDot (matVecMul (A x) (G x)) (G x) := by
  have hI : IntegrableOn (fun x => vecDot (matVecMul (A x) (G x)) (G x)) B :=
    integrableOn_vecDot_of_memVectorL2On (hA.memVectorL2On_matVecMul hG) hG
  have hGE : MemVectorL2On E G := fun i => (hG i).mono_measure (Measure.restrict_mono_set _ hEB)
  have hN : ∀ {S : Set (Vec d)}, MemVectorL2On S G → IntegrableOn (fun x => vecNormSq (G x)) S :=
    fun hS => integrableOn_vecDot_of_memVectorL2On hS hS
  have hco : ∀ᵐ x ∂volume.restrict B,
      μ * vecNormSq (G x) ≤ vecDot (matVecMul (A x) (G x)) (G x) := by
    filter_upwards [hA.coercive] with x hx
    rw [vecDot_comm]
    exact hx (G x)
  have hnn : 0 ≤ᵐ[volume.restrict B] fun x => vecDot (matVecMul (A x) (G x)) (G x) := by
    filter_upwards [hco] with x hx
    exact (mul_nonneg hμ.le (vecNormSq_nonneg _)).trans hx
  refine ⟨?_, ?_⟩
  · rw [sq_toReal_vecLpNorm_two hGE, ← integral_const_mul]
    calc ∫ x in E, lam * vecNormSq (G x) ≤
          ∫ x in E, vecDot (matVecMul (A x) (G x)) (G x) := by
          refine integral_mono_ae ((hN hGE).const_mul lam) (hI.mono_set hEB) ?_
          filter_upwards [hfloor] with x hx
          rw [vecDot_comm]
          exact hx (G x)
      _ ≤ _ := setIntegral_mono_set hI hnn hEB.eventuallyLE
  · rw [sq_toReal_vecLpNorm_two hG, ← integral_const_mul]
    exact integral_mono_ae ((hN hG).const_mul μ) hI hco

end IsotropicDrift.Foundations.PatchB

end
