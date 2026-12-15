/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage3.EnergyIdentity
public import IsotropicDrift.Proofs.UpdateStage3.EnergyBound
public import IsotropicDrift.Proofs.UpdateStage3.EnergySolve
import IsotropicDrift.Foundations.PatchB.Linear
import IsotropicDrift.Proofs.UpdateStage3.Norms

/-!
# Stage 3: the energy estimate `‖𝐬_𝐀^{1/2} ∇v‖₂ ≤ √2 C_f (F_c + ρ₁ + ρ₂)` (Section 11)

Assembles the energy identity (`stage3_energy_identity`), the splitting of the integrand against
`∇ṽ` (`stage3_energy_bound`), the fill bound `‖∇ṽ‖₂ ≤ C_f ‖∇v‖_{L²(U∖K)}`, the ellipticity of
`𝐀` off `K` (`stage3_ellipticity_split`) and the closing step (`stage3_energy_solve`).
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- **The energy estimate of Stage 3.** `w = ∇Ψ - ∇Ψ_# = ∇v`, `X = ∫_U 𝐀w·w = ‖𝐬_𝐀^{1/2}∇v‖₂²`. -/
theorem stage3_energy_estimate {ι : Type*} (s : Finset ι) {U D K : Set (Vec d)}
    (hUo : IsOpen U) (hDo : IsOpen D) (hDU : D ⊆ U) (hKm : MeasurableSet K)
    {A : Vec d → Mat d} {σ : ℝ} {a : Vec d → ℝ} {Vt F : Vec d → Vec d}
    {Ψ Ψs vt : Vec d → ℝ} {DΨ DΨs Dvt : Vec d → Vec d}
    (hΨ : IsDirichletSolution U A (fun x => matVecMul (A x) (Vt x)) a (fun _ => 0)
      (fun _ => 0) Ψ DΨ)
    (hΨs : IsW10pIn 2 U Ψs DΨs)
    (hsolD : ∀ ψ : H10Function D,
      IntegrableOn (fun x => vecDot (matVecMul (A x) (Vt x + DΨs x)) (ψ.grad x)) D ∧
      ∫ x in D, vecDot (matVecMul (A x) (Vt x + DΨs x)) (ψ.grad x) = 0)
    (hsolU : ∀ ψ : H10Function U,
      IntegrableOn (fun x => vecDot (matVecMul (A x) (Vt x + DΨs x)) (ψ.grad x)) U)
    (ha0 : ∀ᵐ x ∂volume, x ∈ D → a x = 0)
    (hF : ∀ ψ : H10Function U, IntegrableOn (fun x => vecDot (σ • F x) (ψ.grad x)) U ∧
      ∫ x in U, vecDot (σ • F x) (ψ.grad x) = ∫ x in U, a x * ψ.toFun x)
    (hvt : IsW10pIn 2 U vt Dvt)
    (hvtD : IsW10pIn 2 D (fun x => Ψ x - Ψs x - vt x) (fun x => DΨ x - DΨs x - Dvt x))
    (hoff : ∀ᵐ x ∂volume.restrict (U \ D), vt x = Ψ x - Ψs x ∧ Dvt x = DΨ x - DΨs x)
    (hK : ∀ᵐ x ∂volume.restrict (U ∩ K), Dvt x = 0)
    -- the fill bound
    {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfill : Real.sqrt (∫ x in U, vecNormSq (Dvt x)) ≤
      Cf * Real.sqrt (∫ x in U \ K, vecNormSq (DΨ x - DΨs x)))
    -- the splitting of the integrand
    {J T3 : Vec d → Vec d} (Gc : ι → Vec d → Vec d) (xW : ι → Vec d) {H : ℝ}
    (hdec : ∀ᵐ x ∂volume.restrict (U \ K),
      matVecMul (A x) (Vt x + DΨs x) - σ • F x = ∑ k ∈ s, Gc k x + J x + T3 x)
    (hcubeU : ∀ k ∈ s, cube (xW k) (2 * H) ⊆ U)
    (hGc2 : ∀ k ∈ s, VecMemLp 2 U (Gc k))
    (hGc0 : ∀ k ∈ s, ∀ x, x ∉ cube (xW k) (2 * H) → Gc k x = 0)
    (hJ2 : VecMemLp 2 (U \ K) J) (hT2 : VecMemLp 2 (U \ K) T3) {ρ1 ρ2 Fc : ℝ}
    (hJb : ∫ x in U \ K, vecNormSq (J x) ≤ ρ1 ^ 2)
    (hTb : ∫ x in U \ K, vecNormSq (T3 x) ≤ ρ2 ^ 2) (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    (hflux : ∀ vt' : H10Function U, (∀ᵐ x ∂volume.restrict U, vt'.grad x = Dvt x) →
      |∑ k ∈ s, ∫ x in cube (xW k) (2 * H), vecDot (Gc k x) (vt'.grad x)| ≤
        Fc * Real.sqrt (∫ x in U, vecNormSq (vt'.grad x)))
    (hFc : 0 ≤ Fc)
    -- ellipticity
    (hw : VecMemLp 2 U (fun x => DΨ x - DΨs x))
    (hint : IntegrableOn (fun x => vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x)) U)
    (hcoer : ∀ᵐ x ∂volume.restrict U, 0 ≤ vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x))
    (hell : ∀ᵐ x ∂volume.restrict (U \ K), (1 / 2 : ℝ) * vecNormSq (DΨ x - DΨs x) ≤
      vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x)) :
    Real.sqrt (∫ x in U, vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x)) ≤
      Real.sqrt 2 * Cf * (Fc + ρ1 + ρ2) := by
  have hUm : MeasurableSet U := hUo.measurableSet
  have hid := stage3_energy_identity hUo hDo hDU hKm hΨ hΨs hsolD hsolU ha0 hF hvt hvtD hoff hK
  obtain ⟨vt', hv1, hv2⟩ := IsotropicDrift.Foundations.PatchB.exists_h10_of_isW10pIn hvt
  have hbound := stage3_energy_bound s hUm hKm vt' (Dvt := Dvt) hv2.symm hK
    (G := fun x => matVecMul (A x) (Vt x + DΨs x) - σ • F x) (J := J) (T3 := T3) Gc hdec xW
    hcubeU hGc2 hGc0 hJ2 hT2 hJb hTb hρ1 hρ2 (hflux vt' hv2)
  have hEvt : ∫ x in U, vecNormSq (vt'.grad x) = ∫ x in U, vecNormSq (Dvt x) :=
    integral_congr_ae (hv2.mono fun x hx => by simp only [hx])
  rw [hEvt] at hbound
  have hW := stage3_ellipticity_split hUm hKm hw hint hcoer hell
  have hX0 : 0 ≤ ∫ x in U, vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x) :=
    integral_nonneg_of_ae hcoer
  have hB : 0 ≤ Fc + ρ1 + ρ2 := by linarith only [hFc, hρ1, hρ2]
  refine stage3_energy_solve hX0 hB hCf ?_ hfill hW
  rw [hid]
  exact (neg_le_abs _).trans hbound

end IsotropicDrift.UpdateStage3
