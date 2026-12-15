/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage3.EnergyEstimate
public import IsotropicDrift.Proofs.UpdateStage3.Pairing
public import IsotropicDrift.Proofs.UpdateStage3.MassIdentity
public import IsotropicDrift.Proofs.UpdateStage3.LastMile
import IsotropicDrift.Proofs.UpdateStage3.Algebra
import IsotropicDrift.Proofs.UpdateStage3.EnergySolve

/-!
# Stage 3 and the pairing, assembled (Section 11)

`stage3_compare`: the energy estimate for `v = Ψ - Ψ_#`, then the pairing with `f_ν`:

`|∫_U f·(Ṽ + ∇Ψ) - Σ_W p_W·Y_W| ≤ ‖f‖_{L²(U)} (ε_Rf + ε_T + ε_R0 + ε_e + 2 C_f (F_c + ρ₁ + ρ₂))`

for the fields `Rf = F - Σπ_W p_W`, `T = Σ t_W ∇π_W`, `R0`, `e = ∇(Ψ_# - Ψ⁰)` with the budgets
`ε_•` (`L²(S₀)` norms), `S₀ = U ∖ ⋃𝒟_n`, the fill constant `C_f`, and the flux and remainder budgets
`F_c, ρ₁, ρ₂` of the energy estimate.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- **Stage 3 and the pairing.** -/
theorem stage3_compare {ι : Type*} (s : Finset ι) {U D K Hs : Set (Vec d)}
    (hUo : IsOpen U) (hDo : IsOpen D) (hDU : D ⊆ U) (hKm : MeasurableSet K)
    (hHsm : MeasurableSet Hs)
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
    {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfill : Real.sqrt (∫ x in U, vecNormSq (Dvt x)) ≤
      Cf * Real.sqrt (∫ x in U \ K, vecNormSq (DΨ x - DΨs x)))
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
    (hw : VecMemLp 2 U (fun x => DΨ x - DΨs x))
    (hint : IntegrableOn (fun x => vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x)) U)
    (hcoer : ∀ᵐ x ∂volume.restrict U, 0 ≤ vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x))
    (hell : ∀ᵐ x ∂volume.restrict (U \ K), (1 / 2 : ℝ) * vecNormSq (DΨ x - DΨs x) ≤
      vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x))
    -- the pairing with `f`, on `S₀ = U ∖ Hs`
    (hellS0 : ∀ᵐ x ∂volume.restrict (U \ Hs), (1 / 2 : ℝ) * vecNormSq (DΨ x - DΨs x) ≤
      vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x))
    {f M E1 E2 E3 E4 : Vec d → Vec d} (hf : VecMemLp 2 U f)
    (hV : VecMemLp 2 U (fun x => Vt x + DΨ x)) (hM : VecMemLp 2 U M)
    (h1 : VecMemLp 2 (U \ Hs) E1) (h2 : VecMemLp 2 (U \ Hs) E2) (h3 : VecMemLp 2 (U \ Hs) E3)
    (h4 : VecMemLp 2 (U \ Hs) E4)
    (hf0 : ∀ᵐ x ∂volume.restrict (U \ (U \ Hs)), f x = 0)
    (hdec2 : ∀ᵐ x ∂volume.restrict (U \ Hs), Vt x + DΨ x =
      M x + E1 x + E2 x + E3 x + E4 x + (DΨ x - DΨs x))
    {ε1 ε2 ε3 ε4 : ℝ}
    (hε1 : Real.sqrt (∫ x in U \ Hs, vecNormSq (E1 x)) ≤ ε1)
    (hε2 : Real.sqrt (∫ x in U \ Hs, vecNormSq (E2 x)) ≤ ε2)
    (hε3 : Real.sqrt (∫ x in U \ Hs, vecNormSq (E3 x)) ≤ ε3)
    (hε4 : Real.sqrt (∫ x in U \ Hs, vecNormSq (E4 x)) ≤ ε4)
    -- the main term is the sum of the cell masses
    (φ : ι → Vec d → ℝ) (Du : ι → Vec d → Vec d) (Duj : ι → Fin d → Vec d → Vec d)
    (p Y : ι → Vec d)
    (hMdef : ∀ x, M x = ∑ k ∈ s, φ k x • Du k x)
    (hlin : ∀ k ∈ s, ∀ᵐ x ∂volume.restrict (cube (xW k) (2 * H)),
      Du k x = ∑ j, p k j • Duj k j x)
    (hφ0 : ∀ k ∈ s, ∀ x, x ∉ cube (xW k) (2 * H) → φ k x = 0)
    (hY : ∀ k ∈ s, ∀ j, Y k j = ∫ x, φ k x * vecDot (Duj k j x) (f x))
    (hmeas : ∀ k ∈ s, MeasurableSet (cube (xW k) (2 * H)))
    (hYint : ∀ k ∈ s, ∀ j, Integrable (fun x => φ k x * vecDot (Duj k j x) (f x))) :
    |(∫ x in U, vecDot (f x) (Vt x + DΨ x)) - ∑ k ∈ s, vecDot (p k) (Y k)| ≤
      Real.sqrt (∫ x in U, vecNormSq (f x)) *
        (ε1 + ε2 + ε3 + ε4 + 2 * Cf * (Fc + ρ1 + ρ2)) := by
  have hUm : MeasurableSet U := hUo.measurableSet
  have hHsU : U \ Hs ⊆ U := sdiff_subset
  have hS0m : MeasurableSet (U \ Hs) := hUm.diff hHsm
  -- the energy estimate
  have hE := stage3_energy_estimate s hUo hDo hDU hKm hΨ hΨs hsolD hsolU ha0 hF hvt hvtD hoff hK hCf
    hfill Gc xW hdec hcubeU hGc2 hGc0 hJ2 hT2 hJb hTb hρ1 hρ2 hflux hFc hw hint hcoer hell
  -- the gradient of `v` on `S₀`
  set X := ∫ x in U, vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x) with hX
  have hX0 : 0 ≤ X := integral_nonneg_of_ae hcoer
  have hW := stage3_ellipticity_split hUm hHsm hw hint hcoer hellS0
  have hwS0 : VecMemLp 2 (U \ Hs) (fun x => DΨ x - DΨs x) := fun i =>
    (hw i).mono_measure (Measure.restrict_mono_set volume hHsU)
  have hε5 : Real.sqrt (∫ x in U \ Hs, vecNormSq (DΨ x - DΨs x)) ≤
      2 * Cf * (Fc + ρ1 + ρ2) := by
    calc Real.sqrt (∫ x in U \ Hs, vecNormSq (DΨ x - DΨs x)) ≤ Real.sqrt (2 * X) :=
          Real.sqrt_le_sqrt hW
      _ = Real.sqrt 2 * Real.sqrt X := Real.sqrt_mul (by norm_num) _
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Cf * (Fc + ρ1 + ρ2)) :=
          mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * Real.sqrt 2) * Cf * (Fc + ρ1 + ρ2) := by ring
      _ = 2 * Cf * (Fc + ρ1 + ρ2) := by
          rw [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  -- the pairing estimate
  have hpair := stage3_pairing_estimate hUm hHsU hS0m (f := f) (V := fun x => Vt x + DΨ x) (M := M)
    (E1 := E1) (E2 := E2) (E3 := E3) (E4 := E4) (E5 := fun x => DΨ x - DΨs x) hf hV hM h1 h2 h3 h4
    hwS0 hf0 hdec2 hε1 hε2 hε3 hε4 hε5
  -- the cell masses
  have hmass : ∫ x in U, vecDot (f x) (M x) = ∑ k ∈ s, vecDot (p k) (Y k) := by
    have h0 := stage3_mass_identity s xW f φ Du Duj p Y hlin hφ0 hY hmeas hYint
    rw [← h0]
    simp only [hMdef]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [Finset.sum_eq_zero fun k hk => by
      rw [hφ0 k hk x fun h => hx (hcubeU k hk h), zero_smul]]
    exact stage3_vecDot_zero_right _
  rw [← hmass]
  exact hpair

/-- **`e.upd.compare` from `stage3_compare`**: if the error budget
`B = ε₁ + ε₂ + ε₃ + ε₄ + 2 C_f (F_c + ρ₁ + ρ₂)` is at most `A ε N` (`ε = r^{-0.2τ}`,
`N = S^{1-d/2}`), `N‖f‖_{L²(U)} ≤ C_inc l d_ν` and `A C_inc ≤ r^{0.02τ}`, the comparison error is at
most `r^{-0.18τ} l d_ν`.  The hypotheses of `stage3_compare` are repeated in the statement. -/
theorem stage3_compare_final {ι : Type*} (s : Finset ι) {U D K Hs : Set (Vec d)}
    (hUo : IsOpen U) (hDo : IsOpen D) (hDU : D ⊆ U) (hKm : MeasurableSet K)
    (hHsm : MeasurableSet Hs)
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
    {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfill : Real.sqrt (∫ x in U, vecNormSq (Dvt x)) ≤
      Cf * Real.sqrt (∫ x in U \ K, vecNormSq (DΨ x - DΨs x)))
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
    (hw : VecMemLp 2 U (fun x => DΨ x - DΨs x))
    (hint : IntegrableOn (fun x => vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x)) U)
    (hcoer : ∀ᵐ x ∂volume.restrict U, 0 ≤ vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x))
    (hell : ∀ᵐ x ∂volume.restrict (U \ K), (1 / 2 : ℝ) * vecNormSq (DΨ x - DΨs x) ≤
      vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x))
    (hellS0 : ∀ᵐ x ∂volume.restrict (U \ Hs), (1 / 2 : ℝ) * vecNormSq (DΨ x - DΨs x) ≤
      vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x))
    {f M E1 E2 E3 E4 : Vec d → Vec d} (hf : VecMemLp 2 U f)
    (hV : VecMemLp 2 U (fun x => Vt x + DΨ x)) (hM : VecMemLp 2 U M)
    (h1 : VecMemLp 2 (U \ Hs) E1) (h2 : VecMemLp 2 (U \ Hs) E2) (h3 : VecMemLp 2 (U \ Hs) E3)
    (h4 : VecMemLp 2 (U \ Hs) E4)
    (hf0 : ∀ᵐ x ∂volume.restrict (U \ (U \ Hs)), f x = 0)
    (hdec2 : ∀ᵐ x ∂volume.restrict (U \ Hs), Vt x + DΨ x =
      M x + E1 x + E2 x + E3 x + E4 x + (DΨ x - DΨs x))
    {ε1 ε2 ε3 ε4 : ℝ}
    (hε1 : Real.sqrt (∫ x in U \ Hs, vecNormSq (E1 x)) ≤ ε1)
    (hε2 : Real.sqrt (∫ x in U \ Hs, vecNormSq (E2 x)) ≤ ε2)
    (hε3 : Real.sqrt (∫ x in U \ Hs, vecNormSq (E3 x)) ≤ ε3)
    (hε4 : Real.sqrt (∫ x in U \ Hs, vecNormSq (E4 x)) ≤ ε4)
    (φ : ι → Vec d → ℝ) (Du : ι → Vec d → Vec d) (Duj : ι → Fin d → Vec d → Vec d)
    (p Y : ι → Vec d)
    (hMdef : ∀ x, M x = ∑ k ∈ s, φ k x • Du k x)
    (hlin : ∀ k ∈ s, ∀ᵐ x ∂volume.restrict (cube (xW k) (2 * H)),
      Du k x = ∑ j, p k j • Duj k j x)
    (hφ0 : ∀ k ∈ s, ∀ x, x ∉ cube (xW k) (2 * H) → φ k x = 0)
    (hY : ∀ k ∈ s, ∀ j, Y k j = ∫ x, φ k x * vecDot (Duj k j x) (f x))
    (hmeas : ∀ k ∈ s, MeasurableSet (cube (xW k) (2 * H)))
    (hYint : ∀ k ∈ s, ∀ j, Integrable (fun x => φ k x * vecDot (Duj k j x) (f x)))
    -- the last mile
    {Aconst Cinc N l dnu r τ : ℝ} (hr : 0 < r) (hAconst : 0 ≤ Aconst)
    (hbudget : ε1 + ε2 + ε3 + ε4 + 2 * Cf * (Fc + ρ1 + ρ2) ≤ Aconst * r ^ (-(0.2 * τ)) * N)
    (hfN : Real.sqrt (∫ x in U, vecNormSq (f x)) * N ≤ Cinc * l * dnu) (hl : 0 ≤ l)
    (hdnu : 0 ≤ dnu) (hAC : Aconst * Cinc ≤ r ^ (0.02 * τ)) :
    |(∫ x in U, vecDot (f x) (Vt x + DΨ x)) - ∑ k ∈ s, vecDot (p k) (Y k)| ≤
      r ^ (-(0.18 * τ)) * l * dnu := by
  refine (stage3_compare s hUo hDo hDU hKm hHsm hΨ hΨs hsolD hsolU ha0 hF hvt hvtD hoff hK hCf
    hfill Gc xW hdec hcubeU hGc2 hGc0 hJ2 hT2 hJb hTb hρ1 hρ2 hflux hFc hw hint hcoer hell hellS0
    hf hV hM h1 h2 h3 h4 hf0 hdec2 hε1 hε2 hε3 hε4 φ Du Duj p Y hMdef hlin hφ0 hY hmeas hYint).trans ?_
  exact stage3_last_mile hr (Real.sqrt_nonneg _) hAconst rfl hbudget hfN hl hdnu hAC

end IsotropicDrift.UpdateStage3
