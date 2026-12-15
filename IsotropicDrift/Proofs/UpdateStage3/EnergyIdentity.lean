/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchB.Linear
import IsotropicDrift.Proofs.UpdateStage3.Tools
import IsotropicDrift.Proofs.UpdateStage3.Algebra

/-!
# Stage 3: the energy identity (Section 11)

Let `v = Ψ - Ψ_#` and let `ṽ` be its fill (`Fill.lean`).  If `Ψ` solves `-∇·A(Ṽ + ∇Ψ) = a` in
`U`, `Ψ_#` solves `∇·A(Ṽ + ∇Ψ_#) = 0` in `D = ⋃ D_i`, `a = 0` on `D`, `-σ∇·F = a`, and
`v - ṽ ∈ H¹₀(D)`, then

`∫_U ∇v·A∇v = -∫_{U ∖ K} (A(Ṽ + ∇Ψ_#) - σF)·∇ṽ`

whenever `∇ṽ = 0` on `K ∩ U` (`K = H(3.20)`).
-/

public section

open MeasureTheory Set Filter PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- The weak form of a zero-data Dirichlet solution tested with an `H¹₀` datum. -/
theorem stage3_dirichlet_test {B : Set (Vec d)} {A : Vec d → Mat d} {F : Vec d → Vec d}
    {s : Vec d → ℝ} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution B A F s (fun _ => 0) (fun _ => 0) u Du)
    {f : Vec d → ℝ} {Df : Vec d → Vec d} (hf : IsW10pIn 2 B f Df) :
    IntegrableOn (fun x => vecDot (matVecMul (A x) (Du x) + F x) (Df x)) B ∧
    IntegrableOn (fun x => s x * f x) B ∧
    ∫ x in B, vecDot (matVecMul (A x) (Du x) + F x) (Df x) = ∫ x in B, s x * f x := by
  obtain ⟨w, hw1, hw2⟩ := IsotropicDrift.Foundations.PatchB.exists_h10_of_isW10pIn hf
  obtain ⟨hI, hS, hE⟩ := h.2.2.2.2.2.2.2 w
  have e1 : (fun x => vecDot (matVecMul (A x) (Du x) + F x) (w.grad x)) =ᵐ[volume.restrict B]
      fun x => vecDot (matVecMul (A x) (Du x) + F x) (Df x) :=
    hw2.mono fun x hx => by simp only [hx]
  have e2 : (fun x => s x * w.toFun x) =ᵐ[volume.restrict B] fun x => s x * f x :=
    hw1.mono fun x hx => by simp only [hx]
  exact ⟨hI.congr_fun_ae e1, hS.congr_fun_ae e2, by
    rw [← integral_congr_ae e1, ← integral_congr_ae e2]; exact hE⟩

/-- A function of `U` with an a.e. vanishing integrand on `U ∖ D` integrates over `U` as over `D`. -/
private theorem stage3_setIntegral_of_ae_zero {U D : Set (Vec d)} (hD : MeasurableSet D)
    (hDU : D ⊆ U) {g : Vec d → ℝ} (hg : IntegrableOn g U)
    (h0 : ∀ᵐ x ∂volume.restrict (U \ D), g x = 0) :
    ∫ x in U, g x = ∫ x in D, g x := by
  have h := setIntegral_sdiff hD hg hDU
  rw [integral_eq_zero_of_ae h0] at h
  linarith only [h]

/-- **The energy identity** (Section 11), see the module docstring. -/
theorem stage3_energy_identity {U D K : Set (Vec d)} (hUo : IsOpen U) (hDo : IsOpen D)
    (hDU : D ⊆ U) (hKm : MeasurableSet K)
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
    (hK : ∀ᵐ x ∂volume.restrict (U ∩ K), Dvt x = 0) :
    ∫ x in U, vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x) =
      -∫ x in U \ K, vecDot (matVecMul (A x) (Vt x + DΨs x) - σ • F x) (Dvt x) := by
  classical
  have hMU : MeasurableSet U := hUo.measurableSet
  have hMD : MeasurableSet D := hDo.measurableSet
  have h1 : IsW10pIn 2 U Ψ DΨ :=
    stage3_isW10pIn_congr hΨ.2.2.2.2.2.2.1 (ae_of_all _ fun x => sub_zero _)
      (ae_of_all _ fun x => sub_zero _)
  have hvW : IsW10pIn 2 U (fun x => Ψ x - Ψs x) (fun x => DΨ x - DΨs x) := by
    refine stage3_isW10pIn_congr (IsotropicDrift.Foundations.PatchB.isW10pIn_comb h1 hΨs (-1))
      (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · simp [sub_eq_add_neg]
    · simp [sub_eq_add_neg]
  -- the equation of `Ψ` tested with `v` and with `ṽ`
  obtain ⟨hI1, hS1, hE1⟩ := stage3_dirichlet_test hΨ hvW
  obtain ⟨hI2, hS2, hE2⟩ := stage3_dirichlet_test hΨ hvt
  -- representatives
  obtain ⟨wv, hwv1, hwv2⟩ := IsotropicDrift.Foundations.PatchB.exists_h10_of_isW10pIn hvW
  obtain ⟨wt, hwt1, hwt2⟩ := IsotropicDrift.Foundations.PatchB.exists_h10_of_isW10pIn hvt
  obtain ⟨wD, hwD1, hwD2⟩ := IsotropicDrift.Foundations.PatchB.exists_h10_of_isW10pIn hvtD
  have hflv : IntegrableOn (fun x => vecDot (matVecMul (A x) (Vt x + DΨs x)) ((DΨ x - DΨs x))) U :=
    (hsolU wv).congr_fun_ae (hwv2.mono fun x hx => by simp only [hx])
  have hflt : IntegrableOn (fun x => vecDot (matVecMul (A x) (Vt x + DΨs x)) (Dvt x)) U :=
    (hsolU wt).congr_fun_ae (hwt2.mono fun x hx => by simp only [hx])
  obtain ⟨hFi, hFe⟩ := hF wt
  have hFi' : IntegrableOn (fun x => vecDot (σ • F x) (Dvt x)) U :=
    hFi.congr_fun_ae (hwt2.mono fun x hx => by simp only [hx])
  have hFe' : ∫ x in U, vecDot (σ • F x) (Dvt x) = ∫ x in U, a x * vt x := by
    have e1 : ∫ x in U, vecDot (σ • F x) (Dvt x) = ∫ x in U, vecDot (σ • F x) (wt.grad x) :=
      integral_congr_ae (hwt2.mono fun x hx => by simp only [hx])
    have e2 : ∫ x in U, a x * wt.toFun x = ∫ x in U, a x * vt x :=
      integral_congr_ae (hwt1.mono fun x hx => by simp only [hx])
    rw [e1, hFe, e2]
  -- Step (iii): the equation of `Ψ_#` on `D`
  have hD0 : ∫ x in D, vecDot (matVecMul (A x) (Vt x + DΨs x)) ((DΨ x - DΨs x) - Dvt x) = 0 := by
    obtain ⟨-, h⟩ := hsolD wD
    rw [← h]
    refine setIntegral_congr_ae hMD ?_
    filter_upwards [(ae_restrict_iff' hMD).mp hwD2] with x hx hxD
    simp only [hx hxD]
  have hsub : IntegrableOn (fun x => vecDot (matVecMul (A x) (Vt x + DΨs x)) ((DΨ x - DΨs x) - Dvt x)) U := by
    refine (hflv.sub hflt).congr_fun (fun x _ => ?_) hMU
    simp only [Pi.sub_apply, stage3_vecDot_sub_right]
  have hU0 : ∫ x in U, vecDot (matVecMul (A x) (Vt x + DΨs x)) ((DΨ x - DΨs x) - Dvt x) = 0 := by
    rw [stage3_setIntegral_of_ae_zero hMD hDU hsub, hD0]
    filter_upwards [hoff] with x hx
    rw [hx.2]
    simp [stage3_vecDot_zero_right]
  have hfl_eq : ∫ x in U, vecDot (matVecMul (A x) (Vt x + DΨs x)) ((DΨ x - DΨs x)) = ∫ x in U, vecDot (matVecMul (A x) (Vt x + DΨs x)) (Dvt x) := by
    have : ∫ x in U, vecDot (matVecMul (A x) (Vt x + DΨs x)) ((DΨ x - DΨs x) - Dvt x) =
        (∫ x in U, vecDot (matVecMul (A x) (Vt x + DΨs x)) ((DΨ x - DΨs x))) -
          ∫ x in U, vecDot (matVecMul (A x) (Vt x + DΨs x)) (Dvt x) := by
      rw [← integral_sub hflv hflt]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [stage3_vecDot_sub_right])
    linarith only [this, hU0]
  -- Step (iv): `a = 0` on `D` and `v = ṽ` off `D`
  have hav : IntegrableOn (fun x => a x * (Ψ x - Ψs x - vt x)) U := by
    refine (hS1.sub hS2).congr_fun (fun x _ => ?_) hMU
    simp only [Pi.sub_apply, mul_sub]
  have hav0 : ∫ x in U, a x * (Ψ x - Ψs x) = ∫ x in U, a x * vt x := by
    have h0 : ∫ x in U, a x * (Ψ x - Ψs x - vt x) = 0 := by
      rw [stage3_setIntegral_of_ae_zero hMD hDU hav]
      · refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [ha0] with x hx hxD
        rw [hx hxD, zero_mul]
      · filter_upwards [hoff] with x hx
        rw [hx.1]
        simp
    have : ∫ x in U, a x * (Ψ x - Ψs x - vt x) =
        (∫ x in U, a x * (Ψ x - Ψs x)) - ∫ x in U, a x * vt x := by
      rw [← integral_sub hS1 hS2]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [mul_sub])
    linarith only [this, h0]
  -- the energy density
  have hdens : ∀ x, vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x) =
      vecDot (matVecMul (A x) (DΨ x) + matVecMul (A x) (Vt x)) (DΨ x - DΨs x) -
        vecDot (matVecMul (A x) (Vt x + DΨs x)) (DΨ x - DΨs x) := by
    intro x
    rw [← stage3_vecDot_sub_left, stage3_matVecMul_sub, stage3_matVecMul_add]
    congr 1
    abel
  have hE : ∫ x in U, vecDot (matVecMul (A x) (DΨ x - DΨs x)) (DΨ x - DΨs x) =
      (∫ x in U, vecDot (matVecMul (A x) (DΨ x) + matVecMul (A x) (Vt x)) (DΨ x - DΨs x)) -
        ∫ x in U, vecDot (matVecMul (A x) (Vt x + DΨs x)) (DΨ x - DΨs x) := by
    rw [← integral_sub hI1 hflv]
    exact integral_congr_ae (ae_of_all _ hdens)
  -- the cut at `K`
  have hg : IntegrableOn (fun x => vecDot (matVecMul (A x) (Vt x + DΨs x) - σ • F x) (Dvt x)) U := by
    refine (hflt.sub hFi').congr_fun (fun x _ => ?_) hMU
    simp only [Pi.sub_apply, stage3_vecDot_sub_left]
  have hcut := integral_inter_add_sdiff hKm hg
  have hKz : ∫ x in U ∩ K, vecDot (matVecMul (A x) (Vt x + DΨs x) - σ • F x) (Dvt x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hK] with x hx
    simp only [hx, stage3_vecDot_zero_right, Pi.zero_apply]
  have hgU : ∫ x in U, vecDot (matVecMul (A x) (Vt x + DΨs x) - σ • F x) (Dvt x) =
      (∫ x in U, vecDot (matVecMul (A x) (Vt x + DΨs x)) (Dvt x)) -
        ∫ x in U, vecDot (σ • F x) (Dvt x) := by
    rw [← integral_sub hflt hFi']
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [stage3_vecDot_sub_left])
  rw [hE, hE1, hfl_eq, hav0, ← hFe']
  rw [hKz, zero_add] at hcut
  rw [hcut, hgU]
  ring

end IsotropicDrift.UpdateStage3
