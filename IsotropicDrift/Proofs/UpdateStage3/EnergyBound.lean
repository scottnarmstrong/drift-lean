/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateStage3.CauchySchwarz
import IsotropicDrift.Proofs.UpdateStage3.Algebra
import IsotropicDrift.Proofs.UpdateStage3.Norms

/-!
# Stage 3: the integral of the splitting of the integrand against `∇ṽ` (Section 11)

The integrand of the energy identity splits on `E_c = U ∖ K` as `Σ_W G_W + J + T₃`
(cell fluxes, the term with `𝐀 - σ_n Id`, and the remaining terms).  Against `∇ṽ`, which vanishes
on `K ∩ U`, the cell fluxes pair as over `2W`, the others by Cauchy–Schwarz:

`|∫_{U∖K} G·∇ṽ| ≤ (F_c + ρ₁ + ρ₂) ‖∇ṽ‖_{L²(U)}`.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- The pairing of the three parts of the integrand with `∇ṽ`. -/
theorem stage3_energy_bound {ι : Type*} (s : Finset ι) {U K : Set (Vec d)}
    (hUm : MeasurableSet U) (hKm : MeasurableSet K) (vt : H10Function U) {Dvt : Vec d → Vec d}
    (hDvt : ∀ᵐ x ∂volume.restrict U, Dvt x = vt.grad x)
    (hK : ∀ᵐ x ∂volume.restrict (U ∩ K), Dvt x = 0)
    {G J T3 : Vec d → Vec d} (Gc : ι → Vec d → Vec d)
    (hdec : ∀ᵐ x ∂volume.restrict (U \ K), G x = ∑ k ∈ s, Gc k x + J x + T3 x)
    (xW : ι → Vec d) {H : ℝ} (hcubeU : ∀ k ∈ s, cube (xW k) (2 * H) ⊆ U)
    (hGc2 : ∀ k ∈ s, VecMemLp 2 U (Gc k))
    (hGc0 : ∀ k ∈ s, ∀ x, x ∉ cube (xW k) (2 * H) → Gc k x = 0)
    (hJ2 : VecMemLp 2 (U \ K) J) (hT2 : VecMemLp 2 (U \ K) T3) {ρ1 ρ2 Fc : ℝ}
    (hJb : ∫ x in U \ K, vecNormSq (J x) ≤ ρ1 ^ 2)
    (hTb : ∫ x in U \ K, vecNormSq (T3 x) ≤ ρ2 ^ 2) (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    (hflux : |∑ k ∈ s, ∫ x in cube (xW k) (2 * H), vecDot (Gc k x) (vt.grad x)| ≤
      Fc * Real.sqrt (∫ x in U, vecNormSq (vt.grad x))) :
    |∫ x in U \ K, vecDot (G x) (Dvt x)| ≤
      (Fc + ρ1 + ρ2) * Real.sqrt (∫ x in U, vecNormSq (vt.grad x)) := by
  classical
  have hUK : U \ K ⊆ U := sdiff_subset
  have hUKm : MeasurableSet (U \ K) := hUm.diff hKm
  have hvg : VecMemLp 2 U vt.grad := fun i => vt.gradMemL2 i
  have hvgK : VecMemLp 2 (U \ K) vt.grad := fun i =>
    (hvg i).mono_measure (Measure.restrict_mono_set volume hUK)
  have hDK : ∀ᵐ x ∂volume.restrict (U \ K), Dvt x = vt.grad x :=
    ae_restrict_of_ae_restrict_of_subset hUK hDvt
  have hDL : VecMemLp 2 (U \ K) Dvt := fun i =>
    (hvgK i).ae_eq (hDK.mono fun x hx => by simp only [hx])
  have hGcK : ∀ k ∈ s, VecMemLp 2 (U \ K) (Gc k) := fun k hk i =>
    ((hGc2 k hk) i).mono_measure (Measure.restrict_mono_set volume hUK)
  set E : ℝ := ∫ x in U, vecNormSq (vt.grad x) with hE
  have hE0 : 0 ≤ E := integral_nonneg fun x => vecNormSq_nonneg _
  have hEK : ∫ x in U \ K, vecNormSq (Dvt x) ≤ E := by
    have h1 : ∫ x in U \ K, vecNormSq (Dvt x) = ∫ x in U \ K, vecNormSq (vt.grad x) :=
      integral_congr_ae (hDK.mono fun x hx => by simp only [hx])
    rw [h1]
    exact setIntegral_mono_set (stage3_integrableOn_vecNormSq hvg)
      (ae_of_all _ fun x => vecNormSq_nonneg _) (ae_of_all _ hUK)
  -- the splitting
  have hsplit : ∫ x in U \ K, vecDot (G x) (Dvt x) =
      (∑ k ∈ s, ∫ x in U \ K, vecDot (Gc k x) (Dvt x)) + (∫ x in U \ K, vecDot (J x) (Dvt x)) +
        (∫ x in U \ K, vecDot (T3 x) (Dvt x)) := by
    have e1 : ∫ x in U \ K, vecDot (G x) (Dvt x) =
        ∫ x in U \ K, ((∑ k ∈ s, vecDot (Gc k x) (Dvt x)) + vecDot (J x) (Dvt x) +
          vecDot (T3 x) (Dvt x)) := by
      refine integral_congr_ae (hdec.mono fun x hx => ?_)
      dsimp only
      rw [hx, stage3_vecDot_add_left, stage3_vecDot_add_left, stage3_vecDot_sum_left]
    rw [e1]
    have i1 : ∀ k ∈ s, IntegrableOn (fun x => vecDot (Gc k x) (Dvt x)) (U \ K) := fun k hk =>
      stage3_integrableOn_vecDot (hGcK k hk) hDL
    have i2 := stage3_integrableOn_vecDot hJ2 hDL
    have i3 := stage3_integrableOn_vecDot hT2 hDL
    have iA : IntegrableOn (fun x => ∑ k ∈ s, vecDot (Gc k x) (Dvt x)) (U \ K) :=
      integrable_finsetSum _ i1
    have i12 : IntegrableOn (fun x => (∑ k ∈ s, vecDot (Gc k x) (Dvt x)) +
        vecDot (J x) (Dvt x)) (U \ K) := iA.add i2
    have e1 := integral_add (μ := volume.restrict (U \ K)) i12 i3
    have e2 := integral_add (μ := volume.restrict (U \ K)) iA i2
    have e3 := integral_finsetSum s i1
    linarith only [e1, e2, e3]
  -- the cell terms
  have hcell : ∀ k ∈ s, ∫ x in U \ K, vecDot (Gc k x) (Dvt x) =
      ∫ x in cube (xW k) (2 * H), vecDot (Gc k x) (vt.grad x) := by
    intro k hk
    have hg : ∫ x in U \ K, vecDot (Gc k x) (Dvt x) = ∫ x in U, vecDot (Gc k x) (Dvt x) := by
      refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hUm.nullMeasurableSet hUK ?_).symm
      have h0 := (ae_restrict_iff' (hUm.inter hKm)).mp hK
      refine h0.mono fun x hx hxm => ?_
      have hxm' : x ∈ U ∩ K := by
        refine ⟨hxm.1, ?_⟩
        by_contra hk
        exact hxm.2 ⟨hxm.1, hk⟩
      rw [hx hxm', stage3_vecDot_zero_right]
    have hg2 : ∫ x in cube (xW k) (2 * H), vecDot (Gc k x) (vt.grad x) =
        ∫ x in U, vecDot (Gc k x) (vt.grad x) := by
      refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hUm.nullMeasurableSet
        (hcubeU k hk) (ae_of_all _ fun x hx => ?_)).symm
      rw [hGc0 k hk x hx.2, stage3_vecDot_zero_left]
    rw [hg, hg2]
    exact integral_congr_ae (hDvt.mono fun x hx => by simp only [hx])
  -- Cauchy–Schwarz for the other two
  have hcsJ := stage3_cs hJ2 hDL
  have hcsT := stage3_cs hT2 hDL
  have hsJ : Real.sqrt (∫ x in U \ K, vecNormSq (J x)) ≤ ρ1 := by
    calc _ ≤ Real.sqrt (ρ1 ^ 2) := Real.sqrt_le_sqrt hJb
      _ = ρ1 := Real.sqrt_sq hρ1
  have hsT : Real.sqrt (∫ x in U \ K, vecNormSq (T3 x)) ≤ ρ2 := by
    calc _ ≤ Real.sqrt (ρ2 ^ 2) := Real.sqrt_le_sqrt hTb
      _ = ρ2 := Real.sqrt_sq hρ2
  have hsD : Real.sqrt (∫ x in U \ K, vecNormSq (Dvt x)) ≤ Real.sqrt E := Real.sqrt_le_sqrt hEK
  have hsD0 := Real.sqrt_nonneg (∫ x in U \ K, vecNormSq (Dvt x))
  have hJ' : |∫ x in U \ K, vecDot (J x) (Dvt x)| ≤ ρ1 * Real.sqrt E :=
    hcsJ.trans (mul_le_mul hsJ hsD hsD0 hρ1)
  have hT' : |(∫ x in U \ K, vecDot (T3 x) (Dvt x))| ≤ ρ2 * Real.sqrt E :=
    hcsT.trans (mul_le_mul hsT hsD hsD0 hρ2)
  have key : ∫ x in U \ K, vecDot (G x) (Dvt x) =
      (∑ k ∈ s, ∫ x in cube (xW k) (2 * H), vecDot (Gc k x) (vt.grad x)) +
        (∫ x in U \ K, vecDot (J x) (Dvt x)) + (∫ x in U \ K, vecDot (T3 x) (Dvt x)) := by
    rw [hsplit, Finset.sum_congr rfl hcell]
  rw [key]
  have a1 := abs_add_le ((∑ k ∈ s, ∫ x in cube (xW k) (2 * H), vecDot (Gc k x) (vt.grad x)) +
    ∫ x in U \ K, vecDot (J x) (Dvt x)) (∫ x in U \ K, vecDot (T3 x) (Dvt x))
  have a2 := abs_add_le (∑ k ∈ s, ∫ x in cube (xW k) (2 * H), vecDot (Gc k x) (vt.grad x))
    (∫ x in U \ K, vecDot (J x) (Dvt x))
  have a3 : |(∑ k ∈ s, ∫ x in cube (xW k) (2 * H), vecDot (Gc k x) (vt.grad x)) +
      (∫ x in U \ K, vecDot (J x) (Dvt x)) + (∫ x in U \ K, vecDot (T3 x) (Dvt x))| ≤
      Fc * Real.sqrt E + ρ1 * Real.sqrt E + ρ2 * Real.sqrt E :=
    a1.trans (add_le_add (a2.trans (add_le_add hflux hJ')) hT')
  calc _ ≤ _ := a3
    _ = _ := by ring

end IsotropicDrift.UpdateStage3
