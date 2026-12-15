/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.KitBumps
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The cell mass is determined by the data (Section 11)

The cell mass `Y_W` of `IsCellMass` is unique: it is `0` off the cell test, and on it the integrals
`∫ π_W ∇u_{W,k} · f_ν` agree because the cell solutions agree almost everywhere on `2W` and `π_W`
vanishes off `2W`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- `π_W` is supported in `2W`. -/
theorem partition_support {π : Vec d → ℝ} (hπ : PartitionSpec π) {H : ℝ} (hH : 0 < H)
    (xW x : Vec d) (hx : π (H⁻¹ • (x - xW)) ≠ 0) : x ∈ cube xW (2 * H) := by
  have h1 : H⁻¹ • (x - xW) ∈ tsupport π := subset_tsupport _ hx
  have h2 := hπ.2.2.1 h1
  intro i _
  have h3 := h2 i (mem_univ _)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mem_Ioo] at h3 ⊢
  have e0 : (0 : Vec d) i = 0 := rfl
  rw [e0] at h3
  obtain ⟨h4, h5⟩ := h3
  constructor
  · have : -(0.7 : ℝ) < H⁻¹ * (x i - xW i) := by linarith
    have h6 : -(H * 0.7) < x i - xW i := by
      have := mul_lt_mul_of_pos_left this hH
      rwa [← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul, mul_neg] at this
    linarith
  · have : H⁻¹ * (x i - xW i) < 0.7 := by linarith
    have h6 : x i - xW i < H * 0.7 := by
      have := mul_lt_mul_of_pos_left this hH
      rwa [← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul] at this
    linarith

/-- **Uniqueness of the cell mass**, given the almost-everywhere uniqueness of the cell
solutions on `2W`. -/
theorem isCellMass_unique (p : ConstructionParams d) (kit : Kit d) {π : Vec d → ℝ}
    (hπ : PartitionSpec π) (hkit : kit.partition = π) (n ν : ℕ) (Pm : Set (Vec d))
    (st : State d) (ω : Realization d) (f : Vec d → Vec d) (xW : Vec d)
    (hH : 0 < p.rShifted (n + 1))
    (hsolu : ∀ (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d) (u' : Vec d → ℝ)
      (Du' : Vec d → Vec d), IsCellSolution p kit n st ω xW j u Du →
      IsCellSolution p kit n st ω xW j u' Du' →
      Du =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] Du')
    {Y₁ Y₂ : Vec d} (h₁ : IsCellMass p kit n ν Pm st ω f xW Y₁)
    (h₂ : IsCellMass p kit n ν Pm st ω f xW Y₂) : Y₁ = Y₂ := by
  by_cases ht : (Disjoint (cube xW (2 * p.rShifted (n + 1))) Pm ∧
    ENNReal.ofReal (substepScale p n ν) *
        vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) f ≤
      ENNReal.ofReal (7 ^ d * substepD p n ν))
  · funext j
    obtain ⟨u₁, Du₁, hs₁, e₁⟩ := h₁.2 ht j
    obtain ⟨u₂, Du₂, hs₂, e₂⟩ := h₂.2 ht j
    rw [e₁, e₂]
    have hae := hsolu j u₁ Du₁ u₂ Du₂ hs₁ hs₂
    have hmeas : MeasurableSet (cube xW (2 * p.rShifted (n + 1))) :=
      (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
    have hae' := (ae_restrict_iff' hmeas).mp hae
    refine integral_congr_ae ?_
    filter_upwards [hae'] with x hx
    by_cases h0 : kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) = 0
    · simp [h0]
    · have hxc : x ∈ cube xW (2 * p.rShifted (n + 1)) := by
        rw [hkit] at h0
        exact partition_support hπ hH xW x h0
      rw [hx hxc]
  · have e1 := h₁.1 ht
    have e2 := h₂.1 ht
    rw [e1, e2]

end IsotropicDrift.UpdateD

end
