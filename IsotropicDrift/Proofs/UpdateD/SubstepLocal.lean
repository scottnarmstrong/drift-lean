/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.Locality
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Proofs.UpdateConcentration.ColoredHoeffding

/-!
# The substep test is local (Section 11, "by (iii) the test is a Borel function of `ω_{m_n}`
on `z + 58 T □₀`")

If the cell masses `Y_W` are measurable for the windows `W_k` of their cells and unique, the event
`𝒯^sub_{n,ν}(z)` is the finite intersection, over the weight families, of the events
`|Σ_W a_W · Y_W| ≤ r^{0.99δ₁} l^{-1/2} d_ν`, and is measurable for any window that contains the
windows of the cells carrying a nonzero weight.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- **The substep test is measurable in a window containing the windows of its cells.** -/
theorem substep_event_local (p : ConstructionParams d) (kit : Kit d) (n ν : ℕ) (z : Fin d → ℤ)
    {Lam : ℝ} (m : ℕ) (W : Set (Vec d)) (D : ℝ)
    (Pm : Realization d → Set (Vec d)) (st : Realization d → State d)
    (f : Realization d → Vec d → Vec d)
    (Yh : (Fin d → ℤ) → RealSpace d Lam → Vec d)
    (hYh1 : ∀ k (ω : RealSpace d Lam), IsCellMass p kit n ν (Pm ω.1) (st ω.1) ω.1 (f ω.1)
      (cellCenter p n z k) (Yh k ω))
    (hYh2 : ∀ k, Measurable[realSigmaOn Lam m (cube (cellCenter p n z k) (0.4 * D))] (Yh k))
    (huniq : ∀ k (ω : RealSpace d Lam) (Y₁ Y₂ : Vec d),
      IsCellMass p kit n ν (Pm ω.1) (st ω.1) ω.1 (f ω.1) (cellCenter p n z k) Y₁ →
      IsCellMass p kit n ν (Pm ω.1) (st ω.1) ω.1 (f ω.1) (cellCenter p n z k) Y₂ → Y₁ = Y₂)
    (hfin : {a | IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a}.Finite)
    (hsupp : ∀ a, (IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a) →
      {k | a k ≠ 0}.Finite)
    (hwin : ∀ a, (IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a) → ∀ k, a k ≠ 0 →
      cube (cellCenter p n z k) (0.4 * D) ⊆ W) :
    MeasurableSet[realSigmaOn Lam m W]
      {ω : RealSpace d Lam | substepTest p kit n ν (Pm ω.1) (st ω.1) ω.1 (f ω.1) z} := by
  classical
  let _ : MeasurableSpace (RealSpace d Lam) := realSigmaOn Lam m W
  let fam : Set ((Fin d → ℤ) → Vec d) :=
    {a | IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a}
  let B : ℝ := p.S.r n ^ (0.99 * p.K.delta1 p.α) * substepRatio p n ν ^ (-(1 / 2 : ℝ)) *
    substepD p n ν
  let supp : ((Fin d → ℤ) → Vec d) → Finset (Fin d → ℤ) := fun a =>
    if h : {k | a k ≠ 0}.Finite then h.toFinset else ∅
  have hsuppmem : ∀ a ∈ fam, ∀ k, a k ≠ 0 → k ∈ supp a := by
    intro a ha k hk
    have h := hsupp a ha
    simp only [supp, h, dite_true, Set.Finite.mem_toFinset]
    exact hk
  have hsuppne : ∀ a ∈ fam, ∀ k ∈ supp a, a k ≠ 0 := by
    intro a ha k hk
    have h := hsupp a ha
    simp only [supp, h, dite_true, Set.Finite.mem_toFinset] at hk
    exact hk
  have hfs : ∀ (a : (Fin d → ℤ) → Vec d) (Y : (Fin d → ℤ) → Vec d), a ∈ fam →
      ∑ᶠ k, vecDot (a k) (Y k) = ∑ k ∈ supp a, vecDot (a k) (Y k) := by
    intro a Y ha
    refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
    rw [Function.mem_support] at hk
    refine Finset.mem_coe.mpr (hsuppmem a ha k fun h0 => hk ?_)
    simp [h0, vecDot]
  have hset : {ω : RealSpace d Lam | substepTest p kit n ν (Pm ω.1) (st ω.1) ω.1 (f ω.1) z} =
      ⋂ a ∈ hfin.toFinset, {ω : RealSpace d Lam |
        |∑ k ∈ supp a, vecDot (a k) (Yh k ω)| ≤ B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨Y, hY, hw⟩ a ha
      have hYeq : Y = fun k => Yh k ω :=
        funext fun k => huniq k ω _ _ (hY k) (hYh1 k ω)
      have := hw a ha
      rw [hfs a Y ha, hYeq] at this
      exact this
    · intro h
      refine ⟨fun k => Yh k ω, fun k => hYh1 k ω, fun a ha => ?_⟩
      rw [hfs a _ ha]
      exact h a ha
  rw [hset]
  refine Finset.measurableSet_biInter _ fun a ha => ?_
  have haf : a ∈ fam := hfin.mem_toFinset.mp ha
  have hmeas : Measurable fun ω : RealSpace d Lam => ∑ k ∈ supp a, vecDot (a k) (Yh k ω) := by
    refine Finset.measurable_fun_sum _ fun k hk => ?_
    have hk0 := hsuppne a haf k hk
    have hle : realSigmaOn Lam m (cube (cellCenter p n z k) (0.4 * D)) ≤ realSigmaOn Lam m W :=
      realSigmaOn_mono_region (hwin a haf k hk0)
    exact (UpdateConcentration.measurable_vecDot_left (a k)).comp
      ((hYh2 k).mono hle le_rfl)
  exact measurableSet_le (continuous_abs.measurable.comp hmeas) measurable_const

end IsotropicDrift.UpdateD

end
