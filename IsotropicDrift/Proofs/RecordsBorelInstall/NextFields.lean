/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Foundations.MeasFields.Integrals
public import IsotropicDrift.Foundations.MeasFields.Basic
public import IsotropicDrift.Construction.Realization

/-!
# The installed pair has measurable local integrals (Section 13)

By `d.install` the installed pair satisfies `ρ_t = g_all ρ'_t` and `h_t = g_all h'_t + h^add_all`
almost everywhere, for the witnesses of the relation `InstallRel`.  If `g_all` and `h^add_all`
have jointly measurable versions valid for every family of witnesses, and the updated pair
`(ρ'_t, h'_t)` has jointly measurable versions, the local integrals `∫_E (ρ_t, h_t)` over bounded
Borel sets `E` are measurable functions of the parameter.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields PDE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **The installed pair has measurable local integrals**, from versions of `g_all`, `h^add_all`
and the updated pair. -/
theorem measurable_integral_installed (kit : Kit d) (n : ℕ) (c : Ω → RepairCtx d)
    (next : Ω → FieldPair d) (hnext : ∀ ω, (c ω).InstallRel kit n (next ω))
    (hG : ∃ G : Ω × Vec d → ℝ, Measurable G ∧ ∀ ω, ∀ w : GroupBall d → InstallWitness d,
      (∀ γ ∈ (c ω).admitted n, (c ω).IsWitness n γ (w γ)) →
        ∀ᵐ x ∂(volume : Measure (Vec d)), G (ω, x) = (c ω).gAll n w x)
    (hH : ∃ H : Ω × Vec d → Mat d, Measurable H ∧ ∀ ω, ∀ w : GroupBall d → InstallWitness d,
      (∀ γ ∈ (c ω).admitted n, (c ω).IsWitness n γ (w γ)) →
        ∀ᵐ x ∂(volume : Measure (Vec d)), H (ω, x) = (c ω).hAddAll kit n w x)
    (hρ : HasMeasVersion volume (fun ω x => ((c ω).upd n).rho x))
    (hh : HasMeasVersion volume (fun ω x => ((c ω).upd n).h x))
    (E : Set (Vec d)) (o : Option (Fin d × Fin d)) :
    Measurable fun ω => ∫ x in E, (next ω).values x o := by
  obtain ⟨G, hGm, hGw⟩ := hG
  obtain ⟨H, hHm, hHw⟩ := hH
  obtain ⟨R, hRm, hRw⟩ := hρ
  obtain ⟨Q, hQm, hQw⟩ := hh
  -- the jointly measurable integrand
  let Φ : Ω × Vec d → ℝ := fun q => match o with
    | none => G q * R q
    | some (i, j) => G q * Q q i j + H q i j
  have hΦ : Measurable Φ := by
    cases o with
    | none => exact hGm.mul hRm
    | some ij =>
      exact (hGm.mul ((measurable_pi_apply ij.2).comp ((measurable_pi_apply ij.1).comp hQm))).add
        ((measurable_pi_apply ij.2).comp ((measurable_pi_apply ij.1).comp hHm))
  have hint : ∀ ω, ∫ x in E, (next ω).values x o = ∫ x in E, Φ (ω, x) := by
    intro ω
    obtain ⟨-, w, hw, hρω, hhω⟩ := hnext ω
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hGw ω w hw, hHw ω w hw, hRw ω, hQw ω, hρω, hhω] with x h1 h2 h3 h4 h5 h6
    cases o with
    | none => simp only [FieldPair.values, Φ, h5, h1, h3]
    | some ij =>
      simp only [FieldPair.values, Φ, h6, h1, h2, h4]
      rfl
  simp only [hint]
  exact (hΦ.stronglyMeasurable.integral_prod_right' (ν := volume.restrict E)).measurable

end IsotropicDrift.Proofs.RecordsBorelInstall

end
