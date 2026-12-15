/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments1.LastHitConcrete
public import IsotropicDrift.Proofs.Moments1.StageBridge
import IsotropicDrift.Proofs.Moments1.ScaleSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The density moment from the last-hit argument (Section 14)

`last_hit_density_moment`: Step 1 of the proof of `p.moments`, from the stage data
(`χ_j`, `g_j`, `ρ_j = χ_j g_j ρ_{j-1}`), `l.contact` and (e.mom.chain), to the conclusion
`E[sup ρ^Υ + sup ρ^{-Υ}] ≤ 4 · 2^Υ` of the statement `moments`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem sup_osc_one {X : Type*} {S : Set X} (hS : S.Nonempty) :
    Moments1.sup_osc S (fun _ => (1 : ℝ)) = 1 := by
  unfold Moments1.sup_osc
  obtain ⟨x, hx⟩ := hS
  apply le_antisymm
  · exact iSup₂_le fun y _ => by simp
  · exact le_iSup₂_of_le x hx (by simp)

/-- Step 1 of the proof of `p.moments` (Section 14) for `t` and the cube at `z`.

Printed inputs: `hcontact` is `l.contact`, `hchain` is (e.mom.chain), `hEW` is
`E_j ⊆ 𝒲_j(z)` (`core_hit_subset_contact`), `hχ`/`hlsum` are `∑ ‖log χ_j‖_∞ < log 2`
(`chi_log_sum`), `hgbd` is `(g_all^{(j)})^{±1} ≤ H₀^{N_core}` off `E_j` (`unit_factor_bound`),
`hrel` is `ρ_j = χ_j g_all^{(j)} ρ_{j-1}`, and `h120`, `hR1` are `Υδ₁ ≥ 120` (from `Υδ ≥ 4·10⁵ d`) and `2^{Υ+1} ≤ r_0^{Υδ₁/100}` (Section 14). -/
theorem last_hit_density_moment {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Realization d) (z : Fin d → ℤ) (t : ℕ)
    (hΥ : 0 < (p.K.upsilon p.α : ℝ)) (hH : 0 ≤ 2 * p.K.cShell)
    (hρpos : ∀ j, j ≤ t → ∀ ω x, 0 < (run.state j (X ω)).fields.rho x)
    (hρ0 : ∀ ω x, (run.state 0 (X ω)).fields.rho x = 1)
    (hMmeas : ∀ j ∈ Finset.Icc 9 t, AEMeasurable (fun ω => Moments1.sup_osc
      (closure (cube (latticePoint z) 1)) (fun x => (run.state j (X ω)).fields.rho x)) P)
    (hEmeas : ∀ j ∈ Finset.Icc 9 t, NullMeasurableSet (X ⁻¹' coreHitEvent p kit run j z) P)
    (hNmeas : ∀ j ∈ Finset.Icc 9 t, AEMeasurable (fun ω => contactCores p kit run j z (X ω)) P)
    (hWmeas : ∀ j ∈ Finset.Icc 9 t, NullMeasurableSet (X ⁻¹' contactEvent p kit run j z) P)
    (hEW : ∀ j ∈ Finset.Icc 9 t, coreHitEvent p kit run j z ⊆ contactEvent p kit run j z)
    (hcontact : ∀ j : ℕ, 9 ≤ j → j ≤ t → ∀ q : ℝ, (p.K.upsilon p.α : ℝ) ≤ q →
      q ≤ 100 * (j + 1 : ℝ) ^ 2 * p.K.upsilon p.α →
        ∫⁻ ω, (X ⁻¹' contactEvent p kit run j z).indicator
          (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
            (q * (contactCores p kit run j z (X ω) : ℝ)))) ω ∂P ≤
          ENNReal.ofReal (2 * p.S.r (j - 9) ^
            (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))))
    (hchain : ∀ b ∈ Finset.Icc 9 t, ∃ Y : Ω → ℝ≥0∞, AEMeasurable Y P ∧
      (∀ ω, (X ⁻¹' coreHitEvent p kit run b z).indicator
          (fun ω => Moments1.sup_osc (closure (cube (latticePoint z) 1))
            (fun x => (run.state b (X ω)).fields.rho x) ^ (p.K.upsilon p.α : ℝ)) ω ≤
        (2 : ℝ≥0∞) ^ (p.K.upsilon p.α : ℝ) * ENNReal.ofReal ((2 * p.K.cShell) ^
          ((p.K.upsilon p.α : ℝ) * (contactCores p kit run b z (X ω) : ℝ))) * Y ω) ∧
      (∫⁻ ω, Y ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (p.S.r (b - 9) ^ ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8)))
    (χ g : ℕ → Ω → PDE.Vec d → ℝ) (l : ℕ → ℝ)
    (hχ : ∀ j, 1 ≤ j → j ≤ t → ∀ ω, ∀ x ∈ closure (cube (latticePoint z) 1),
      0 < χ j ω x ∧ |Real.log (χ j ω x)| ≤ l j)
    (hlsum : ∀ b, ∑ j ∈ Finset.Ioc b t, l j ≤ Real.log 2)
    (hg9 : ∀ j, j < 9 → ∀ ω, ∀ x ∈ closure (cube (latticePoint z) 1), g j ω x = 1)
    (hgbd : ∀ j, 9 ≤ j → j ≤ t → ∀ ω, X ω ∉ coreHitEvent p kit run j z →
      ∀ x ∈ closure (cube (latticePoint z) 1), 0 < g j ω x ∧
        g j ω x ≤ (2 * p.K.cShell) ^ contactCores p kit run j z (X ω) ∧
        (g j ω x)⁻¹ ≤ (2 * p.K.cShell) ^ contactCores p kit run j z (X ω))
    (hrel : ∀ j, 1 ≤ j → j ≤ t → ∀ ω, ∀ x ∈ closure (cube (latticePoint z) 1),
      (run.state j (X ω)).fields.rho x =
        χ j ω x * g j ω x * (run.state (j - 1) (X ω)).fields.rho x)
    (h120 : 120 ≤ (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α)
    (hR1 : (2 : ℝ) ^ (p.K.upsilon p.α + 1) ≤
      p.S.r 0 ^ ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 100)) :
    densityMomentAt P (fun ω => (run.state t (X ω)).fields.rho) (p.K.upsilon p.α) z ≤
      ENNReal.ofReal (4 * 2 ^ (p.K.upsilon p.α : ℝ)) := by
  set S : Set (PDE.Vec d) := closure (cube (latticePoint z) 1) with hS
  have hSne : S.Nonempty := ⟨latticePoint z, subset_closure (by
    intro i _
    constructor <;> simp only [latticePoint] <;> linarith)⟩
  let M : ℕ → Ω → ℝ≥0∞ := fun j ω =>
    Moments1.sup_osc S (fun x => (run.state j (X ω)).fields.rho x)
  have hM0 : ∀ ω, M 0 ω = 1 := fun ω => by
    simp only [M]
    rw [show (fun x => (run.state 0 (X ω)).fields.rho x) = fun _ => (1 : ℝ) from
      funext (hρ0 ω)]
    exact sup_osc_one hSne
  have hstep : ∀ ω, M t ω ≤ 2 * M (lastHitDate p kit run t z (X ω)) ω *
      ∏ j ∈ (Finset.Icc 9 t).filter (lastHitDate p kit run t z (X ω) < ·),
        lastHitZ p kit run j z (X ω) := fun ω =>
    stage_product_bound (S := S) (p := p) (kit := kit) (run := run) z t (X ω)
      (fun j x => (run.state j (X ω)).fields.rho x) (fun j x => χ j ω x) (fun j x => g j ω x) l
      (fun j hj x _ => hρpos j hj ω x) (fun j h1 h2 x hx => hχ j h1 h2 ω x hx)
      (fun j hj x hx => hg9 j hj ω x hx) (fun j h1 h2 hn x hx => hgbd j h1 h2 ω hn x hx)
      (fun j h1 h2 x hx => hrel j h1 h2 ω x hx) hlsum
  have hmain := last_hit_moment (p := p) (kit := kit) (run := run) P X z t hΥ hH M hM0 hMmeas
    hEmeas hNmeas hWmeas hEW hcontact hstep hchain (moments_scale_small h120 t)
    (moments_scale_sum h120 hR1 t)
  refine (densityMomentAt_le_lintegral_two_mul P _ _ z (fun ω x => hρpos t le_rfl ω x)).trans ?_
  exact hmain

end IsotropicDrift.Construction

end
