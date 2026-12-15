/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments1.MomentsLastHit
import IsotropicDrift.Proofs.Moments1.LastHitMoment
import IsotropicDrift.Proofs.Moments1.ScaleSums
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The last-hit moment bound with `E_j ⊆ 𝒲_j` along the environment (Section 14)

`last_hit_moment` and `last_hit_density_moment` (Moments1) require `E_j ⊆ 𝒲_j(z)` as an inclusion of
sets of realizations, and (e.mom.chain) at every point of `Ω`. The geometry behind the inclusion
(`core_hit_subset_contact`) needs the hierarchy clause (ii) of the new labels of *every*
realization, whereas the construction proves (H2) only on the realization space, which the
environment meets almost surely. The proofs of the two theorems are repeated here with `hEW` and the
inequality of `hchain` required only almost surely (`P`-a.e. `ω`, at the points `X ω`): on the exceptional
null set the random variables `G_k`, `Y_k` of the Hölder step are redefined as `⊤`, which changes none
of their integrals. The conclusions and all other hypotheses are unchanged.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem lastHitDate_spec_along {p : ConstructionParams d} {kit : Kit d} {run : Run d} {t : ℕ}
    {z : Fin d → ℤ} (ω : Realization d) :
    lastHitDate p kit run t z ω = 0 ∨
      (lastHitDate p kit run t z ω ∈ Icc 9 t ∧
        ω ∈ coreHitEvent p kit run (lastHitDate p kit run t z ω) z) := by
  classical
  by_cases h0 : lastHitDate p kit run t z ω = 0
  · exact Or.inl h0
  · right
    have hex : ∃ m, m ≤ t ∧ ω ∈ coreHitEvent p kit run m z := by
      by_contra hne
      push Not at hne
      apply h0
      unfold lastHitDate
      rw [Nat.findGreatest_eq_zero_iff]
      intro k _ hk
      exact hne k hk
    obtain ⟨m, hm, hmE⟩ := hex
    have hspec := Nat.findGreatest_spec (P := fun j => ω ∈ coreHitEvent p kit run j z) hm hmE
    have hle := Nat.findGreatest_le (P := fun j => ω ∈ coreHitEvent p kit run j z) (n := t)
    exact ⟨mem_Icc.mpr ⟨hspec.1, hle⟩, hspec⟩

private theorem r_nonneg_along (p : ConstructionParams d) (s : ℕ) : 0 ≤ p.S.r s := by
  unfold ScaleParameters.r; positivity

/-- **(e.mom.last)** with the Hölder argument (Section 14): `E[2 M_t^Υ] ≤ 4 · 2^Υ`, as
`last_hit_moment` but with `hEW` and the inequality of `hchain` required only almost surely.

Hypotheses: `hcontact` is `l.contact` (statement `contact`, Section 14) written out for the dates
`9 ≤ j ≤ t`; `hchain` is (e.mom.chain) as printed (Section 14); `hstep` is `M_t ≤ 2 M_b ∏_{b<j≤t} Z_j`
(Section 14); `hEW` is `E_j ⊆ 𝒲_j` (`core_hit_subset_contact`); `hsmall` and `hsum` are the scale
inequalities `exp (2 ∑ r_s^{-Υδ₁/2}) ≤ 1 + 10⁻³` (Section 14) and `∑_b ≤ 1/2` (Section 14). -/
theorem last_hit_moment_along {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Realization d) (z : Fin d → ℤ) (t : ℕ)
    (hΥ : 0 < (p.K.upsilon p.α : ℝ)) (hH : 0 ≤ 2 * p.K.cShell)
    (M : ℕ → Ω → ℝ≥0∞) (hM0 : ∀ ω, M 0 ω = 1) (hMmeas : ∀ j ∈ Finset.Icc 9 t, AEMeasurable (M j) P)
    (hEmeas : ∀ j ∈ Finset.Icc 9 t, NullMeasurableSet (X ⁻¹' coreHitEvent p kit run j z) P)
    (hNmeas : ∀ j ∈ Finset.Icc 9 t, AEMeasurable (fun ω => contactCores p kit run j z (X ω)) P)
    (hWmeas : ∀ j ∈ Finset.Icc 9 t, NullMeasurableSet (X ⁻¹' contactEvent p kit run j z) P)
    (hEW : ∀ j ∈ Finset.Icc 9 t, ∀ᵐ ω ∂P, X ω ∈ coreHitEvent p kit run j z →
      X ω ∈ contactEvent p kit run j z)
    (hcontact : ∀ j : ℕ, 9 ≤ j → j ≤ t → ∀ q : ℝ, (p.K.upsilon p.α : ℝ) ≤ q →
      q ≤ 100 * (j + 1 : ℝ) ^ 2 * p.K.upsilon p.α →
        ∫⁻ ω, (X ⁻¹' contactEvent p kit run j z).indicator
          (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
            (q * (contactCores p kit run j z (X ω) : ℝ)))) ω ∂P ≤
          ENNReal.ofReal (2 * p.S.r (j - 9) ^
            (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))))
    (hstep : ∀ ω, M t ω ≤ 2 * M (lastHitDate p kit run t z (X ω)) ω *
      ∏ j ∈ (Finset.Icc 9 t).filter (lastHitDate p kit run t z (X ω) < ·),
        lastHitZ p kit run j z (X ω))
    (hchain : ∀ b ∈ Finset.Icc 9 t, ∃ Y : Ω → ℝ≥0∞, AEMeasurable Y P ∧
      (∀ᵐ ω ∂P, (X ⁻¹' coreHitEvent p kit run b z).indicator
          (fun ω => M b ω ^ (p.K.upsilon p.α : ℝ)) ω ≤
        (2 : ℝ≥0∞) ^ (p.K.upsilon p.α : ℝ) * ENNReal.ofReal ((2 * p.K.cShell) ^
          ((p.K.upsilon p.α : ℝ) * (contactCores p kit run b z (X ω) : ℝ))) * Y ω) ∧
      (∫⁻ ω, Y ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (p.S.r (b - 9) ^ ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8)))
    (hsmall : Real.exp (∑ j ∈ Finset.Icc 9 t, 2 * p.S.r (j - 9) ^
        (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) ≤ 1 + 1 / 1000)
    (hsum : ∑ k ∈ Finset.Icc 9 t, 2 ^ (p.K.upsilon p.α : ℝ) *
        p.S.r (k - 9) ^ ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8) *
        (2 * p.S.r (k - 9) ^ (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) ^ (7 / 16 : ℝ) *
        (1 + 1 / 1000) ≤ 1 / 2) :
    ∫⁻ ω, 2 * M t ω ^ (p.K.upsilon p.α : ℝ) ∂P ≤
      ENNReal.ofReal (4 * 2 ^ (p.K.upsilon p.α : ℝ)) := by
  classical
  set Υ : ℝ := (p.K.upsilon p.α : ℝ) with hΥdef
  set δ : ℝ := p.K.delta1 p.α with hδdef
  choose! Y0 hY0meas hY0hit hY0int using hchain
  let Z : ℕ → Ω → ℝ≥0∞ := fun j ω => lastHitZ p kit run j z (X ω)
  let E : ℕ → Set Ω := fun j => X ⁻¹' coreHitEvent p kit run j z
  let b : Ω → ℕ := fun ω => lastHitDate p kit run t z (X ω)
  let G0 : ℕ → Ω → ℝ≥0∞ := fun k => (X ⁻¹' contactEvent p kit run k z).indicator
    (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
      ((16 / 7 * Υ) * (contactCores p kit run k z (X ω) : ℝ))))
  have hZmeas : ∀ j ∈ Finset.Icc 9 t, AEMeasurable (Z j) P := by
    intro j hj
    have hN := hNmeas j hj
    have hf : AEMeasurable (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^ contactCores p kit run j z (X ω))) P :=
      (measurable_from_nat (f := fun n : ℕ => ENNReal.ofReal ((2 * p.K.cShell) ^ n))).comp_aemeasurable hN
    classical
    have hZeq : Z j = fun ω => (X ⁻¹' coreHitEvent p kit run j z).indicator (fun _ => (1 : ℝ≥0∞)) ω +
        (X ⁻¹' coreHitEvent p kit run j z)ᶜ.indicator
          (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^ contactCores p kit run j z (X ω))) ω := by
      funext ω
      by_cases hmem : ω ∈ X ⁻¹' coreHitEvent p kit run j z
      · have h' : X ω ∈ coreHitEvent p kit run j z := hmem
        simp [Z, lastHitZ, h']
      · have h' : X ω ∉ coreHitEvent p kit run j z := hmem
        simp [Z, lastHitZ, h']
    rw [hZeq]
    exact (aemeasurable_const.indicator₀ (hEmeas j hj)).add (hf.indicator₀ (hEmeas j hj).compl)
  have hG0meas : ∀ k ∈ Finset.Icc 9 t, AEMeasurable (G0 k) P := by
    intro k hk
    have hN := hNmeas k hk
    have hf : AEMeasurable (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
        ((16 / 7 * Υ) * (contactCores p kit run k z (X ω) : ℝ)))) P :=
      (measurable_from_nat (f := fun n : ℕ => ENNReal.ofReal ((2 * p.K.cShell) ^
        ((16 / 7 * Υ) * (n : ℝ))))).comp_aemeasurable hN
    exact hf.indicator₀ (hWmeas k hk)
  have hr : ∀ s, 0 ≤ p.S.r s := r_nonneg_along p
  have hdate : ∀ ω, b ω = 0 ∨ b ω ∈ Finset.Icc 9 t ∧ ω ∈ E (b ω) := fun ω =>
    lastHitDate_spec_along (p := p) (kit := kit) (run := run) (t := t) (z := z) (X ω)
  have hq_ok : ∀ j ∈ Finset.Icc 9 t, ∀ q : ℝ, Υ ≤ q → q ≤ 100 * ((j : ℝ) + 1) ^ 2 * Υ →
      ∫⁻ ω, (X ⁻¹' contactEvent p kit run j z).indicator
          (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
            (q * (contactCores p kit run j z (X ω) : ℝ)))) ω ∂P ≤
          ENNReal.ofReal (2 * p.S.r (j - 9) ^ (-(Υ * δ / 2))) := by
    intro j hj q h1 h2
    have := Finset.mem_Icc.mp hj
    exact hcontact j this.1 this.2 q h1 h2
  have hZmom : ∀ j ∈ Finset.Icc 9 t,
      ∫⁻ ω, Z j ω ^ (Υ / Moments1.lastHitWeight j) ∂P ≤
        ENNReal.ofReal (1 + 2 * p.S.r (j - 9) ^ (-(Υ * δ / 2))) := by
    intro j hj
    have hw := Moments1.lastHitWeight_pos j
    have hq0 : 0 ≤ Υ / Moments1.lastHitWeight j := div_nonneg hΥ.le hw.le
    have hq1 : Υ ≤ Υ / Moments1.lastHitWeight j := by
      rw [le_div_iff₀ hw]
      nlinarith only [hΥ, Moments1.lastHitWeight_le_one j]
    have hq2 : Υ / Moments1.lastHitWeight j ≤ 100 * ((j : ℝ) + 1) ^ 2 * Υ := by
      rw [Moments1.lastHitWeight_eq, div_inv_eq_mul]
      nlinarith only [hΥ]
    have hint := hq_ok j hj _ hq1 hq2
    have hW := hWmeas j hj
    calc ∫⁻ ω, Z j ω ^ (Υ / Moments1.lastHitWeight j) ∂P
        ≤ ∫⁻ ω, (1 + (X ⁻¹' contactEvent p kit run j z).indicator
            (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
              ((Υ / Moments1.lastHitWeight j) * (contactCores p kit run j z (X ω) : ℝ)))) ω) ∂P := by
          apply lintegral_mono
          intro ω
          dsimp only
          have h := lastHitZ_rpow_le (p := p) (kit := kit) (run := run) (j := j) (z := z) hH hq0 (X ω)
          by_cases hmem : X ω ∈ contactEvent p kit run j z
          · rw [Set.indicator_of_mem hmem] at h
            rw [Set.indicator_of_mem (show ω ∈ X ⁻¹' contactEvent p kit run j z from hmem)]
            exact h
          · rw [Set.indicator_of_notMem hmem] at h
            rw [Set.indicator_of_notMem (show ω ∉ X ⁻¹' contactEvent p kit run j z from hmem)]
            exact h
      _ = 1 + ∫⁻ ω, (X ⁻¹' contactEvent p kit run j z).indicator
            (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
              ((Υ / Moments1.lastHitWeight j) * (contactCores p kit run j z (X ω) : ℝ)))) ω ∂P := by
          rw [lintegral_add_left measurable_const]
          simp
      _ ≤ 1 + ENNReal.ofReal (2 * p.S.r (j - 9) ^ (-(Υ * δ / 2))) := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_add zero_le_one (by have := hr (j - 9); positivity), ENNReal.ofReal_one]
  have hG0int : ∀ k ∈ Finset.Icc 9 t, ∫⁻ ω, G0 k ω ∂P ≤
      ENNReal.ofReal (2 * p.S.r (k - 9) ^ (-(Υ * δ / 2))) := by
    intro k hk
    have hk9 := (Finset.mem_Icc.mp hk).1
    have h1 : Υ ≤ 16 / 7 * Υ := by linarith only [hΥ]
    have h2 : 16 / 7 * Υ ≤ 100 * ((k : ℝ) + 1) ^ 2 * Υ := by
      have : (10 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (9 : ℝ) ≤ k := by exact_mod_cast hk9
        linarith only [this]
      have h100 : (100 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith only [this]
      nlinarith only [hΥ, mul_nonneg (sub_nonneg.2 h100) hΥ.le]
    exact hq_ok k hk _ h1 h2
  -- on the exceptional null set `G` and `Y` are redefined as `⊤`
  let ok : ℕ → Ω → Prop := fun k ω =>
    (X ω ∈ coreHitEvent p kit run k z → X ω ∈ contactEvent p kit run k z) ∧
      (E k).indicator (fun w => M k w ^ Υ) ω ≤ (2 : ℝ≥0∞) ^ Υ * ENNReal.ofReal
        ((2 * p.K.cShell) ^ (Υ * (contactCores p kit run k z (X ω) : ℝ))) * Y0 k ω
  have hok : ∀ k ∈ Finset.Icc 9 t, ∀ᵐ ω ∂P, ok k ω := fun k hk => (hEW k hk).and (hY0hit k hk)
  let Y : ℕ → Ω → ℝ≥0∞ := fun k ω => if ok k ω then Y0 k ω else ⊤
  let G : ℕ → Ω → ℝ≥0∞ := fun k ω => if ok k ω then G0 k ω else ⊤
  have hYae : ∀ k ∈ Finset.Icc 9 t, Y k =ᵐ[P] Y0 k := fun k hk =>
    (hok k hk).mono fun ω h => by simp only [Y, ite_eq_left h]
  have hGae : ∀ k ∈ Finset.Icc 9 t, G k =ᵐ[P] G0 k := fun k hk =>
    (hok k hk).mono fun ω h => by simp only [G, ite_eq_left h]
  have hYmeas : ∀ k ∈ Finset.Icc 9 t, AEMeasurable (Y k) P := fun k hk =>
    (hY0meas k hk).congr (hYae k hk).symm
  have hGmeas : ∀ k ∈ Finset.Icc 9 t, AEMeasurable (G k) P := fun k hk =>
    (hG0meas k hk).congr (hGae k hk).symm
  have hYint : ∀ k ∈ Finset.Icc 9 t, (∫⁻ ω, Y k ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (p.S.r (k - 9) ^ (Υ * δ / 8)) := by
    intro k hk
    have hcongr : ∫⁻ ω, Y k ω ^ (2 : ℝ) ∂P = ∫⁻ ω, Y0 k ω ^ (2 : ℝ) ∂P :=
      lintegral_congr_ae ((hYae k hk).mono fun ω h => by simp only [h])
    rw [hcongr]
    exact hY0int k hk
  have hGint : ∀ k ∈ Finset.Icc 9 t, ∫⁻ ω, G k ω ∂P ≤
      ENNReal.ofReal (2 * p.S.r (k - 9) ^ (-(Υ * δ / 2))) := fun k hk =>
    (lintegral_congr_ae (hGae k hk)).trans_le (hG0int k hk)
  have hhit : ∀ k ∈ Finset.Icc 9 t, ∀ ω, (E k).indicator (fun w => M k w ^ Υ) ω ≤
      (2 : ℝ≥0∞) ^ Υ * G k ω ^ (7 / 16 : ℝ) * Y k ω := by
    intro k hk ω
    by_cases hokω : ok k ω
    · simp only [G, Y, ite_eq_left hokω]
      by_cases hmem : ω ∈ E k
      · rw [Set.indicator_of_mem hmem]
        have h := hokω.2
        rw [Set.indicator_of_mem hmem] at h
        have hW : ω ∈ X ⁻¹' contactEvent p kit run k z := hokω.1 hmem
        have hG : G0 k ω ^ (7 / 16 : ℝ) = ENNReal.ofReal ((2 * p.K.cShell) ^
            (Υ * (contactCores p kit run k z (X ω) : ℝ))) := by
          simp only [G0]
          rw [Set.indicator_of_mem hW, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hH _)
            (by norm_num), ← Real.rpow_mul hH]
          congr 2
          ring
        rw [hG]
        exact h
      · rw [Set.indicator_of_notMem hmem]
        exact bot_le
    · simp only [G, Y, ite_eq_right hokω]
      have h2 : (2 : ℝ≥0∞) ^ Υ ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
      rw [ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 7 / 16), ENNReal.mul_top h2,
        ENNReal.top_mul_top]
      exact le_top
  refine Moments1.last_hit_moment_abstract P t Υ hΥ.le M Z G Y E b
    (fun j => 2 * p.S.r (j - 9) ^ (-(Υ * δ / 2)))
    (fun k => p.S.r (k - 9) ^ (Υ * δ / 8)) (fun k => 2 * p.S.r (k - 9) ^ (-(Υ * δ / 2)))
    hM0 hMmeas hZmeas hEmeas hdate hstep hGmeas
    (fun k hk => hYmeas k hk) (fun j _ => by have := hr (j - 9); positivity) hZmom hsmall hhit hGint
    hYint (fun k _ => Real.rpow_nonneg (hr _) _) (fun k _ => by have := hr (k - 9); positivity) hsum

/-- Step 1 of the proof of `p.moments` (Section 14) for `t` and the cube at `z`, as
`last_hit_density_moment` but with `hEW` (`E_j ⊆ 𝒲_j(z)`) and the inequality of `hchain` required only
almost surely.

Printed inputs: `hcontact` is `l.contact`, `hchain` is (e.mom.chain), `hEW` is
`E_j ⊆ 𝒲_j(z)` (`core_hit_subset_contact`), `hχ`/`hlsum` are `∑ ‖log χ_j‖_∞ < log 2`
(`chi_log_sum`), `hgbd` is `(g_all^{(j)})^{±1} ≤ H₀^{N_core}` off `E_j` (`unit_factor_bound`),
`hrel` is `ρ_j = χ_j g_all^{(j)} ρ_{j-1}`, and `h120`, `hR1` are `Υδ₁ ≥ 120` (from `Υδ ≥ 4·10⁵ d`) and `2^{Υ+1} ≤ r_0^{Υδ₁/100}` (Section 14). -/
theorem last_hit_density_moment_along {p : ConstructionParams d} {kit : Kit d} {run : Run d}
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
    (hEW : ∀ j ∈ Finset.Icc 9 t, ∀ᵐ ω ∂P, X ω ∈ coreHitEvent p kit run j z →
      X ω ∈ contactEvent p kit run j z)
    (hcontact : ∀ j : ℕ, 9 ≤ j → j ≤ t → ∀ q : ℝ, (p.K.upsilon p.α : ℝ) ≤ q →
      q ≤ 100 * (j + 1 : ℝ) ^ 2 * p.K.upsilon p.α →
        ∫⁻ ω, (X ⁻¹' contactEvent p kit run j z).indicator
          (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
            (q * (contactCores p kit run j z (X ω) : ℝ)))) ω ∂P ≤
          ENNReal.ofReal (2 * p.S.r (j - 9) ^
            (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))))
    (hchain : ∀ b ∈ Finset.Icc 9 t, ∃ Y : Ω → ℝ≥0∞, AEMeasurable Y P ∧
      (∀ᵐ ω ∂P, (X ⁻¹' coreHitEvent p kit run b z).indicator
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
  have hmain := last_hit_moment_along (p := p) (kit := kit) (run := run) P X z t hΥ hH M hM0 hMmeas
    hEmeas hNmeas hWmeas hEW hcontact hstep hchain (moments_scale_small h120 t)
    (moments_scale_sum h120 hR1 t)
  refine (densityMomentAt_le_lintegral_two_mul P _ _ z (fun ω x => hρpos t le_rfl ω x)).trans ?_
  exact hmain

end IsotropicDrift.Construction

end
