/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.GNu
import IsotropicDrift.Proofs.UpdateMeasStep.WeakLocal
import IsotropicDrift.Proofs.UpdateMeasStep.Trials

/-!
# The data `v`, `∇v`, `ξ` of the linear correction on a random hole (Section 11)

For a random hole `D ω` with measurable root centre, listed families of the components of `𝒦_n`
inside `D`, the data of `l.patch` for the linear step,
`v = Σ_z η_z(x_D) Σ_{i ∈ I_z, B_i ⊆ D} λ_i (φ_z - c_{zi})`, its weak gradient `∇v` (product rule) and
`ξ = Σ_z η_z(x_D) Σ_i (𝐰_{zi} - (φ_z - c_{zi}) a_nᵗ ∇λ_i)` have measurable versions.  These are
the inputs `F, v, Dv, ξ` of the patch lemma.

The sums over `i` are over listed index sets, the sum over `z` is over the lattice.  The terms are
supported in `B_{6S}(z)` by the support of `λ_i` (library `annularRamp_tsupport_subset`).
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- **Nested sums `Σ_z c_z(ω) Σ_{i ∈ A_z(ω)} F_z(i, ω, x)`** over the lattice and listed random
sets with a measurable coefficient and terms measurable along the listings. -/
theorem hasMeasVersion_nestedSum {E α ι : Type*} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] [MeasurableSingletonClass E] [SMulWithZero ℝ E] [MeasurableSMul₂ ℝ E]
    [Countable ι] (c : (Fin d → ℤ) → Ω → ℝ) (hc : ∀ z, Measurable (c z))
    {ℓ : (Fin d → ℤ) → ι → Ω → α} {S : (Fin d → ℤ) → Ω → Set ι} {A : (Fin d → ℤ) → Ω → Set α}
    (hl : ∀ z, IsListing (ℓ z) (S z) (A z)) {F : (Fin d → ℤ) → α → Ω → PDE.Vec d → E}
    (hF : ∀ z k, HasMeasVersion volume
      (fun ω : {ω | k ∈ S z ω} => fun x => F z (ℓ z k ω) ω x)) :
    HasMeasVersion volume (fun ω x => ∑ᶠ z : Fin d → ℤ, c z ω • ∑ᶠ i ∈ A z ω, F z i ω x) :=
  hasMeasVersion_finsum_countable fun z =>
    (HasMeasVersion.of_param (hc z)).smul (hasMeasVersion_finsum_mem_listing (hl z) (hF z))

/-- A function supported (a.e.) in a measurable set `B`, times a field with a version on `B`. -/
theorem hasMeasVersion_smul_ae_zero_off {R β α : Type*} [MeasurableSpace R] [MeasurableSpace β]
    [MeasurableSpace α] {μ : Measure α} [Zero R] [Zero β] [SMulWithZero R β]
    [MeasurableSMul₂ R β] {B : Set α} (hB : MeasurableSet B) {H : Ω → α → R} {F : Ω → α → β}
    (hH : HasMeasVersion μ H) (hF : HasMeasVersion (μ.restrict B) F)
    (hz : ∀ ω, ∀ᵐ x ∂μ, x ∉ B → H ω x = 0) :
    HasMeasVersion μ (fun ω x => H ω x • F ω x) := by
  have hF' := (HasMeasVersion.restrict_iff_indicator hB).1 hF
  refine (hH.smul hF').congr fun ω => ?_
  filter_upwards [hz ω] with x hx
  by_cases hxB : x ∈ B
  · simp [indicator_of_mem hxB]
  · show H ω x • B.indicator (F ω) x = H ω x • F ω x
    rw [hx hxB, zero_smul, zero_smul]

/-- A field with a version on `B`, times a field with a version which vanishes a.e. off `B`. -/
theorem hasMeasVersion_ae_zero_off_smul {R β α : Type*} [MeasurableSpace R] [MeasurableSpace β]
    [MeasurableSpace α] {μ : Measure α} [Zero R] [Zero β] [SMulWithZero R β]
    [MeasurableSMul₂ R β] {B : Set α} (hB : MeasurableSet B) {G : Ω → α → R} {H : Ω → α → β}
    (hG : HasMeasVersion (μ.restrict B) G) (hH : HasMeasVersion μ H)
    (hz : ∀ ω, ∀ᵐ x ∂μ, x ∉ B → H ω x = 0) :
    HasMeasVersion μ (fun ω x => G ω x • H ω x) := by
  have hG' := (HasMeasVersion.restrict_iff_indicator hB).1 hG
  refine (hG'.smul hH).congr fun ω => ?_
  filter_upwards [hz ω] with x hx
  by_cases hxB : x ∈ B
  · simp [indicator_of_mem hxB]
  · show B.indicator (G ω) x • H ω x = G ω x • H ω x
    rw [hx hxB, smul_zero, smul_zero]

omit [MeasurableSpace Ω] in
/-- **`∇λ_i` vanishes a.e. off `B_{1.4 b_i}(p_i)`**, since `λ_i` vanishes off `B_{1.39 b_i}`. -/
theorem ae_dlam_eq_zero_off_ball {dat : UpdateData d} {i : Label d} {S0 : State d}
    (hb : 0 < i.radius)
    (hsupp : ∀ x, x ∉ eBall i.center (1.39 * i.radius) → lamAnn p S0 i x = 0)
    (hdlam : VecMemLp ⊤ Set.univ (dat.dlam i) ∧
      PDE.HasWeakGradientOn Set.univ (lamAnn p S0 i) (dat.dlam i)) :
    ∀ᵐ x ∂volume, x ∉ eBall i.center (1.4 * i.radius) → dat.dlam i x = 0 := by
  have hU : IsOpen {x : PDE.Vec d | 1.39 * i.radius < PDE.vecEuclideanNorm (x - i.center)} :=
    isOpen_lt continuous_const
      (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
  have h := ae_weakGradient_eq_zero_on_open hU (f := lamAnn p S0 i)
    (fun x hx => hsupp x (fun hx' => by
      have : PDE.vecEuclideanNorm (x - i.center) < 1.39 * i.radius := hx'
      exact absurd (hx.trans this) (lt_irrefl _)))
    (fun j => locallyIntegrable_of_vecMemLp_top hdlam.1 j) hdlam.2
  filter_upwards [h] with x hx hxB
  refine hx ?_
  have : 1.4 * i.radius ≤ PDE.vecEuclideanNorm (x - i.center) := not_lt.1 hxB
  show 1.39 * i.radius < _
  linarith only [this, hb]

end IsotropicDrift.Proofs.UpdateMeasStep

end
