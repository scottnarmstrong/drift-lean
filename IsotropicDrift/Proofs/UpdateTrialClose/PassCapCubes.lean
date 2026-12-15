/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateTrialClose.Gradient
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateTrialCap.Incoming

/-!
# The cap test from the incoming bound

Section 11: under `e.upd.incoming`,
`s ‖f_ν‖_{L̲^{2d}(Q)} ≤ d_ν` for the cubes `Q` of side `s = s_ν` in the cube of side
`R' ≥ R_ν + 19 s_{ν+1}` centred at `z`, every trial centred within sup-distance
`R_ν/2 + 2.7 s_{ν+1}` of `z` passes the cap test. The theorem `t.gradient`(i) is supplied by
`t_gradient`.

* `trials_pass_cap_cubes_forHierarchyScales`: `trials_pass_cap_of_incoming_cubes` without its
  hypothesis; `C_cap ≥ 18 C₂` is a premise;
* `trials_pass_cap_cubes`: for all dimensional constants chosen in order (so `C_cap` large);
* `trials_pass_cap_cubes_forParamsK`: the same in the prefix `ForParamsK`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **The trials pass the cap test under the incoming bound** (Section 11), at large
base scales, for `C_cap ≥ 18 C₂`. This is `trials_pass_cap_of_incoming_cubes` with
`t.gradient`(i) discharged. -/
theorem trials_pass_cap_cubes_forHierarchyScales (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∃ C₂ : ℝ, 0 < C₂ ∧
      ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ), 18 * C₂ ≤ E.cCap →
      ∀ (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 → |σ - 1| ≤ 2 * K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d, ∀ (z : Fin d → ℤ) (R' : ℝ),
        workSide p n ν + 19 * substepScale p n (ν + 1) ≤ R' →
        (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z) R' →
          ENNReal.ofReal (substepScale p n ν) *
              vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
            ENNReal.ofReal (substepD p n ν)) →
        ∀ z' : Fin d → ℤ,
          (∀ i, |(z' i : ℝ) - (z i : ℝ)| ≤
            workSide p n ν / 2 + 2.7 * substepScale p n (ν + 1)) →
          capTheta p dat n σ Pm st ω ν z' = 1 :=
  trials_pass_cap_of_incoming_cubes hd (trialClose_gradient_estimate hd)

/-- **The trials pass the cap test under the incoming bound** (Section 11), for all
dimensional constants chosen in the order of `d.parameters` and then large scales. -/
theorem trials_pass_cap_cubes (hd : 3 ≤ d) :
    EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      EventuallyScales (K := K) (α := α) fun T η =>
      ∀ (Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
        (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 → |σ - 1| ≤ 2 * K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d, ∀ (z : Fin d → ℤ) (R' : ℝ),
        workSide p n ν + 19 * substepScale p n (ν + 1) ≤ R' →
        (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z) R' →
          ENNReal.ofReal (substepScale p n ν) *
              vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
            ENNReal.ofReal (substepD p n ν)) →
        ∀ z' : Fin d → ℤ,
          (∀ i, |(z' i : ℝ) - (z i : ℝ)| ≤
            workSide p n ν / 2 + 2.7 * substepScale p n (ν + 1)) →
          capTheta p dat n σ Pm st ω ν z' = 1 := by
  obtain ⟨κ, C₂, -, h⟩ := trials_pass_cap_cubes_forHierarchyScales hd
  refine trialCap_eventuallyDim_of_cCap (b := 18 * C₂) ?_
  apply ForHierarchyScales.mono
    (ForHierarchyScales.and h (Foundations.PatchCore.patch_standing hd κ))
  intro K α T ⟨h, hst⟩ E η hcap Λ kit dat n σ Pm st ω p hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3
    hdat
  exact h E η Λ hcap kit dat n σ Pm st ω (hst E η Λ) hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hdat

/-- **The trials pass the cap test under the incoming bound** (Section 11) in the
prefix `ForParamsK`. -/
theorem trials_pass_cap_cubes_forParamsK (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d, ∀ (z : Fin d → ℤ) (R' : ℝ),
        workSide p n ν + 19 * substepScale p n (ν + 1) ≤ R' →
        (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z) R' →
          ENNReal.ofReal (substepScale p n ν) *
              vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
            ENNReal.ofReal (substepD p n ν)) →
        ∀ z' : Fin d → ℤ,
          (∀ i, |(z' i : ℝ) - (z i : ℝ)| ≤
            workSide p n ν / 2 + 2.7 * substepScale p n (ν + 1)) →
          capTheta p dat n σ Pm st ω ν z' = 1 := by
  refine trialClose_forParamsK_of_eventuallyDim fun _ => ?_
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) (trials_pass_cap_cubes hd)
  refine eventuallyScales_mono (fun T η h => ?_) (h α hα hαd)
  intro Λ hΛ1 hΛ kit _ dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  exact h Λ kit dat n σ Pm st ω hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hdat

end IsotropicDrift.Construction

end
