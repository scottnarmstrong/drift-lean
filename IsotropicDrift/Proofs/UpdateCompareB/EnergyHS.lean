/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateD.CellFacts
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Proofs.UpdateCells.CellEnergy
public import IsotropicDrift.Foundations.UnitCore.QuotientRamp
import IsotropicDrift.Proofs.UpdateCells.Scales
import IsotropicDrift.Proofs.UpdateCells.Coefficient
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Foundations.ConstitutiveCore.Thresholds
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# `e.upd.energy` under `ForHierarchyScales` (Section 11)

`UpdateCells.cell_energy` is stated under the prefix `ForParamsK`, which constrains `Λ ≤ 1 + η` and
the kit through `KitSpec`.  The duality half of `e.upd.overlap` (`overlap_dual_bound`) takes the
energy bound `e.upd.energy` as a hypothesis inside `ForHierarchyScales`, where `E`, `η`, `Λ` and
the kit are universally quantified.  `cmpb_energy_hs` is the bound in that form: the constant
`CE = cellEnergyConst d κ.C` is chosen after the kit constants `κ` and before every other parameter,
and the bound holds for every clean-or-not cell centre and `u_{W,j}`.

The scale facts are those of the proof of `UpdateCells.forParamsK_of_standing`
(`cmpb_threshold_facts`); they do not involve `E`, `η`, `Λ` or the kit.  The closeness
`|a_n - Id| ≤ 2 c_eff` off `B_{1.60}[ℋ_n]` comes from `(H3)` through `coeff_close_ae`, as in
`UpdateD.cell_energy_at`.
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open scoped Topology
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompareB

variable {d : ℕ}

/-- The scale facts of the cell estimates at the level of `ForHierarchyScales`. -/
theorem cmpb_threshold_facts (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K _α T => K.cEff ≤ 1 / 8 ∧ 0 ≤ gHole T ∧ gHole T ≤ 1 / 100 ∧
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy T n H →
        (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
          cRad d * β.radius ≤ gHole T * (cRad d * γ.radius)) ∧
        ∀ β ∈ H, cRad d * β.radius ≤ (3 : ℝ) ^ T.mShifted (n + 1) / 10 ^ 6 := by
  let A := 2 * cRad d * cAttach d
  have hA : 0 < A :=
    mul_pos (mul_pos (by norm_num) (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  have hown : EventuallyDim d fun K _ => K.cEff ≤ min κ.cStar (1 / 8) ∧
      90001 * A + A ≤ K.rSep := by
    unfold EventuallyDim
    refine Eventually.of_forall fun γA => ?_
    have hpos : 0 < min κ.cStar (1 / 8) := lt_min κ.cStar_pos (by norm_num)
    filter_upwards [(eventually_le_nhds hpos).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))] with cEff hcEff
    filter_upwards [eventually_ge_atTop (90001 * A + A)] with rSep hrSep
    refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => ?_
    intro K _ hc hr _ _ E _ _ _
    exact ⟨hc ▸ hcEff, hr ▸ hrSep⟩
  unfold ForHierarchyScales
  refine eventuallyDim_mono ?_ hown
  rintro K E ⟨hcE, hrS⟩ α hα hαd
  obtain ⟨M₁, h₁⟩ :=
    Foundations.ConstitutiveCore.exists_constitutive_scale_threshold hd hα κ hrS
  obtain ⟨M₂, h₂⟩ := UpdateCells.exists_cell_radius_threshold (K := K) hα
  unfold EventuallyScales
  filter_upwards [eventually_ge_atTop (max M₁ M₂)] with m hm
  refine Eventually.of_forall fun η S hS => ?_
  have hm1 : M₁ ≤ S.mBase := hS ▸ (le_max_left M₁ M₂).trans hm
  have hm2 : M₂ ≤ S.mBase := hS ▸ (le_max_right M₁ M₂).trans hm
  obtain ⟨hg0, hg100, -, -, -, hadm⟩ := h₁ S hm1
  refine ⟨hcE.trans (min_le_right _ _), hg0, hg100, fun n H hH => ?_⟩
  exact ⟨(hadm n H hH).1, fun β hβ => h₂ S hm2 n H hH β hβ⟩

/-- The energy bound at fixed parameters, from the scale facts. -/
theorem cmpb_cellEnergyAt (hd : 3 ≤ d) {κ : KitConstants d} {p : ConstructionParams d}
    {kit : Kit d} (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hcE : p.K.cEff ≤ 1 / 8) (hΛ1 : 1 ≤ p.Lam)
    (hg0 : 0 ≤ gHole p.S) (hg100 : gHole p.S ≤ 1 / 100)
    (hgap : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ gHole p.S * (cRad d * γ.radius)) ∧
      ∀ β ∈ H, cRad d * β.radius ≤ p.rShifted (n + 1) / 10 ^ 6)
    (hramp : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (c : Vec d) (ℓ : ℝ), 0 < ℓ →
        (∀ β ∈ H, (closedEBall β.center (2.10 * β.radius) ∩
          (eBall c (1.14 * ℓ) \ closedEBall c ℓ)).Nonempty → 2.10 * β.radius ≤ 0.0001 * ℓ) →
        ∃ ξ : Vec d → ℝ,
          EucLip (((1.12 - 1.03) * ℓ)⁻¹) ξ ∧
          tsupport ξ ⊆ eBall c (1.14 * ℓ) ∧
          (∀ x ∈ closedEBall c ℓ, ξ x = 1) ∧
          (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ ((1.12 - 1.03) * ℓ)⁻¹) ∧
          ∀ β ∈ H, ∀ x ∈ eBall β.center (2.10 * β.radius), classicalGradient ξ x = 0)
    (hnest : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ballUnion 2.50 H ⊆ oldObstacleSet H) :
    UpdateD.CellEnergyAt p kit (UpdateCells.cellEnergyConst d κ.C) := by
  intro n st ω xW hH hω hrep hρ hskew hclose pp u Du hu
  have hU : IsOpen (cube xW (2 * p.rShifted (n + 1))) :=
    Foundations.PoincareForms.isOpen_cube _ _
  have hUb :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
      (2 * p.rShifted (n + 1))).isBoundedDomain.isBounded
  obtain ⟨hAm, μ, M, hμ, hA⟩ := UpdateCells.coeff_isBoundedCoercive hω hΛ1 hrep hρ hskew hU hUb
  exact UpdateCells.cellSolutionFor_energy_of_standing hd hstand hfill hH hg0 hg100
    (hgap n _ hH).1 (hgap n _ hH).2 hμ hA hAm hcE hclose (hramp n _ hH) (hnest n _ hH) hu

/-- **`e.upd.energy` under `ForHierarchyScales`** (Section 11): for the cells of the update, the
bound `‖1_{V_ext} ∇u_{W,j}‖_{L²(3W/2)} ≤ C_E |W|^{1/2}` with a constant `C_E` chosen after the kit
constants.  It is the form of the hypothesis of `overlap_dual_bound`, for which the clauses below
(the `(H3)` bound of the state, the specification of the fill, `Λ ≤ 1 + c₀`) are premises that the
construction provides. -/
theorem cmpb_energy_hs (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (n : ℕ) (Pm : Set (Vec d))
        (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      κ.Standing p → FillIISpec κ p kit.fillComp → IsAdmissibleHierarchy T n st.labels →
      1 ≤ Λ → Λ ≤ 1 + K.c0 → InRealizationSpace Λ ω → st.fields.IsRepresentative →
      (∀ x, 0 < st.fields.rho x) → (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ (z k : Fin d → ℤ), Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
        ∀ (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
          IsCellSolution p kit n st ω (cellCenter p n z k) j u Du →
          eLpNorm (fun x => vecEuclideanNorm (vecIndicator (Vext p st.labels) Du x)) 2
            (volume.restrict (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))) ≤
          ENNReal.ofReal (UpdateCells.cellEnergyConst d κ.C * Real.sqrt (p.rShifted (n + 1) ^ d))) := by
  refine ⟨UpdateCells.cellEnergyConst d κ.C, Real.sqrt_nonneg _, ?_⟩
  have hall := (cmpb_threshold_facts hd κ).and (ForHierarchyScales.and
    (Foundations.UnitCore.exists_conductor_quotient_ramp hd)
    (ForHierarchyScales.and (obstacle_nesting hd) (removed_subset_holes hd)))
  refine ForHierarchyScales.mono hall ?_
  rintro K α T ⟨⟨hcE, hg0, hg100, hgap⟩, hramp, hnest, hrem⟩ E η Λ kit n Pm st ω p hstand hfill
    hH hΛ1 hΛ hω hrep hρ hskew hH3 z k -
  intro j u Du hsol
  have hrem1 : removedSet p n st.labels ⊆ ballUnion 1.51 st.labels :=
    (hrem n st.labels hH).1
  have hEn := cmpb_cellEnergyAt hd (p := p) (kit := kit) hstand hfill hcE hΛ1 hg0 hg100
    (fun n H hH => hgap n H hH) (fun n H hH => hramp n H hH)
    (fun n H hH => (hnest n H hH).1)
  exact UpdateD.cell_energy_at hd hEn hH hω hΛ1 hΛ hrep hρ hskew hH3 hrem1 (cellCenter p n z k) j u
    Du hsol

end IsotropicDrift.UpdateCompareB

end
