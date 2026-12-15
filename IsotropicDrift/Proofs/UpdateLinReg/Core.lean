/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateLinReg.LinPair
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# `h_linreg` at the level of the update data (Section 11)

The linear pair `(ρ_lin, h_lin)` of `d.update` is `NlW1` (`W^{1,2d}_loc`, locally bounded) for the data of
a run: `ρ_lin = χ_lin ρ_n` and `h_lin = χ_lin h_n + Σ_ν Δh_ν`, with `χ_lin = 1 + Σ_ν Δχ_ν`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- **The linear pair is in `W^{1,2d}_loc`** (Section 11, "by Calderón–Zygmund"), given the clauses of
`l.patch`(a) for the linear corrections. -/
theorem linreg_core (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      st.fields.IsRepresentative → LinPatchClauses p kit dat n σ Pm st ω →
      (∃ Dρ : Vec d → Vec d, NlW1 (rhoLin p dat n σ Pm st ω) Dρ) ∧
        ∀ i j : Fin d, ∃ Dh : Vec d → Vec d,
          NlW1 (fun x => hLin p kit dat n σ Pm st ω x i j) Dh := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (updRes_setup hd) (psiNu_bound hd))
  intro K α T ⟨hsetup, hpsi⟩ κ E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hLift hstand hΦ hH hdat hq hrep hlin
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  obtain ⟨hG, hA⟩ := hsetup κ E η Λ kit dat n σ Pm st ω hLift hstand hH hdat hq
  -- the gradients of the corrections, chosen
  have hch : ∀ ν : ℕ, ∃ (Dw : Hole d → Vec d → Vec d) (DP : Hole d → Fin d → Fin d → Vec d → Vec d),
      ν < nSub d → LinPatchAt p dat n Pm st ω ν Dw DP := by
    intro ν
    by_cases hν : ν < nSub d
    · have h := fun D (hD : D ∈ selectedHoles p n Pm st ω) => hlin ν hν D hD
      choose! Dw DP hDw using h
      refine ⟨Dw, DP, fun _ D hD => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := hDw D hD
      exact ⟨h1, h2, h3, h4, h5⟩
    · exact ⟨fun _ _ => 0, fun _ _ _ _ => 0, fun h => absurd h hν⟩
  choose Dw DP hDwP using hch
  have hχ : ∃ Dχ : Vec d → Vec d, NlW1 (chiLin p dat n σ Pm st ω) Dχ := by
    obtain ⟨D, hD⟩ := exists_nlW1_finset_sum (Finset.range (nSub d))
      (f := fun ν x => updResDeltaChi p dat n σ Pm st ω ν x) fun ν hν =>
        ⟨_, nlW1_deltaChi hd hG (hA ν (Finset.mem_range.mp hν)) hdat (Finset.mem_range.mp hν)
          (hpsi E η Λ dat n σ Pm st ω ν hH) (hDwP ν (Finset.mem_range.mp hν))⟩
    exact ⟨_, (NlW1.const 1).add hD⟩
  obtain ⟨Dχ, hDχ⟩ := hχ
  have hrho : NlW1 st.fields.rho st.fields.drho :=
    nlW1_of_representative hd hrep.1 hrep.2.2.1 fun K hK i => (hrep.2.2.2.2 K hK).1 i
  have hhh (i j : Fin d) : NlW1 (fun x => st.fields.h x i j) (st.fields.dh i j) :=
    nlW1_of_representative hd ((continuous_apply j).comp ((continuous_apply i).comp hrep.2.1))
      (hrep.2.2.2.1 i j) fun K hK k => (hrep.2.2.2.2 K hK).2 i j k
  refine ⟨⟨_, hDχ.mul hrho⟩, fun i j => ?_⟩
  have hΔ : ∃ D : Vec d → Vec d, NlW1 (fun x => ∑ ν ∈ Finset.range (nSub d),
      updResDeltaH p kit dat n σ Pm st ω ν x i j) D := by
    refine exists_nlW1_finset_sum (Finset.range (nSub d))
      (f := fun ν x => updResDeltaH p kit dat n σ Pm st ω ν x i j) fun ν hν => ?_
    have hν' := Finset.mem_range.mp hν
    obtain ⟨Dj, hDj⟩ := exists_nlW1_jj hd hΦ hG hdat hν' i j
    exact ⟨_, nlW1_deltaH hd hG hdat hν' (hDwP ν hν') i j hDj⟩
  obtain ⟨D, hD⟩ := hΔ
  obtain ⟨Dh, hDh⟩ : ∃ Dh : Vec d → Vec d, NlW1 (fun x => chiLin p dat n σ Pm st ω x *
      st.fields.h x i j + ∑ ν ∈ Finset.range (nSub d), updResDeltaH p kit dat n σ Pm st ω ν x i j)
      Dh := ⟨_, (hDχ.mul (hhh i j)).add hD⟩
  refine ⟨Dh, ?_⟩
  convert hDh using 1
  funext x
  simp only [hLin, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rfl

end IsotropicDrift.Construction

end
