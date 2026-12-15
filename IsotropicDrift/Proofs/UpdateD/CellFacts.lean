/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCells.Theorems
public import IsotropicDrift.Proofs.UpdateCleanCell.Coefficient
public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.UpdateBounds.TrialEnergy
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts

/-!
# The facts on one realization used by the concentration step (Section 11)

* the energy bound `e.upd.energy` for the cell solutions of the clean-or-not cells of a state of
  the run (`cell_energy_at`): the closeness `|a_n - Id| ≤ 2 c_eff` off `B_{1.60}[ℋ_n]` comes from
  `(H3)` through `coeff_close_ae`;
* the residuals `f_ν` vanish almost everywhere on `closure 𝒦_n` (`resid_zero_off_vext`): they
  vanish on the holes and `𝒦_n ⊆ ⋃𝒟_n` (`d.bigobstacle`).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- The instance at `(p, kit, CE)` of the energy bound `e.upd.energy` (`cell_energy`). -/
@[expose] def CellEnergyAt (p : ConstructionParams d) (kit : Kit d) (CE : ℝ) : Prop :=
  ∀ (n : ℕ) (st : State d) (ω : Realization d) (xW : Vec d),
    IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
    st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
    (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
    (∀ᵐ x ∂volume.restrict
      (cube xW (2 * p.rShifted (n + 1)) \ ballUnion 1.60 st.labels),
      OpNormLe (st.coeff ω x - 1) (2 * p.K.cEff)) →
    ∀ (pp : Vec d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
      UpdateCells.IsCellSolutionFor p kit n st ω xW pp u Du →
      vecLpNorm 2 (cube xW (3 / 2 * p.rShifted (n + 1))) (vecIndicator (Vext p st.labels) Du) ≤
        ENNReal.ofReal (CE * vecEuclideanNorm pp * Real.sqrt (p.rShifted (n + 1) ^ d))

/-- **`e.upd.energy`** on a realization of the run (Section 11). -/
theorem cell_energy_at {p : ConstructionParams d} {kit : Kit d} {CE : ℝ} (hd : 3 ≤ d)
    (hEn : CellEnergyAt p kit CE) {n : ℕ} {st : State d} {ω : Realization d}
    (hadm : IsAdmissibleHierarchy p.S n st.labels) (hω : InRealizationSpace p.Lam ω)
    (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0) (hrep : st.fields.IsRepresentative)
    (hρ : ∀ x, 0 < st.fields.rho x) (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ)
    (hrem : removedSet p n st.labels ⊆ ballUnion 1.51 st.labels) (xW : Vec d) (j : Fin d)
    (u : Vec d → ℝ) (Du : Vec d → Vec d) (hsol : IsCellSolution p kit n st ω xW j u Du) :
    eLpNorm (fun x => vecEuclideanNorm (vecIndicator (Vext p st.labels) Du x)) 2
        (volume.restrict (cube xW (1.5 * p.rShifted (n + 1)))) ≤
      ENNReal.ofReal (CE * Real.sqrt (p.rShifted (n + 1) ^ d)) := by
  have hd0 : 0 < d := by omega
  have hrem60 : removedSet p n st.labels ⊆ ballUnion 1.60 st.labels := by
    refine hrem.trans fun x hx => ?_
    obtain ⟨β, hβ, hxβ⟩ := Set.mem_iUnion₂.mp hx
    have hr := (hadm.1.1 β hβ).1
    refine Set.mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    change vecEuclideanNorm (x - β.center) < 1.60 * β.radius
    change vecEuclideanNorm (x - β.center) < 1.51 * β.radius at hxβ
    linarith only [hxβ, hr]
  have hUo : IsOpen (cube xW (2 * p.rShifted (n + 1))) :=
    Foundations.PoincareForms.isOpen_cube _ _
  have hclose := UpdateCleanCell.coeff_close_ae hd0 hω hΛ1 hΛ hρ hskew hH3 hrem60
    hUo.measurableSet (U := cube xW (2 * p.rShifted (n + 1)))
  have h := hEn n st ω xW hadm hω hrep hρ hskew hclose (basisVec j) u Du
    ((UpdateCells.isCellSolution_iff j u Du).mp hsol)
  have hnorm : vecEuclideanNorm (basisVec j : Vec d) = 1 := by
    simp [vecEuclideanNorm, vecNormSq, vecDot, basisVec, Pi.single_apply]
  rw [hnorm, mul_one] at h
  have e : (3 / 2 : ℝ) = 1.5 := by norm_num
  rw [e] at h
  exact h

/-- **The residuals vanish on `closure 𝒦_n`** (Section 11, "as `f_ν = 0` on `𝒦_n`"): `f_ν = 0` a.e. on
the holes, `𝒦_n ⊆ ⋃𝒟_n` and `closure 𝒦_n = 𝒦_n` almost everywhere. -/
theorem resid_zero_off_vext {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {σ : ℝ}
    {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {upd : FieldPair d}
    {f : ℕ → Vec d → Vec d}
    (hnest : oldObstacleSet st.labels ⊆ ⋃ D ∈ holeSet st.labels, D.carrier)
    (hvext : (closure (oldObstacleSet st.labels))ᶜ =ᵐ[volume] (oldObstacleSet st.labels)ᶜ)
    (hupd : UpdateRel p kit n σ Pm st ω upd f) {ν : ℕ} (hν : ν < nSub d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ Vext p st.labels → f ν x = 0 := by
  obtain ⟨-, dat, hdat, hfeq, -⟩ := hupd
  have h1 := f_ae_zero_on_holeUnion hdat hν
  have hfν : f ν =ᵐ[volume] dat.f ν := hfeq ν hν.le
  filter_upwards [h1, hfν, hvext.mem_iff] with x hx hfx hmem hxn
  have hcl : x ∈ closure (oldObstacleSet st.labels) := by
    by_contra hc
    exact hxn hc
  have hK : x ∈ oldObstacleSet st.labels := by
    by_contra hK
    exact (hmem.mpr hK) hcl
  rw [hfx]
  exact hx (hnest hK)

end IsotropicDrift.UpdateD

end
