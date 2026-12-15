/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.Unique
import IsotropicDrift.Proofs.UpdateBounds.HoleCount

/-!
# The linear pair is determined almost everywhere (Section 11)

`ψ_ν`, `𝕛_ν`, `χ_lin`, `ρ = χ_lin ρ_n`, `h = χ_lin h_n + Σ_ν(𝕛_ν + Σ_D P_{ν,D})` of two data with
a.e. equal substep objects agree a.e.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat dat' : UpdateData d} {n : ℕ}
  {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ}

theorem TrialAE.meanPhiAnn_annIndex (h : TrialAE p dat dat' n ν) (hG : UpdResGeom p n st)
    (z : Fin d → ℤ) {i : Label d} (hi : i ∈ annIndex p st (substepScale p n (ν + 1)) z) :
    IsotropicDrift.Construction.meanPhiAnn p dat n σ Pm st ω ν z i =
      IsotropicDrift.Construction.meanPhiAnn p dat' n σ Pm st ω ν z i := by
  have hS := hG.scale_pos ν
  refine h.meanPhiAnn z i ?_
  intro x hx
  have := clearA_subset_of_annIndex hi hx.1
  exact lt_trans (show vecEuclideanNorm (x - latticePoint z) < 4 * _ from this)
    (by linarith only [hS])

/-- `ψ_ν` of two data with a.e. equal trials agree a.e. -/
theorem psiNu_ae_congr (hG : UpdResGeom p n st) (h : TrialAE p dat dat' n ν) :
    psiNu p dat n σ Pm st ω ν =ᵐ[volume] psiNu p dat' n σ Pm st ω ν := by
  have hz : ∀ z : Fin d → ℤ, ∀ᵐ x ∂volume,
      etaPart st (substepScale p n (ν + 1)) z x * wPhi p dat n σ Pm st ω ν z x =
        etaPart st (substepScale p n (ν + 1)) z x * wPhi p dat' n σ Pm st ω ν z x := by
    intro z
    have hq := (ae_restrict_iff' (isOpen_lt (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const)) continuous_const).measurableSet).mp
      (h.trialPhi (σ := σ) (Pm := Pm) (st := st) (ω := ω) z)
    filter_upwards [hq] with x hx
    by_cases he : etaPart st (substepScale p n (ν + 1)) z x = 0
    · rw [he, zero_mul, zero_mul]
    · congr 1
      unfold wPhi
      rw [hx (etaPart_ne_zero_mem_ball hG he)]
      congr 1
      exact finsum_mem_congr rfl fun i hi => by rw [h.meanPhiAnn_annIndex hG z hi]
  filter_upwards [ae_all_iff.mpr hz] with x hx
  unfold psiNu
  exact finsum_congr hx

/-- `𝕛_ν` depends only on the a.e. class of `𝐉_ν`. -/
theorem jjNu_congr (hJ : jNu p kit dat n σ Pm st ω ν =ᵐ[volume] jNu p kit dat' n σ Pm st ω ν) :
    jjNu p kit dat n σ Pm st ω ν = jjNu p kit dat' n σ Pm st ω ν := by
  funext x
  ext i j
  simp only [jjNu, Matrix.of_apply]
  congr 1
  · exact integral_congr_ae (hJ.mono fun y hy => by simp only [hy])
  · exact integral_congr_ae (hJ.mono fun y hy => by simp only [hy])

section Pair

variable (hG : UpdResGeom p n st)
  (hS : ∀ ν < nSub d, SliceAE p kit dat dat' n σ Pm st ω ν)

include hG hS

/-- `χ_lin` is determined a.e. (Section 11). -/
theorem chiLin_ae_congr :
    chiLin p dat n σ Pm st ω =ᵐ[volume] chiLin p dat' n σ Pm st ω := by
  have hsel : (selectedHoles p n Pm st ω).Countable :=
    (holes_countable hG).mono fun D hD => hD.1
  have hν : ∀ ν ∈ Finset.range (nSub d), ∀ᵐ x ∂volume,
      psiNu p dat n σ Pm st ω ν x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).w x =
        psiNu p dat' n σ Pm st ω ν x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat'.lin ν D).w x := by
    intro ν hν
    have hν' := hS ν (Finset.mem_range.mp hν)
    have hw : ∀ᵐ x ∂volume, ∀ D ∈ selectedHoles p n Pm st ω,
        (dat.lin ν D).w x = (dat'.lin ν D).w x :=
      (ae_ball_iff hsel).mpr fun D hD => (hν'.lin D hD).1
    filter_upwards [psiNu_ae_congr hG hν'.trial, hw] with x h1 h2
    rw [h1, finsum_mem_congr rfl h2]
  filter_upwards [(Filter.eventually_all_finset _).mpr hν] with x hx
  unfold chiLin
  rw [Finset.sum_congr rfl hx]

/-- `ρ = χ_lin ρ_n` is determined a.e. (Section 11). -/
theorem rhoLin_ae_congr :
    rhoLin p dat n σ Pm st ω =ᵐ[volume] rhoLin p dat' n σ Pm st ω := by
  filter_upwards [chiLin_ae_congr hG hS] with x hx
  unfold rhoLin
  rw [hx]

/-- `h = χ_lin h_n + Σ_ν(𝕛_ν + Σ_D P_{ν,D})` is determined a.e. (Section 11). -/
theorem hLin_ae_congr :
    hLin p kit dat n σ Pm st ω =ᵐ[volume] hLin p kit dat' n σ Pm st ω := by
  have hsel : (selectedHoles p n Pm st ω).Countable :=
    (holes_countable hG).mono fun D hD => hD.1
  have hν : ∀ ν ∈ Finset.range (nSub d), ∀ᵐ x ∂volume,
      jjNu p kit dat n σ Pm st ω ν x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x =
        jjNu p kit dat' n σ Pm st ω ν x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat'.lin ν D).P x := by
    intro ν hν
    have hν' := hS ν (Finset.mem_range.mp hν)
    have hP : ∀ᵐ x ∂volume, ∀ D ∈ selectedHoles p n Pm st ω,
        (dat.lin ν D).P x = (dat'.lin ν D).P x :=
      (ae_ball_iff hsel).mpr fun D hD => (hν'.lin D hD).2.1
    filter_upwards [hP] with x h2
    rw [jjNu_congr hν'.jNu, finsum_mem_congr rfl h2]
  filter_upwards [chiLin_ae_congr hG hS, (Filter.eventually_all_finset _).mpr hν] with x hx hx'
  unfold hLin
  rw [hx, Finset.sum_congr rfl hx']

end Pair

end IsotropicDrift.Construction

end
