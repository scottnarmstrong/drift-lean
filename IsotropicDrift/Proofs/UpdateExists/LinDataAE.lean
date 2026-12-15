/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.CurrentAE

/-!
# The data `(v, ∇v, ξ)` of the linear correction are determined almost everywhere (Section 11)

On a selected hole `D`, `v = vLin`, `∇v = dvLin`, `ξ = xiLin` of two data with a.e. equal trials,
cutoff gradients and lifts agree a.e. on `D`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat dat' : UpdateData d} {n : ℕ}
  {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ}

private theorem isOpen_eBall_aux (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- The annulus `A_i` of `i ∈ I_z` lies in the ball `B_{4S}(z)`. -/
theorem clearA_subset_of_annIndex {S : ℝ} {z : Fin d → ℤ} {i : Label d}
    (hi : i ∈ annIndex p st S z) : clearA i.center i.radius ⊆ eBall (latticePoint z) (4 * S) := by
  intro x hx
  have hx' : vecEuclideanNorm (x - i.center) < 1.60 * i.radius := hx.2
  have hr : 0 ≤ i.radius := by
    have := lt_of_le_of_lt (vecEuclideanNorm_nonneg _) hx'
    nlinarith only [this]
  refine hi.2 (subset_closure ?_)
  show vecEuclideanNorm (x - i.center) < 1.62 * i.radius
  linarith only [hx', hr]

/-- On a selected hole, the linear-correction data of two data with a.e. equal trials and lifts
agree a.e. -/
theorem linData_ae_congr (h : TrialAE p dat dat' n ν) (hG : UpdResGeom p n st) (D : Hole d)
    (hDz : ∀ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z D.rootCenter ≠ 0 →
      D.carrier ⊆ eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
    (hlift : ∀ z : Fin d → ℤ, ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
      liftZI p kit dat n σ Pm st ω ν z i =ᵐ[volume] liftZI p kit dat' n σ Pm st ω ν z i)
    (hdlam : ∀ i ∈ oldRoots p st, dat.dlam i =ᵐ[volume] dat'.dlam i) :
    ∀ᵐ x ∂volume, x ∈ D.carrier →
      vLin p dat n σ Pm st ω ν D x = vLin p dat' n σ Pm st ω ν D x ∧
      dvLin p dat n σ Pm st ω ν D x = dvLin p dat' n σ Pm st ω ν D x ∧
      xiLin p kit dat n σ Pm st ω ν D x = xiLin p kit dat' n σ Pm st ω ν D x := by
  have hS := hG.scale_pos ν
  have hmean : ∀ z : Fin d → ℤ, ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
      meanPhiAnn p dat n σ Pm st ω ν z i = meanPhiAnn p dat' n σ Pm st ω ν z i := by
    intro z i hi
    refine h.meanPhiAnn z i ?_
    intro x hx
    have := clearA_subset_of_annIndex hi hx.1
    exact lt_trans (show vecEuclideanNorm (x - latticePoint z) < 4 * _ from this)
      (by linarith only [hS])
  have hz : ∀ z : Fin d → ℤ, ∀ᵐ x ∂volume, x ∈ D.carrier →
      etaPart st (substepScale p n (ν + 1)) z D.rootCenter ≠ 0 →
      trialPhi p dat n σ Pm st ω ν z x = trialPhi p dat' n σ Pm st ω ν z x ∧
      trialDPhi p dat n σ Pm st ω ν z x = trialDPhi p dat' n σ Pm st ω ν z x := by
    intro z
    have h1 := (ae_restrict_iff' (isOpen_eBall_aux _ _).measurableSet).mp
      (h.trialPhi (σ := σ) (Pm := Pm) (st := st) (ω := ω) z)
    have h2 := (ae_restrict_iff' (isOpen_eBall_aux _ _).measurableSet).mp
      (h.trialDPhi (σ := σ) (Pm := Pm) (st := st) (ω := ω) z)
    filter_upwards [h1, h2] with x hx1 hx2 hxD hη
    exact ⟨hx1 (hDz z hη hxD), hx2 (hDz z hη hxD)⟩
  have hdl : ∀ᵐ x ∂volume, ∀ z : Fin d → ℤ, ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
      dat.dlam i x = dat'.dlam i x ∧
      liftZI p kit dat n σ Pm st ω ν z i x = liftZI p kit dat' n σ Pm st ω ν z i x := by
    refine ae_all_iff.mpr fun z => ?_
    refine (eventually_all_finite (hG.index_finite _ z)).mpr fun i hi => ?_
    filter_upwards [hdlam i hi.1, hlift z i hi] with x h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [ae_all_iff.mpr hz, hdl] with x hxz hxd hxD
  refine ⟨?_, ?_, ?_⟩
  · unfold vLin
    refine finsum_congr fun z => ?_
    by_cases hη : etaPart st (substepScale p n (ν + 1)) z D.rootCenter = 0
    · rw [hη, zero_mul, zero_mul]
    · obtain ⟨hphi, -⟩ := hxz z hxD hη
      congr 1
      refine finsum_mem_congr rfl fun i hi => ?_
      rw [hphi, hmean z i hi.1]
  · unfold dvLin
    refine finsum_congr fun z => ?_
    by_cases hη : etaPart st (substepScale p n (ν + 1)) z D.rootCenter = 0
    · rw [hη, zero_smul, zero_smul]
    · obtain ⟨hphi, hdphi⟩ := hxz z hxD hη
      congr 1
      refine finsum_mem_congr rfl fun i hi => ?_
      rw [hphi, hdphi, hmean z i hi.1, (hxd z i hi.1).1]
  · unfold xiLin
    refine finsum_congr fun z => ?_
    by_cases hη : etaPart st (substepScale p n (ν + 1)) z D.rootCenter = 0
    · rw [hη, zero_smul, zero_smul]
    · obtain ⟨hphi, -⟩ := hxz z hxD hη
      congr 1
      refine finsum_mem_congr rfl fun i hi => ?_
      rw [hphi, hmean z i hi.1, (hxd z i hi.1).1, (hxd z i hi.1).2]

end IsotropicDrift.Construction

end
