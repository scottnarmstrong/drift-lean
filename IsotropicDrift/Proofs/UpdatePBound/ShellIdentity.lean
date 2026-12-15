/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateLinear.Closure

/-!
# The shell identity `e.upd.shell` (Section 11)

On a selected hole `D`, where `f_ν = 0` and `a_n^Z = a_n`,
`a_nᵗ ∇v + ξ = Σ_z η_z(x_D) Σ_{i ∈ I_z, B_i ⊆ D} (λ_i 𝐪_z + 𝐰_{zi})`, pointwise.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem matTVec_sum {ι : Type*} (c : Mat d) (s : Finset ι) (g : ι → Vec d) :
    matTVec c (∑ i ∈ s, g i) = ∑ i ∈ s, matTVec c (g i) := by
  funext k
  simp only [matTVec, matVecMul_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- **`e.upd.shell`** (Section 11), pointwise on a selected hole, written with finite sums. -/
theorem shell_identity {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ}
    {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ} {D : Hole d}
    (hfin : ∀ z : Fin d → ℤ, (annInHole p st (substepScale p n (ν + 1)) z D).Finite)
    (hsuppfin : (Function.support fun z : Fin d → ℤ =>
      etaPart st (substepScale p n (ν + 1)) z D.rootCenter).Finite)
    (x : Vec d) (hxP : x ∉ Pm) (hf : dat.f ν x = 0) :
    matTVec (st.coeff ω x) (dvLin p dat n σ Pm st ω ν D x) + xiLin p kit dat n σ Pm st ω ν D x =
      ∑ z ∈ hsuppfin.toFinset, etaPart st (substepScale p n (ν + 1)) z D.rootCenter •
        ∑ i ∈ (hfin z).toFinset, (lamAnn p st i x • trialQ p dat n σ Pm st ω ν z x +
          liftZI p kit dat n σ Pm st ω ν z i x) := by
  classical
  set S := substepScale p n (ν + 1) with hS
  have hz : ∀ (g : (Fin d → ℤ) → Vec d), ∑ᶠ z : Fin d → ℤ, etaPart st S z D.rootCenter • g z =
        ∑ z ∈ hsuppfin.toFinset, etaPart st S z D.rootCenter • g z := by
    intro g
    refine finsum_eq_sum_of_support_subset _ fun z hz => ?_
    refine hsuppfin.mem_toFinset.mpr fun h0 => hz ?_
    simp [h0]
  have hdv : dvLin p dat n σ Pm st ω ν D x = ∑ z ∈ hsuppfin.toFinset,
      etaPart st S z D.rootCenter • ∑ i ∈ (hfin z).toFinset,
        ((trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) • dat.dlam i x +
          lamAnn p st i x • trialDPhi p dat n σ Pm st ω ν z x) := by
    unfold dvLin
    rw [← hS, hz _]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin z)]
  have hxi : xiLin p kit dat n σ Pm st ω ν D x = ∑ z ∈ hsuppfin.toFinset,
      etaPart st S z D.rootCenter • ∑ i ∈ (hfin z).toFinset,
        (liftZI p kit dat n σ Pm st ω ν z i x -
          (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) •
            matTVec (st.coeff ω x) (dat.dlam i x)) := by
    unfold xiLin
    rw [← hS, hz _]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin z)]
  rw [hdv, hxi, matTVec_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [matTVec_smul, ← smul_add, matTVec_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hq : trialQ p dat n σ Pm st ω ν z x =
      capTheta p dat n σ Pm st ω ν z • matTVec (st.coeff ω x) (dat.dphi ν z x) := by
    unfold trialQ trialCoeff
    rw [hf, zero_add, ite_eq_right hxP]
  rw [matTVec_add, matTVec_smul, matTVec_smul, hq]
  unfold trialDPhi
  rw [matTVec_smul, smul_smul, mul_comm, ← smul_smul]
  abel
