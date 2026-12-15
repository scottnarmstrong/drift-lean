/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.Lift
public import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.UpdateResidual.WeakGrad

/-!
# The currents `𝐉_ν`, `𝐠_ν` and `∇·𝐉_ν` are determined almost everywhere (Section 11)

If the trials of two data agree a.e. and the annular lifts agree a.e., then `𝒥𝐪_z`, `𝐉_ν`
agree a.e.; the weak divergences agree a.e.; `𝐠_ν` agrees a.e. off the holes.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat dat' : UpdateData d} {n : ℕ}
  {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ}

/-- `η_z(x) ≠ 0` puts `x` in the trial ball. -/
theorem etaPart_ne_zero_mem_ball (hG : UpdResGeom p n st) {z : Fin d → ℤ} {x : Vec d}
    (hx : etaPart st (substepScale p n (ν + 1)) z x ≠ 0) :
    x ∈ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) := by
  have h := hG.eta_support ν z (subset_tsupport _ hx)
  have hS := hG.scale_pos ν
  exact lt_of_lt_of_le (show vecEuclideanNorm (x - latticePoint z) < 1.02 * _ from h)
    (by linarith only [hS])

/-- The current `𝐉_ν` of two data with a.e. equal trials and lifts agree a.e. -/
theorem jNu_ae_congr (hG : UpdResGeom p n st) (h : TrialAE p dat dat' n ν)
    (hlift : ∀ z : Fin d → ℤ, ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
      liftZI p kit dat n σ Pm st ω ν z i =ᵐ[volume] liftZI p kit dat' n σ Pm st ω ν z i) :
    jNu p kit dat n σ Pm st ω ν =ᵐ[volume] jNu p kit dat' n σ Pm st ω ν := by
  have hz : ∀ z : Fin d → ℤ, ∀ᵐ x ∂volume,
      etaPart st (substepScale p n (ν + 1)) z x • jQ p kit dat n σ Pm st ω ν z x =
        etaPart st (substepScale p n (ν + 1)) z x • jQ p kit dat' n σ Pm st ω ν z x := by
    intro z
    have hq := (ae_restrict_iff' (isOpen_lt (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const)) continuous_const).measurableSet).mp
      (h.trialQ (σ := σ) (Pm := Pm) (st := st) (ω := ω) z)
    have hl : ∀ᵐ x ∂volume, ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
        liftZI p kit dat n σ Pm st ω ν z i x = liftZI p kit dat' n σ Pm st ω ν z i x :=
      (eventually_all_finite (hG.index_finite _ z)).mpr fun i hi => hlift z i hi
    filter_upwards [hq, hl] with x hx hlx
    by_cases he : etaPart st (substepScale p n (ν + 1)) z x = 0
    · rw [he, zero_smul, zero_smul]
    · congr 1
      unfold jQ
      rw [hx (etaPart_ne_zero_mem_ball hG he)]
      rw [finsum_mem_congr rfl hlx]
  filter_upwards [ae_all_iff.mpr hz] with x hx
  unfold jNu
  exact finsum_congr hx

/-- The weak gradient of `η_z` vanishes a.e. off the trial ball. -/
theorem deta_ae_zero_off (hG : UpdResGeom p n st) {z : Fin d → ℤ}
    (hdeta : HasWeakGradientOn univ (etaPart st (substepScale p n (ν + 1)) z) (dat.deta ν z))
    (hloc : ∀ i, LocallyIntegrable (fun x => dat.deta ν z x i) volume) :
    ∀ᵐ x ∂volume, x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
      dat.deta ν z x = 0 := by
  have hS := hG.scale_pos ν
  have hcl : IsClosed (closedEBall (latticePoint z) (1.02 * substepScale p n (ν + 1))) :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  filter_upwards [updRes_grad_ae_zero_on hcl.isOpen_compl hdeta hloc
    (Eventually.of_forall fun x hx => hG.eta_eq_zero ν z fun h =>
      hx (show vecEuclideanNorm (x - latticePoint z) < 1.02 * _ from h).le)] with x hx hxB
  refine hx fun hc => hxB ?_
  exact lt_of_le_of_lt (show vecEuclideanNorm (x - latticePoint z) ≤ 1.02 * _ from hc)
    (by linarith only [hS])

/-- The forcing `𝐠_ν` of two data with a.e. equal trials, currents, divergences and cutoff
gradients agree a.e. -/
theorem gNu_ae_congr (h : TrialAE p dat dat' n ν)
    (hJ : jNu p kit dat n σ Pm st ω ν =ᵐ[volume] jNu p kit dat' n σ Pm st ω ν)
    (hdiv : dat.divJ ν =ᵐ[volume] dat'.divJ ν)
    (hdeta : ∀ z : Fin d → ℤ, dat.deta ν z =ᵐ[volume] dat'.deta ν z)
    (hfar : ∀ z : Fin d → ℤ, ∀ᵐ x ∂volume,
      x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) → dat.deta ν z x = 0)
    (hfar' : ∀ z : Fin d → ℤ, ∀ᵐ x ∂volume,
      x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) → dat'.deta ν z x = 0) :
    gNu p kit dat n σ Pm st ω ν =ᵐ[volume] gNu p kit dat' n σ Pm st ω ν := by
  have hz : ∀ z : Fin d → ℤ, ∀ᵐ x ∂volume,
      trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x =
        trialPhi p dat' n σ Pm st ω ν z x • dat'.deta ν z x := by
    intro z
    have hq := (ae_restrict_iff' (isOpen_lt (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const)) continuous_const).measurableSet).mp
      (h.trialPhi (σ := σ) (Pm := Pm) (st := st) (ω := ω) z)
    filter_upwards [hq, hdeta z, hfar z, hfar' z] with x hx hd h1 h2
    by_cases hxB : x ∈ eBall (latticePoint z) (6 * substepScale p n (ν + 1))
    · rw [hx hxB, hd]
    · rw [h1 hxB, h2 hxB, smul_zero, smul_zero]
  filter_upwards [ae_all_iff.mpr hz] with x hx
  unfold gNu
  have e1 : (∑ᶠ z : Fin d → ℤ, trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x) =
      ∑ᶠ z : Fin d → ℤ, trialPhi p dat' n σ Pm st ω ν z x • dat'.deta ν z x :=
    finsum_congr hx
  have e2 : (fun j => ∫ y, mollifierScaled kit.mollifier (substepScale p n (ν + 1)) (x - y) *
      jNu p kit dat n σ Pm st ω ν y j) = fun j => ∫ y, mollifierScaled kit.mollifier
        (substepScale p n (ν + 1)) (x - y) * jNu p kit dat' n σ Pm st ω ν y j := by
    funext j
    exact integral_congr_ae (hJ.mono fun y hy => by simp only [hy])
  have e3 : (fun j => ∫ y, dGammaS kit (substepScale p n (ν + 1)) (x - y) j * dat.divJ ν y) =
      fun j => ∫ y, dGammaS kit (substepScale p n (ν + 1)) (x - y) j * dat'.divJ ν y := by
    funext j
    exact integral_congr_ae (hdiv.mono fun y hy => by simp only [hy])
  rw [e1, e2, e3]

end IsotropicDrift.Construction

end
