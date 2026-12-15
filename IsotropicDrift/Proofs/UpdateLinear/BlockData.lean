/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateLinear.Closure
import IsotropicDrift.Proofs.UpdateLinear.Block
import IsotropicDrift.Proofs.UpdateLinear.BlockDivFree
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.TrialCap
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.PDE.DGNM.Bridge

/-!
# The `(z, i)` block of the linear correction (Section 11)

For `i ∈ I_z` inside the hole `D`, the three summands of `vLin`, `dvLin`, `xiLin` form a
`LinPart` supported in `B̄_{1.62 b_i}(p_i)`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra

variable {d : ℕ}

/-- The `(z, i)` block of the linear correction is a `LinPart` supported in
`B̄_{1.62 b_i}(p_i) ⊆ D` (Section 11). -/
theorem linPart_annulus (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ) (D : Hole d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      let B := eBall (latticePoint z) (6 * S)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) →
      IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
      (∀ K : Set (Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K (dat.dphi ν z)) →
      ContinuousOn (dat.phi ν z) B →
      D.carrier ⊆ eBall (latticePoint z) (2 * S) → Disjoint D.carrier Pm →
      D.carrier ⊆ holeUnion p st → (∀ᵐ x ∂volume, x ∈ Pm ∪ holeUnion p st → dat.f ν x = 0) →
      (∀ i j, AEStronglyMeasurable (fun x => st.coeff ω x i j) volume) →
      (∃ M : ℝ, ∀ᵐ x ∂volume, x ∈ D.carrier → ∀ i j, |st.coeff ω x i j| ≤ M) →
      ∀ i ∈ annIndex p st S z, euclideanClosedBall i.center (1.62 * i.radius) ⊆ D.carrier →
      ∀ c0 : ℝ, LinPart (euclideanClosedBall i.center (1.62 * i.radius)) (st.coeff ω)
        (fun x => lamAnn p st i x * (trialPhi p dat n σ Pm st ω ν z x - c0))
        (fun x => (trialPhi p dat n σ Pm st ω ν z x - c0) • dat.dlam i x +
          lamAnn p st i x • trialDPhi p dat n σ Pm st ω ν z x)
        (fun x => liftZI p kit dat n σ Pm st ω ν z i x -
          (trialPhi p dat n σ Pm st ω ν z x - c0) • matTVec (st.coeff ω x) (dat.dlam i x)) := by
  classical
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (oldRoots_clearHyp hd)
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (ForHierarchyScales.and (update_lift_clearDomain hd)
      (annular_block_divFree hd κ)))))
  intro K α T ⟨hscale, hclear, hRamp, hDomain, hBlock⟩ E η Λ kit dat n σ Pm st ω ν z D
  dsimp only
  intro hKit hstand hH hD hq htrial hdphi hcont hD2 hDPm hDhole hf0 hcm ⟨Mc, hMc⟩ i hiI hKcD c0
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  let xz := latticePoint z
  let B := eBall xz (6 * S)
  let Kc := euclideanClosedBall i.center (1.62 * i.radius)
  let q := trialQ p dat n σ Pm st ω ν z
  obtain ⟨hs, hr, _, hR⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hiR := (hR i hiI.1).1
  have hClear := hclear E η Λ n st hH i hiI.1
  have hFixed := oldBalls_isFixedObstacleBalls p n st hH
  have hg := hDomain n st hH p dat σ Pm ω ν z i hiI hiR (hD i hiI.1).1 (hD i hiI.1).2 hq htrial
  obtain ⟨hLip, hLsupport, _⟩ :=
    lamAnn_eucLip_of_ramp_support p st hiI.1 hiR (hRamp n st hH p i hiI.1)
  have hL : 0 ≤ 5 / i.radius := by positivity
  have hKcc : IsCompact Kc := PDE.isCompact_euclideanClosedBall _ (by positivity)
  have hBopen : IsOpen B :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hD6 : eBall xz (2 * S) ⊆ B := fun x hx => by
    have : vecEuclideanNorm (x - xz) < 2 * S := hx
    change vecEuclideanNorm (x - xz) < 6 * S
    linarith only [this, hS]
  have hKB : Kc ⊆ B := hKcD.trans (hD2.trans hD6)
  have hmemKc {x : Vec d} {r : ℝ} (hr' : r ≤ 1.62 * i.radius)
      (hx : vecEuclideanNorm (x - i.center) < r) : x ∈ Kc :=
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr (hx.le.trans hr')
  have hlamK : tsupport (lamAnn p st i) ⊆ Kc := fun x hx =>
    hmemKc (by linarith only [hiR]) (hLsupport hx)
  have hdl := lamAnn_weak_gradient_le_of_ramp_support p st hiI.1 hiR (hRamp n st hH p i hiI.1)
    (hD i hiI.1).1 (hD i hiI.1).2
  have hdlam0 : ∀ᵐ x ∂volume, x ∉ Kc → dat.dlam i x = 0 :=
    hdl.mono fun x hx hxK => hx.2 (Or.inl fun h => hxK (hmemKc (by linarith only [hiR]) h.2))
  obtain ⟨hw, _, ⟨Sp, _, hSp, hsupp⟩, _, _⟩ :=
    (hKit hstand n _ hFixed _ _ _ hClear).1 (fun x => vecDot (dat.dlam i x) (q x)) hg
  have hw' : VecMemLp (4 * d : ℕ) univ (liftZI p kit dat n σ Pm st ω ν z i) := hw
  have hw0 : ∀ᵐ x ∂volume, x ∉ Kc → liftZI p kit dat n σ Pm st ω ν z i x = 0 :=
    hsupp.mono fun x hx hxK => hx fun h => hxK (hmemKc le_rfl (hSp h).2)
  have hcap := (trial_cap_bounds p dat n σ Pm st ω ν z hcont).1
  have hφb : ∀ x ∈ Kc, |trialPhi p dat n σ Pm st ω ν z x| ≤ capThreshold p n :=
    fun x hx => hcap x (hD2 (hKcD hx))
  have hdivfree := (hBlock E η Λ kit dat n σ Pm st ω ν z hKit hstand hH hD hq htrial i hiI).1
  have hident : ∀ᵐ x ∂volume, lamAnn p st i x • q x + liftZI p kit dat n σ Pm st ω ν z i x =
      matTVec (st.coeff ω x) ((trialPhi p dat n σ Pm st ω ν z x - c0) • dat.dlam i x +
        lamAnn p st i x • trialDPhi p dat n σ Pm st ω ν z x) +
      (liftZI p kit dat n σ Pm st ω ν z i x -
        (trialPhi p dat n σ Pm st ω ν z x - c0) • matTVec (st.coeff ω x) (dat.dlam i x)) := by
    filter_upwards [hf0] with x hx
    rw [matTVec_add, matTVec_smul, matTVec_smul]
    by_cases hlx : lamAnn p st i x = 0
    · simp only [hlx, zero_smul]
      abel
    · have hxD : x ∈ D.carrier := hKcD (hlamK (subset_tsupport _ hlx))
      have hxPm : x ∉ Pm := fun h => (Set.disjoint_left.mp hDPm) hxD h
      have hf : dat.f ν x = 0 := hx (Or.inr (hDhole hxD))
      have htc : trialCoeff σ Pm st ω x = st.coeff ω x := by simp only [trialCoeff, hxPm, ite_false]
      have hq : q x = matTVec (st.coeff ω x) (trialDPhi p dat n σ Pm st ω ν z x) := by
        simp only [q, trialQ, trialDPhi, hf, htc, zero_add, matTVec_smul]
      rw [hq]
      abel
  have hdiv := hdivfree.congr_ae_univ hident
  exact linPart_block (by omega) hBopen hKcc hKB hL hLip hlamK (hD i hiI.1).1 (hD i hiI.1).2
    (hdl.mono fun x hx => hx.1) hdlam0 (capTheta p dat n σ Pm st ω ν z)
    (htrial.2.2.2.1) (htrial.2.2.2.2.1) (htrial.2.2.2.2.2.1)
    (hdphi Kc hKcc hKB) hφb hw' hw0 hcm
    (hMc.mono fun x hx hxK => hx (hKcD hxK)) c0 hdiv

end IsotropicDrift.Construction

end
