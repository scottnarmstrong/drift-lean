/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateResidual.Trials
import IsotropicDrift.Proofs.UpdateSteps.KernelResidual
import IsotropicDrift.Proofs.UpdateSteps.ResidualBookkeeping

/-!
# The residual of the trial pair `(ψ_ν, 𝕛_ν)`

`p.update`, Step 1 (Section 11): the residual off the mask and the holes, and on a hole
which misses the mask.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem updRes_matTVec_apply (A : Mat d) (v : Vec d) (j : Fin d) :
    matTVec A v j = ∑ i, A i j * v i := by
  simp only [matTVec, matVecMul_apply, Matrix.transpose_apply]

theorem updRes_matTVec_zero (A : Mat d) : matTVec A 0 = 0 := by
  funext j
  simp only [updRes_matTVec_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

theorem updRes_matTVec_add (A : Mat d) (v w : Vec d) :
    matTVec A (v + w) = matTVec A v + matTVec A w := by
  funext j
  simp only [updRes_matTVec_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem updRes_matTVec_sub (A : Mat d) (v w : Vec d) :
    matTVec A (v - w) = matTVec A v - matTVec A w := by
  funext j
  simp only [updRes_matTVec_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem updRes_matTVec_smul (A : Mat d) (c : ℝ) (v : Vec d) :
    matTVec A (c • v) = c • matTVec A v := by
  funext j
  simp only [updRes_matTVec_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_left_comm c]

theorem updRes_matTVec_sum {ι : Type*} (A : Mat d) (s : Finset ι) (v : ι → Vec d) :
    matTVec A (∑ k ∈ s, v k) = ∑ k ∈ s, matTVec A (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, updRes_matTVec_zero]
  | insert a t ha ih => simp only [Finset.sum_insert ha, updRes_matTVec_add, ih]

variable {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ}

private theorem updRes_finsum_eq_sum {M : Type*} [AddCommMonoid M]
    {ι : Type*} {f : ι → M} {t : Finset ι} (h : ∀ z ∉ t, f z = 0) :
    (∑ᶠ z, f z) = ∑ z ∈ t, f z :=
  finsum_eq_sum_of_support_subset f fun z hz => by
    by_contra hn
    exact hz (h z hn)

/-- The a.e. facts at one point which both residual identities use. -/
private theorem updRes_colDiv (hd : 3 ≤ d) (hΦ : MollifierSpec kit.mollifier)
    (hG : UpdResGeom p n st) (hdat : IsUpdateData p kit dat n σ Pm st ω) (hν : ν < nSub d)
    {Dj : Fin d → Fin d → Vec d → Vec d}
    (hw : ∀ i j, HasWeakGradientOn univ
      (fun x => jjNu p kit dat n σ Pm st ω ν x i j) (Dj i j))
    (hD : ∀ i j, LocallyIntegrable (fun x => Dj i j x i) volume) :
    ∀ᵐ x ∂volume, colDiv Dj x =
      jNu p kit dat n σ Pm st ω ν x -
        (fun j => ∫ y, mollifierScaled kit.mollifier (substepScale p n (ν + 1)) (x - y) *
          jNu p kit dat n σ Pm st ω ν y j) +
        fun j => ∫ y, dGammaS kit (substepScale p n (ν + 1)) (x - y) j * dat.divJ ν y := by
  have h := colDiv_jjNu_ae hd p kit hΦ dat n σ Pm st ω ν (hG.scale_pos ν)
    (hdat.2.2.2.2.1 ν hν).2.1 Dj hw hD
  exact h.mono fun x hx => funext hx

/-- **`p.update`, Step 1, first identity** (Section 11): off the mask and the holes,
`a_nᵗ∇ψ_ν - ∇·𝕛_ν = 𝐠_ν - Σ_z η_z ϑ_z f_ν` a.e. Here `∇ψ_ν` is the product-rule gradient
`updResGradPsi`. -/
theorem updRes_offHoles (hd : 3 ≤ d) (hΦ : MollifierSpec kit.mollifier)
    (hG : UpdResGeom p n st) (hA : UpdResAE p kit dat n σ Pm st ω ν)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hν : ν < nSub d)
    {Dj : Fin d → Fin d → Vec d → Vec d}
    (hw : ∀ i j, HasWeakGradientOn univ
      (fun x => jjNu p kit dat n σ Pm st ω ν x i j) (Dj i j))
    (hD : ∀ i j, LocallyIntegrable (fun x => Dj i j x i) volume) :
    ∀ᵐ x ∂volume, x ∉ Pm ∪ holeUnion p st →
      matTVec (st.coeff ω x) (updResGradPsi p dat n σ Pm st ω ν x) - colDiv Dj x =
        gNu p kit dat n σ Pm st ω ν x -
          (∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x *
            capTheta p dat n σ Pm st ω ν z) • dat.f ν x := by
  let S := substepScale p n (ν + 1)
  filter_upwards [updRes_colDiv hd hΦ hG hdat hν hw hD, hA.deta_far, hA.far]
    with x hcol hdeta hfar hx
  have hxP : x ∉ Pm := fun h => hx (Or.inl h)
  have hxH : x ∉ holeUnion p st := fun h => hx (Or.inr h)
  have hcoeff : trialCoeff σ Pm st ω x = st.coeff ω x := by
    unfold trialCoeff
    simp only [hxP, ↓reduceIte]
  obtain ⟨t, ht⟩ := updRes_finite_lattice (isCompact_singleton (x := x)) (1.02 * S)
  have hz (z : Fin d → ℤ) (hzt : z ∉ t) :
      etaPart st S z x = 0 ∧ dat.deta ν z x = 0 := by
    have h : x ∉ closedEBall (latticePoint z) (1.02 * S) :=
      fun h => hzt (ht z x (mem_singleton x) h)
    exact ⟨hG.eta_eq_zero ν z fun h' =>
      h (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from h').le, hdeta z h⟩
  have hroot (z : Fin d → ℤ) (i : Label d) (hi : i ∈ annIndex p st S z) :
      lamAnn p st i x = 0 ∧ dat.dlam i x = 0 ∧ liftZI p kit dat n σ Pm st ω ν z i x = 0 := by
    have h := hG.not_mem_root_ball_of_off_holes hi.1 hxH
    exact ⟨hG.lamAnn_eq_zero hi.1 h, hfar z i hi h⟩
  have hterm (z : Fin d → ℤ) : updResGradTerm p dat n σ Pm st ω ν z x =
      trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x +
        etaPart st S z x • trialDPhi p dat n σ Pm st ω ν z x := by
    unfold updResGradTerm
    rw [finsum_mem_eq_zero_of_forall_eq_zero fun i hi => by
        rw [(hroot z i hi).1, zero_mul],
      finsum_mem_eq_zero_of_forall_eq_zero fun i hi => by
        rw [(hroot z i hi).1, (hroot z i hi).2.1, zero_smul, smul_zero, add_zero],
      sub_zero, sub_zero]
  have hjQ (z : Fin d → ℤ) : jQ p kit dat n σ Pm st ω ν z x =
      trialQ p dat n σ Pm st ω ν z x := by
    unfold jQ
    rw [finsum_mem_eq_zero_of_forall_eq_zero fun i hi => (hroot z i hi).2.2,
      hG.piAnn_eq_one_off_holes hxH, one_smul, sub_zero]
  have hpsi : updResGradPsi p dat n σ Pm st ω ν x =
      ∑ z ∈ t, (trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x +
        etaPart st S z x • trialDPhi p dat n σ Pm st ω ν z x) := by
    unfold updResGradPsi
    simp only [hterm]
    exact updRes_finsum_eq_sum fun z hzt => by
      rw [(hz z hzt).1, (hz z hzt).2, smul_zero, zero_smul, add_zero]
  have hJ : jNu p kit dat n σ Pm st ω ν x =
      ∑ z ∈ t, etaPart st S z x • trialQ p dat n σ Pm st ω ν z x := by
    unfold jNu
    simp only [hjQ]
    exact updRes_finsum_eq_sum fun z hzt => by rw [(hz z hzt).1, zero_smul]
  have hsum : (∑ᶠ z : Fin d → ℤ, trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x) =
      ∑ z ∈ t, trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x :=
    updRes_finsum_eq_sum fun z hzt => by rw [(hz z hzt).2, smul_zero]
  have htheta : (∑ᶠ z : Fin d → ℤ, etaPart st S z x * capTheta p dat n σ Pm st ω ν z) =
      ∑ z ∈ t, etaPart st S z x * capTheta p dat n σ Pm st ω ν z :=
    updRes_finsum_eq_sum fun z hzt => by rw [(hz z hzt).1, zero_mul]
  rw [hcol, hpsi, hJ]
  unfold gNu
  rw [hsum, htheta, hcoeff, updRes_matTVec_sum, updRes_matTVec_sum]
  funext j
  have hq (z : Fin d → ℤ) : trialQ p dat n σ Pm st ω ν z x j =
      capTheta p dat n σ Pm st ω ν z * dat.f ν x j +
        matTVec (st.coeff ω x) (trialDPhi p dat n σ Pm st ω ν z x) j := by
    have he : trialDPhi p dat n σ Pm st ω ν z x =
        capTheta p dat n σ Pm st ω ν z • dat.dphi ν z x := rfl
    rw [he, updRes_matTVec_smul]
    unfold trialQ
    rw [hcoeff]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
  have hkey : (∑ z ∈ t, matTVec (st.coeff ω x)
        (trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x +
          etaPart st S z x • trialDPhi p dat n σ Pm st ω ν z x) j) -
      (∑ z ∈ t, etaPart st S z x * trialQ p dat n σ Pm st ω ν z x j) =
      (∑ z ∈ t, matTVec (st.coeff ω x)
        (trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x) j) -
      (∑ z ∈ t, etaPart st S z x * capTheta p dat n σ Pm st ω ν z) * dat.f ν x j := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [updRes_matTVec_add, updRes_matTVec_smul _ (etaPart st S z x), hq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  linarith only [hkey]

/-- **`p.update`, Step 1, second identity** (Section 11): on a hole which misses the mask,
`a_nᵗ∇ψ_ν - ∇·𝕛_ν = ξ + 𝐠_ν` a.e. Here `∇ψ_ν` is the product-rule gradient
`updResGradPsi`. -/
theorem updRes_onHole (hd : 3 ≤ d) (hΦ : MollifierSpec kit.mollifier)
    (hG : UpdResGeom p n st) (hA : UpdResAE p kit dat n σ Pm st ω ν)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hν : ν < nSub d)
    {Dj : Fin d → Fin d → Vec d → Vec d}
    (hw : ∀ i j, HasWeakGradientOn univ
      (fun x => jjNu p kit dat n σ Pm st ω ν x i j) (Dj i j))
    (hD : ∀ i j, LocallyIntegrable (fun x => Dj i j x i) volume)
    {D : Hole d} (hDmem : D ∈ holes p st.labels) (hDP : Disjoint D.carrier Pm) :
    ∀ᵐ x ∂volume.restrict D.carrier,
      matTVec (st.coeff ω x) (updResGradPsi p dat n σ Pm st ω ν x) - colDiv Dj x =
        xiLin p kit dat n σ Pm st ω ν D x + gNu p kit dat n σ Pm st ω ν x := by
  let S := substepScale p n (ν + 1)
  refine (ae_restrict_iff' (hG.hole D hDmem).1.measurableSet).mpr ?_
  filter_upwards [updRes_colDiv hd hΦ hG hdat hν hw hD, hA.deta_far, hA.deta_hole D hDmem,
    hA.far, hdat.f_ae_zero_on_mask_and_holes hν.le] with x hcol hdeta hdetaD hfar hf0 hxD
  have hxP : x ∉ Pm := Set.disjoint_left.mp hDP hxD
  have hf : dat.f ν x = 0 := hf0 (Or.inr (mem_iUnion₂.mpr ⟨D, hDmem, hxD⟩))
  have hcoeff : trialCoeff σ Pm st ω x = st.coeff ω x := by
    unfold trialCoeff
    simp only [hxP, ↓reduceIte]
  obtain ⟨t, ht⟩ := updRes_finite_lattice (isCompact_singleton (x := x)) (1.02 * S)
  have heta (z : Fin d → ℤ) : etaPart st S z D.rootCenter = etaPart st S z x :=
    (hG.eta_const hDmem S z hxD).symm
  have hz (z : Fin d → ℤ) (hzt : z ∉ t) : etaPart st S z x = 0 := by
    refine hG.eta_eq_zero ν z fun h => hzt (ht z x (mem_singleton x) ?_)
    exact (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from h).le
  have hIH (z : Fin d → ℤ) : (annInHole p st S z D).Finite :=
    (hG.index_finite S z).subset fun _ hi => hi.1
  have hout (z : Fin d → ℤ) (i : Label d) (hi : i ∈ annIndex p st S z)
      (hn : i ∉ annInHole p st S z D) :
      lamAnn p st i x = 0 ∧ dat.dlam i x = 0 ∧ liftZI p kit dat n σ Pm st ω ν z i x = 0 := by
    have h := hG.root_dichotomy hDmem hi.1 (fun hs => hn ⟨hi, hs⟩) hxD
    exact ⟨hG.lamAnn_eq_zero hi.1 h, hfar z i hi h⟩
  have hres {M : Type} [AddCommMonoid M] (z : Fin d → ℤ) (g : Label d → M)
      (hg : ∀ i ∈ annIndex p st S z, i ∉ annInHole p st S z D → g i = 0) :
      (∑ᶠ i ∈ annIndex p st S z, g i) = ∑ i ∈ (hIH z).toFinset, g i := by
    refine finsum_mem_eq_sum_of_subset g (fun i hi => ?_) fun i hi => ?_
    · refine (hIH z).mem_toFinset.mpr ?_
      by_contra hn
      exact hi.2 (hg i hi.1 hn)
    · exact ((hIH z).mem_toFinset.mp hi).1
  have hterm (z : Fin d → ℤ) : updResGradTerm p dat n σ Pm st ω ν z x =
      etaPart st S z x • (trialDPhi p dat n σ Pm st ω ν z x -
        ∑ i ∈ (hIH z).toFinset, (lamAnn p st i x • trialDPhi p dat n σ Pm st ω ν z x +
          (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) •
            dat.dlam i x)) := by
    unfold updResGradTerm
    rw [hdetaD hxD z, smul_zero, zero_add, hres z]
    intro i hi hn
    rw [(hout z i hi hn).1, (hout z i hi hn).2.1, zero_smul, smul_zero, add_zero]
  have hjQ (z : Fin d → ℤ) : jQ p kit dat n σ Pm st ω ν z x =
      piAnn p st x • trialQ p dat n σ Pm st ω ν z x -
        ∑ i ∈ (hIH z).toFinset, liftZI p kit dat n σ Pm st ω ν z i x := by
    unfold jQ
    rw [hres z]
    exact fun i hi hn => (hout z i hi hn).2.2
  have hpsi : updResGradPsi p dat n σ Pm st ω ν x =
      ∑ z ∈ t, updResGradTerm p dat n σ Pm st ω ν z x :=
    updRes_finsum_eq_sum fun z hzt => by rw [hterm, hz z hzt, zero_smul]
  have hJ : jNu p kit dat n σ Pm st ω ν x =
      ∑ z ∈ t, etaPart st S z x • jQ p kit dat n σ Pm st ω ν z x :=
    updRes_finsum_eq_sum fun z hzt => by
      change etaPart st S z x • _ = 0
      rw [hz z hzt, zero_smul]
  have hxi : xiLin p kit dat n σ Pm st ω ν D x =
      ∑ z ∈ t, etaPart st S z x • ∑ i ∈ (hIH z).toFinset,
        (liftZI p kit dat n σ Pm st ω ν z i x -
          (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) •
            matTVec (st.coeff ω x) (dat.dlam i x)) := by
    unfold xiLin
    refine (finsum_congr fun z => congrArg₂ (· • ·) (heta z)
      (finsum_mem_eq_finite_toFinset_sum _ (hIH z))).trans ?_
    exact updRes_finsum_eq_sum fun z hzt => by rw [hz z hzt, zero_smul]
  have hsum : (∑ᶠ z : Fin d → ℤ, trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun z => by rw [hdetaD hxD z, smul_zero]
  rw [hcol, hpsi, hJ, hxi]
  unfold gNu
  rw [hsum, updRes_matTVec_zero, zero_add, updRes_matTVec_sum]
  have hkey : ∀ z ∈ t, matTVec (st.coeff ω x) (updResGradTerm p dat n σ Pm st ω ν z x) -
      etaPart st S z x • jQ p kit dat n σ Pm st ω ν z x =
      etaPart st S z x • ∑ i ∈ (hIH z).toFinset,
        (liftZI p kit dat n σ Pm st ω ν z i x -
          (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) •
            matTVec (st.coeff ω x) (dat.dlam i x)) := by
    intro z _
    by_cases he : etaPart st S z x = 0
    · rw [hterm, he, zero_smul, zero_smul, zero_smul, updRes_matTVec_zero, sub_zero]
    have hxz : x ∈ eBall (latticePoint z) (1.1 * S) := by
      have h : x ∈ eBall (latticePoint z) (1.02 * S) := by
        by_contra h
        exact he (hG.eta_eq_zero ν z h)
      exact (show vecEuclideanNorm (x - latticePoint z) < 1.02 * S from h).trans
        (by linarith only [hG.scale_pos ν])
    have hPi : piAnn p st x = 1 - ∑ i ∈ (hIH z).toFinset, lamAnn p st i x := by
      have h := hG.unity ν z x hxz
      rw [hres z (fun i => lamAnn p st i x) fun i hi hn => (hout z i hi hn).1] at h
      exact eq_sub_of_add_eq h
    have hq : trialQ p dat n σ Pm st ω ν z x =
        matTVec (st.coeff ω x) (trialDPhi p dat n σ Pm st ω ν z x) := by
      have h : trialDPhi p dat n σ Pm st ω ν z x =
          capTheta p dat n σ Pm st ω ν z • dat.dphi ν z x := rfl
      rw [h, updRes_matTVec_smul]
      unfold trialQ
      rw [hf, zero_add, hcoeff]
    rw [hterm, hjQ, hPi, hq, updRes_matTVec_smul, ← smul_sub]
    congr 1
    have hlin : ∀ i ∈ (hIH z).toFinset,
        matTVec (st.coeff ω x) (lamAnn p st i x • trialDPhi p dat n σ Pm st ω ν z x +
          (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) •
            dat.dlam i x) =
        lamAnn p st i x •
            matTVec (st.coeff ω x) (trialDPhi p dat n σ Pm st ω ν z x) +
          (trialPhi p dat n σ Pm st ω ν z x - meanPhiAnn p dat n σ Pm st ω ν z i) •
            matTVec (st.coeff ω x) (dat.dlam i x) := fun i _ => by
      rw [updRes_matTVec_add, updRes_matTVec_smul, updRes_matTVec_smul]
    rw [updRes_matTVec_sub, updRes_matTVec_sum, Finset.sum_congr rfl hlin,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
    abel
  rw [← Finset.sum_congr rfl hkey, Finset.sum_sub_distrib]
  abel

end IsotropicDrift.Construction

end
