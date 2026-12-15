/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Trials
import IsotropicDrift.Proofs.UpdateSubstepLocal.Weak
import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Foundations.UpdateKernel.Gradient
import IsotropicDrift.Foundations.UpdateKernel.Distribution

/-!
# Locality of the fields of one substep (Section 11)

At two realizations whose inputs and `f_ν` agree within `8.1 S` of a point `w`, `S = s_{ν+1}`:
`η_z` and `∇η_z` agree on `B_{1.05 S}(w)`, and so do `𝐉_ν` and `∇·𝐉_ν`; on `B_{.02 S}(w)` the
fields `ψ_ν`, `𝕛_ν` and `𝐠_ν` agree ("the kernel `Γ_S`").
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations.UpdateKernel

variable {d : ℕ}

/-- The convolutions with kernels supported in `B_S` of fields which agree a.e. on
`B_{1.05 S}(w)` agree on `B_{.02 S}(w)`. -/
theorem subLoc_convolution_eq {S : ℝ} (hS : 0 < S) {w x : Vec d}
    (hx : vecEuclideanNorm (x - w) < 0.02 * S) {k f g : Vec d → ℝ}
    (hk : ∀ v : Vec d, S ≤ vecEuclideanNorm v → k v = 0)
    (hfg : ∀ᵐ y ∂(volume : Measure (Vec d)), y ∈ eBall w (1.05 * S) → f y = g y) :
    ∫ y, k (x - y) * f y = ∫ y, k (x - y) * g y := by
  refine integral_congr_ae ?_
  filter_upwards [hfg] with y hy
  by_cases h : S ≤ vecEuclideanNorm (x - y)
  · rw [hk _ h, zero_mul, zero_mul]
  have h1 := subLoc_euclid_tri y x w
  rw [vecEuclideanNorm_sub_comm y x] at h1
  rw [hy (show vecEuclideanNorm (y - w) < 1.05 * S by
    linarith only [h1, hx, lt_of_not_ge h, hS])]

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {σ : ℝ} {Pm Pm' : Set (Vec d)} {st st' : State d}
  {ω ω' : Realization d} {dat dat' : UpdateData d} {V : Set (Vec d)} {ν : ℕ} {w : Vec d}

include F

/-- All the weights `η_z` agree on `B_{1.05 S}(w)`. -/
theorem etaPart_eq_near (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w)
    {x : Vec d} (hx : vecEuclideanNorm (x - w) < 1.05 * substepScale p n (ν + 1))
    (z : Fin d → ℤ) :
    etaPart st (substepScale p n (ν + 1)) z x = etaPart st' (substepScale p n (ν + 1)) z x := by
  have hS := (F.substep_scale h.side.adm ν).1
  have hSr := (F.substep_scale h.side.adm ν).2
  have hr := F.r_pos n
  exact F.etaPart_eq h.side.adm h.side'.adm hSr
    (h.labelsAt hx.le (by linarith only [hSr, hr, hS])) z

/-- All the weak gradients `∇η_z` agree on `B_{1.05 S}(w)`. -/
theorem deta_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall w (1.05 * substepScale p n (ν + 1)) →
        ∀ z : Fin d → ℤ, dat.deta ν z x = dat'.deta ν z x := by
  have key (z : Fin d → ℤ) : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall w (1.05 * substepScale p n (ν + 1)) → dat.deta ν z x = dat'.deta ν z x := by
    have h1 := h.side.data.2.2.2.1 ν h.lt z
    have h2 := h.side'.data.2.2.2.1 ν h.lt z
    exact subLoc_weakGrad_ae (eBall_isOpen _ _)
      (F.etaContinuous n st h.side.adm ν z).locallyIntegrable
      (F.etaContinuous n st' h.side'.adm ν z).locallyIntegrable h1.1 h2.1 h1.2 h2.2
      fun x hx => F.etaPart_eq_near h hx z
  filter_upwards [ae_all_iff.mpr key] with x hx hxB z
  exact hx z hxB

/-- A lattice point whose weight is nonzero at a point near `w` is near `w`. -/
theorem latticePoint_near_of_etaPart_ne {st : State d}
    (hH : IsAdmissibleHierarchy p.S n st.labels) {ν : ℕ} {z : Fin d → ℤ} {x : Vec d}
    (h : etaPart st (substepScale p n (ν + 1)) z x ≠ 0) :
    vecEuclideanNorm (x - latticePoint z) < 1.02 * substepScale p n (ν + 1) :=
  (F.geom n st hH).eta_support ν z (subset_tsupport _ h)

/-- **`𝐉_ν`** agrees on `B_{1.05 S}(w)` (Section 11). -/
theorem jNu_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall w (1.05 * substepScale p n (ν + 1)) →
        jNu p kit dat n σ Pm st ω ν x = jNu p kit dat' n σ Pm' st' ω' ν x := by
  have hS := (F.substep_scale h.side.adm ν).1
  have key (z : Fin d → ℤ) : ∀ᵐ x ∂(volume : Measure (Vec d)),
      vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1) →
        x ∈ eBall (latticePoint z) (4 * substepScale p n (ν + 1)) →
          jQ p kit dat n σ Pm st ω ν z x = jQ p kit dat' n σ Pm' st' ω' ν z x := by
    by_cases hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1)
    · exact (F.jQ_ae h hz).mono fun _ hx _ => hx
    · exact Filter.Eventually.of_forall fun _ hz' => absurd hz' hz
  filter_upwards [ae_all_iff.mpr key] with x hx hxB
  have hxw : vecEuclideanNorm (x - w) < 1.05 * substepScale p n (ν + 1) := hxB
  unfold jNu
  refine finsum_congr fun z => ?_
  rw [← F.etaPart_eq_near h hxw z]
  by_cases h0 : etaPart st (substepScale p n (ν + 1)) z x = 0
  · rw [h0, zero_smul, zero_smul]
  have hxz := F.latticePoint_near_of_etaPart_ne h.side.adm h0
  have h1 := subLoc_euclid_tri (latticePoint z) x w
  rw [vecEuclideanNorm_sub_comm (latticePoint z) x] at h1
  have hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1) := by
    linarith only [h1, hxz, hxw, hS]
  rw [hx z hz (show vecEuclideanNorm (x - latticePoint z) < 4 * substepScale p n (ν + 1) by
    linarith only [hxz, hS])]

/-- **`∇·𝐉_ν`** agrees on `B_{1.05 S}(w)` (Section 11). -/
theorem divJ_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall w (1.05 * substepScale p n (ν + 1)) → dat.divJ ν x = dat'.divJ ν x :=
  subLoc_weakDiv_ae (eBall_isOpen _ _) (h.side.data.2.2.2.2.1 ν h.lt).2.1
    (h.side'.data.2.2.2.2.1 ν h.lt).2.1 (F.jNu_ae h)

theorem dGammaS_vanishes {S : ℝ} (hS : 0 < S) (j : Fin d) (v : Vec d)
    (hv : S ≤ vecEuclideanNorm v) : dGammaS kit S v j = 0 := by
  have hΦ : MollifierSpec kit.mollifier := by
    rw [F.spec.2.2.2.2.2.2.2.1]
    exact κ.mollifier_spec
  rw [dGammaS_eq_zero_off_open_ball F.dim kit hΦ hS fun h =>
    absurd ((mem_euclideanBall_iff_vecEuclideanNorm_lt hS).mp h)
      (by rw [sub_zero]; exact not_lt.mpr hv)]
  rfl

/-- **The matrix field `𝕛_ν`** agrees at every point of `B_{.02 S}(w)` (Section 11). -/
theorem jjNu_eq (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w) {x : Vec d}
    (hx : vecEuclideanNorm (x - w) < 0.02 * substepScale p n (ν + 1)) :
    jjNu p kit dat n σ Pm st ω ν x = jjNu p kit dat' n σ Pm' st' ω' ν x := by
  have hS := (F.substep_scale h.side.adm ν).1
  have key (i j : Fin d) :
      (∫ y, dGammaS kit (substepScale p n (ν + 1)) (x - y) j *
          jNu p kit dat n σ Pm st ω ν y i) =
        ∫ y, dGammaS kit (substepScale p n (ν + 1)) (x - y) j *
          jNu p kit dat' n σ Pm' st' ω' ν y i :=
    subLoc_convolution_eq hS hx (k := fun v => dGammaS kit (substepScale p n (ν + 1)) v j)
      (fun v hv => F.dGammaS_vanishes hS j v hv)
      ((F.jNu_ae h).mono fun y hy hyB => by rw [hy hyB])
  unfold jjNu
  ext i j
  simp only [Matrix.of_apply, key]

/-- **`ψ_ν`** agrees a.e. on `B_{.02 S}(w)` (Section 11). -/
theorem psiNu_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall w (0.02 * substepScale p n (ν + 1)) →
        psiNu p dat n σ Pm st ω ν x = psiNu p dat' n σ Pm' st' ω' ν x := by
  have hS := (F.substep_scale h.side.adm ν).1
  have key (z : Fin d → ℤ) : ∀ᵐ x ∂(volume : Measure (Vec d)),
      vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1) →
        x ∈ eBall (latticePoint z) (4 * substepScale p n (ν + 1)) →
          wPhi p dat n σ Pm st ω ν z x = wPhi p dat' n σ Pm' st' ω' ν z x := by
    by_cases hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1)
    · exact (F.wPhi_ae h hz).mono fun _ hx _ => hx
    · exact Filter.Eventually.of_forall fun _ hz' => absurd hz' hz
  filter_upwards [ae_all_iff.mpr key] with x hx hxB
  have hxw : vecEuclideanNorm (x - w) < 0.02 * substepScale p n (ν + 1) := hxB
  unfold psiNu
  refine finsum_congr fun z => ?_
  rw [← F.etaPart_eq_near h (hxw.trans_le (by linarith only [hS])) z]
  by_cases h0 : etaPart st (substepScale p n (ν + 1)) z x = 0
  · rw [h0, zero_mul, zero_mul]
  have hxz := F.latticePoint_near_of_etaPart_ne h.side.adm h0
  have h1 := subLoc_euclid_tri (latticePoint z) x w
  rw [vecEuclideanNorm_sub_comm (latticePoint z) x] at h1
  have hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1) := by
    linarith only [h1, hxz, hxw, hS]
  rw [hx z hz (show vecEuclideanNorm (x - latticePoint z) < 4 * substepScale p n (ν + 1) by
    linarith only [hxz, hS])]

/-- The products `φ_z ∇η_z` agree a.e. on `B_{.02 S}(w)`, for every `z`. -/
theorem trialPhi_smul_deta_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall w (0.02 * substepScale p n (ν + 1)) → ∀ z : Fin d → ℤ,
        trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x =
          trialPhi p dat' n σ Pm' st' ω' ν z x • dat'.deta ν z x := by
  have hS := (F.substep_scale h.side.adm ν).1
  set S := substepScale p n (ν + 1) with hSdef
  have key (z : Fin d → ℤ) : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ eBall w (0.02 * S) →
      trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x =
        trialPhi p dat' n σ Pm' st' ω' ν z x • dat'.deta ν z x := by
    by_cases hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * S
    · filter_upwards [F.trialFields_ae h hz, F.deta_ae h] with x h1 h2 hxB
      have hxw : vecEuclideanNorm (x - w) < 0.02 * S := hxB
      have h3 := subLoc_euclid_tri x w (latticePoint z)
      rw [vecEuclideanNorm_sub_comm w (latticePoint z)] at h3
      rw [(h1 (show vecEuclideanNorm (x - latticePoint z) < 6 * S by
        linarith only [h3, hxw, hz, hS])).1,
        h2 (show vecEuclideanNorm (x - w) < 1.05 * S by linarith only [hxw, hS]) z]
    · -- far from `w` both weights vanish near `w`, hence so do their weak gradients
      have zero {s : State d} (hs : IsAdmissibleHierarchy p.S n s.labels)
          {de : Vec d → Vec d} (hde : HasWeakGradientOn univ (etaPart s S z) de)
          (hdeL : VecMemLp ⊤ univ de) :
          ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ eBall w (0.02 * S) → de x = 0 := by
        have h0 : ∀ x ∈ eBall w (0.02 * S), etaPart s S z x = 0 := by
          intro x hx
          by_contra h0
          have hxw : vecEuclideanNorm (x - w) < 0.02 * S := hx
          have hxz : vecEuclideanNorm (x - latticePoint z) < 1.02 * S :=
            F.latticePoint_near_of_etaPart_ne hs (ν := ν) h0
          have h1 := subLoc_euclid_tri (latticePoint z) x w
          rw [vecEuclideanNorm_sub_comm (latticePoint z) x] at h1
          exact hz (by linarith only [h1, hxz, hxw, hS])
        have hz0 : HasWeakGradientOn univ (fun _ : Vec d => (0 : ℝ)) (fun _ => 0) := by
          intro i φ _ _ _
          simp only [zero_mul, integral_zero, Pi.zero_apply, neg_zero]
        refine subLoc_weakGrad_ae (u' := fun _ => (0 : ℝ)) (D' := fun _ => 0)
          (eBall_isOpen _ _) (F.etaContinuous n s hs ν z).locallyIntegrable
          (locallyIntegrable_const 0) hdeL (fun i => MemLp.zero) hde hz0 h0
      have h1 := h.side.data.2.2.2.1 ν h.lt z
      have h2 := h.side'.data.2.2.2.1 ν h.lt z
      filter_upwards [zero h.side.adm h1.2 h1.1, zero h.side'.adm h2.2 h2.1] with x e1 e2 hx
      rw [e1 hx, e2 hx, smul_zero, smul_zero]
  filter_upwards [ae_all_iff.mpr key] with x hx hxB z
  exact hx z hxB

/-- **`𝐠_ν`** agrees a.e. on `B_{.02 S}(w)` (Section 11). -/
theorem gNu_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall w (0.02 * substepScale p n (ν + 1)) →
        gNu p kit dat n σ Pm st ω ν x = gNu p kit dat' n σ Pm' st' ω' ν x := by
  have hS := (F.substep_scale h.side.adm ν).1
  have hΦ : MollifierSpec kit.mollifier := by
    rw [F.spec.2.2.2.2.2.2.2.1]
    exact κ.mollifier_spec
  filter_upwards [F.trialPhi_smul_deta_ae h, h.agree.trialCoeff_ae σ] with x h1 h2 hxB
  have hxw : vecEuclideanNorm (x - w) < 0.02 * substepScale p n (ν + 1) := hxB
  have hxV : x ∈ V := h.mem hxw (by linarith only [hS])
  have c1 : (fun j => ∫ y, mollifierScaled kit.mollifier (substepScale p n (ν + 1)) (x - y) *
        jNu p kit dat n σ Pm st ω ν y j) =
      fun j => ∫ y, mollifierScaled kit.mollifier (substepScale p n (ν + 1)) (x - y) *
        jNu p kit dat' n σ Pm' st' ω' ν y j := by
    funext j
    exact subLoc_convolution_eq hS hxw
      (k := mollifierScaled kit.mollifier (substepScale p n (ν + 1)))
      (fun v hv => mollifierScaled_eq_zero hΦ hS hv)
      ((F.jNu_ae h).mono fun y hy hyB => by rw [hy hyB])
  have c2 : (fun j => ∫ y, dGammaS kit (substepScale p n (ν + 1)) (x - y) j * dat.divJ ν y) =
      fun j => ∫ y, dGammaS kit (substepScale p n (ν + 1)) (x - y) j * dat'.divJ ν y := by
    funext j
    exact subLoc_convolution_eq hS hxw
      (k := fun v => dGammaS kit (substepScale p n (ν + 1)) v j)
      (fun v hv => F.dGammaS_vanishes hS j v hv) (F.divJ_ae h)
  unfold gNu
  rw [h2 hxV, finsum_congr (h1 hxB), c1, c2]

end SubLocScales

end IsotropicDrift.Construction

end
