/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Trials
public import IsotropicDrift.Proofs.UpdateCovariance.Kernel
public import IsotropicDrift.Construction.KitSpec

/-!
# The lifts, the currents and the kernel terms under a motion (Section 11)

The lifts `𝐰_{zi}` commute with the motion almost everywhere, by the covariance clause of
Proposition `p.clearing`(i), which applies to data in the domain of the lift only. Hence `𝒥𝐪_z`
and `𝐉_ν` commute almost everywhere, and the convolutions `𝕛_ν`, `𝐠_ν` pointwise.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

namespace UpdCovMotion

variable {d : ℕ} (g : UpdCovMotion d) {st st' : State d} {ω ω' : Realization d}
  (hM : g.Moved st st' ω ω') {p : ConstructionParams d} {n : ℕ}
  (hn : ∀ β ∈ st.labels, β.generation ≤ n)
  (σ : ℝ) (Pm : Set (Vec d)) (dat : UpdateData d) {kit : Kit d} {κ : KitConstants d}
  (hL : LiftSpec κ p kit.lift) (hs : κ.Standing p)
  (hfix : IsFixedObstacleBalls p n (oldBalls p st.labels))

include hM hn hL hs hfix

/-- The lift `𝐰_{zi}` commutes with the motion almost everywhere (`p.clearing`(i)). -/
theorem liftZI_move (ν : ℕ) (z : Fin d → ℤ) (i : Label d)
    (hH : ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation)
    (hdom : ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
      (fun y => vecDot (dat.dlam i y) (trialQ p dat n σ Pm st ω ν z y))) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      liftZI p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) (g.lab i) (g.T x) =
        matVecMul g.O (liftZI p kit dat n σ Pm st ω ν z i x) := by
  have hcov := (hL hs n _ hfix i.center i.radius i.generation hH).2.2.2.1 g.O g.signed g.z _ hdom
  rw [← g.lab_eq_act, ← g.T_apply, ← g.oldBalls_lab p hn, ← hM.labels] at hcov
  have hdatum : (fun y => vecDot ((g.data dat).dlam (g.lab i) y)
        (trialQ p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) y)) =
      actScalar g.O g.z (fun y => vecDot (dat.dlam i y) (trialQ p dat n σ Pm st ω ν z y)) := by
    refine g.funext_T fun y => ?_
    rw [g.actScalar_T, g.liftDatum_move hM hn]
  rw [← hdatum] at hcov
  filter_upwards [(g.ae_iff _).mp hcov] with x hx
  unfold liftZI
  rw [g.actVec_T] at hx
  exact hx

variable (hlift : ∀ ν < nSub d, ∀ z : Fin d → ℤ,
    ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
      ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation ∧
      ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
        (fun y => vecDot (dat.dlam i y) (trialQ p dat n σ Pm st ω ν z y)))
  (hcount : ∀ (S : ℝ) (z : Fin d → ℤ), (annIndex p st S z).Countable)

include hlift hcount

theorem jQ_move {ν : ℕ} (hν : ν < nSub d) (z : Fin d → ℤ) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      jQ p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) (g.T x) =
        matVecMul g.O (jQ p kit dat n σ Pm st ω ν z x) := by
  have h : ∀ᵐ x ∂(volume : Measure (Vec d)),
      ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
        liftZI p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) (g.lab i) (g.T x) =
          matVecMul g.O (liftZI p kit dat n σ Pm st ω ν z i x) :=
    (ae_ball_iff (hcount _ _)).mpr fun i hi =>
      g.liftZI_move hM hn σ Pm dat hL hs hfix ν z i (hlift ν hν z i hi).1 (hlift ν hν z i hi).2
  filter_upwards [h] with x hx
  unfold jQ
  rw [g.piAnn_move hM.labels hn, g.trialQ_move hM hn, g.annIndex_move hM.labels hn,
    finsum_mem_image g.lab.injective.injOn, g.matVecMul_O_sub, g.matVecMul_O_smul,
    finsum_mem_congr rfl hx, g.matVecMul_O_finsum]
  refine congrArg _ (finsum_congr fun i => ?_)
  rw [g.matVecMul_O_finsum]

/-- The current `𝐉_ν` commutes with the motion almost everywhere. -/
theorem jNu_move {ν : ℕ} (hν : ν < nSub d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      jNu p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.T x) =
        matVecMul g.O (jNu p kit dat n σ Pm st ω ν x) := by
  have h : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ z : Fin d → ℤ,
      jQ p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) (g.T x) =
        matVecMul g.O (jQ p kit dat n σ Pm st ω ν z x) :=
    ae_all_iff.mpr fun z => g.jQ_move hM hn σ Pm dat hL hs hfix hlift hcount hν z
  filter_upwards [h] with x hx
  unfold jNu
  rw [← finsum_comp_equiv g.lat, g.matVecMul_O_finsum]
  refine finsum_congr fun z => ?_
  rw [g.etaPart_move hM.labels, hx, g.matVecMul_O_smul]

theorem jNu_move_coord {ν : ℕ} (hν : ν < nSub d) (k : Fin d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      jNu p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.T x) (g.perm k) =
        g.sgn k * jNu p kit dat n σ Pm st ω ν x k := by
  filter_upwards [g.jNu_move hM hn σ Pm dat hL hs hfix hlift hcount hν] with x hx
  rw [hx, g.coord_O]

variable (hΦ : ∀ x y : Vec d, vecEuclideanNorm x = vecEuclideanNorm y →
  kit.mollifier x = kit.mollifier y)

include hΦ

/-- The skew potential `𝕛_ν` commutes with the motion (Section 11). -/
theorem jjNu_move {ν : ℕ} (hν : ν < nSub d) (x : Vec d) :
    jjNu p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.T x) =
      g.O * jjNu p kit dat n σ Pm st ω ν x * g.O.transpose := by
  ext a b
  obtain ⟨i, rfl⟩ := g.perm.surjective a
  obtain ⟨j, rfl⟩ := g.perm.surjective b
  rw [g.coord_conj]
  unfold jjNu
  simp only [Matrix.of_apply]
  rw [g.integral_dGammaS_move kit hΦ _
      (g.jNu_move_coord hM hn σ Pm dat hL hs hfix hlift hcount hν i),
    g.integral_dGammaS_move kit hΦ _
      (g.jNu_move_coord hM hn σ Pm dat hL hs hfix hlift hcount hν j)]
  ring

/-- The field `𝐠_ν` commutes with the motion (Section 11). -/
theorem gNu_move {ν : ℕ} (hν : ν < nSub d) (x : Vec d) :
    gNu p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.T x) =
      matVecMul g.O (gNu p kit dat n σ Pm st ω ν x) := by
  have h1 : (∑ᶠ z : Fin d → ℤ, trialPhi p (g.data dat) n σ (g.T '' Pm) st' ω' ν z (g.T x) •
        (g.data dat).deta ν z (g.T x)) =
      matVecMul g.O (∑ᶠ z : Fin d → ℤ, trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x) := by
    rw [← finsum_comp_equiv g.lat, g.matVecMul_O_finsum]
    refine finsum_congr fun z => ?_
    rw [g.trialPhi_move hM hn, g.data_deta, g.matVecMul_O_smul]
  have h2 : (fun j => ∫ y, mollifierScaled kit.mollifier (substepScale p n (ν + 1)) (g.T x - y) *
        jNu p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν y j) =
      matVecMul g.O (fun j => ∫ y, mollifierScaled kit.mollifier (substepScale p n (ν + 1))
        (x - y) * jNu p kit dat n σ Pm st ω ν y j) := by
    funext a
    obtain ⟨j, rfl⟩ := g.perm.surjective a
    rw [g.coord_O]
    exact g.integral_mollifier_move kit hΦ _
      (g.jNu_move_coord hM hn σ Pm dat hL hs hfix hlift hcount hν j) x
  have h3 : (fun j => ∫ y, dGammaS kit (substepScale p n (ν + 1)) (g.T x - y) j *
        (g.data dat).divJ ν y) =
      matVecMul g.O (fun j => ∫ y, dGammaS kit (substepScale p n (ν + 1)) (x - y) j *
        dat.divJ ν y) := by
    funext a
    obtain ⟨j, rfl⟩ := g.perm.surjective a
    rw [g.coord_O]
    have h := g.integral_dGammaS_move kit hΦ (substepScale p n (ν + 1)) (f := dat.divJ ν)
      (f' := (g.data dat).divJ ν) (c := 1) (Filter.Eventually.of_forall fun y => by
        rw [g.data_divJ, one_mul]) x j
    rwa [mul_one] at h
  unfold gNu
  rw [h1, h2, h3, g.trialCoeff_move hM, g.matTVec_conj, g.matVecMul_O_sub, g.matVecMul_O_add]

omit hΦ in
/-- The datum `ξ` of the linear correction commutes with the motion almost everywhere. -/
theorem xiLin_move {ν : ℕ} (hν : ν < nSub d) (D : Hole d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      xiLin p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.hole D) (g.T x) =
        matVecMul g.O (xiLin p kit dat n σ Pm st ω ν D x) := by
  have h : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ z : Fin d → ℤ,
      ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
        liftZI p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) (g.lab i) (g.T x) =
          matVecMul g.O (liftZI p kit dat n σ Pm st ω ν z i x) :=
    ae_all_iff.mpr fun z => (ae_ball_iff (hcount _ _)).mpr fun i hi =>
      g.liftZI_move hM hn σ Pm dat hL hs hfix ν z i (hlift ν hν z i hi).1 (hlift ν hν z i hi).2
  filter_upwards [h] with x hx
  unfold xiLin
  rw [← finsum_comp_equiv g.lat, g.matVecMul_O_finsum]
  refine finsum_congr fun z => ?_
  rw [g.hole_rootCenter, g.etaPart_move hM.labels, g.annInHole_move hM.labels hn,
    finsum_mem_image g.lab.injective.injOn, g.matVecMul_O_smul, g.matVecMul_O_finsum]
  refine congrArg _ (finsum_congr fun i => ?_)
  rw [g.matVecMul_O_finsum]
  refine finsum_congr fun hi => ?_
  rw [hx z i hi.1, g.trialPhi_move hM hn, g.meanPhiAnn_move hM hn, g.data_dlam,
    g.coeff_move hM, g.matTVec_conj, g.matVecMul_O_sub, g.matVecMul_O_smul]

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
