/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.InstallI.GroupResidual
public import IsotropicDrift.Proofs.InstallI.Outside
public import IsotropicDrift.Proofs.InstallI.Transfer
public import IsotropicDrift.Construction.KitSpec
import IsotropicDrift.Foundations.RunObligations.InstallFactors
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.Merge.Repair

/-!
# Proposition `p.install`(i): the residual identities for a fixed history (Section 13)

The residual of the installed pair `next` of `InstallRel` is, for any witnesses `w`,
`(g_γ - ζ_γ u_γ θ_γ) e'_t + 𝐫_γ` a.e. on each repair ball, `e'_t` a.e. off the repair balls and
zero a.e. on the new region.
-/

public section

namespace IsotropicDrift.Construction

open PDE MeasureTheory Filter Set
open scoped ENNReal

variable {d : ℕ}

/-- The three residual identities of `p.install`(i) for any witnesses (Section 13). -/
theorem RepairCtx.installed_residuals (hd : 3 ≤ d) (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    {κ : KitConstants d} (hp : κ.Standing c.p)
    (hkit : SweepSpec κ c.p kit.sweepQ kit.sweepTheta)
    (hpair : IsIncreasingPairBalls c.p n
      (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩))
    (hinput : ∀ γ ∈ c.admitted n, ∀ w, c.IsWitness n γ w →
      let Us := dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩
      let Vs := dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩
      let dom := SweepDomain.inward (1.8 * γ.radius)
      SweepInput Us Vs γ.center (1.50 * γ.radius) dom
        (activeUnion Us Vs γ.center (1.50 * γ.radius) dom (c.current n γ w)) (c.current n γ w))
    (hagree : ∀ γ ∈ c.admitted n, ∀ w w', c.IsWitness n γ w → c.IsWitness n γ w' →
      w.u =ᵐ[volume.restrict (repairBall γ)] w'.u ∧
        w.du =ᵐ[volume.restrict (repairBall γ)] w'.du)
    (hcut : ∀ γ ∈ c.admitted n, (∀ x ∈ eBall γ.center (1.26 * γ.radius), c.zeta n γ x = 1) ∧
      tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius))
    (hgeom : ∀ γ ∈ c.admitted n, 0 < γ.radius ∧ ∀ α ∈ γ.ancestry,
      eBall α.center (3.5 * (cRad d * α.radius)) ⊆ eBall γ.center (1.26 * γ.radius) ∧
        ∀ x ∈ eBall α.center (3.5 * (cRad d * α.radius)), c.theta n γ x = 1)
    (hUpd : (c.upd n).IsRepresentative) {next : FieldPair d} (hnext : next.IsRepresentative)
    (hs : c.InstallRel kit n next) (w : GroupBall d → InstallWitness d)
    (hw : ∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) :
    (∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (repairBall γ)),
      gaugedDrift c.ω.a (c.ω.b (c.p.S.m (n + 1))) next.rho next.drho next.dh x =
        (c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x) • c.eNew n x +
          c.rGroup kit n γ (w γ) x) ∧
    (∀ᵐ x ∂(volume : Measure (Vec d)), (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
      gaugedDrift c.ω.a (c.ω.b (c.p.S.m (n + 1))) next.rho next.drho next.dh x = c.eNew n x) ∧
    (∀ᵐ x ∂(volume.restrict (c.newRegion n)),
      gaugedDrift c.ω.a (c.ω.b (c.p.S.m (n + 1))) next.rho next.drho next.dh x = 0) := by
  have hdis : (c.admitted n).PairwiseDisjoint repairBall := fun _ hγ _ hγ' hne =>
    c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n hγ.2.1 hγ'.2.1 hne
  obtain ⟨hρ, hh⟩ := c.installRel_values_of_witness kit n hp hkit hpair hinput hagree hs w hw
  have hgroup : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (repairBall γ)),
      gaugedDrift c.ω.a (c.ω.b (c.p.S.m (n + 1))) next.rho next.drho next.dh x =
        (c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x) • c.eNew n x +
          c.rGroup kit n γ (w γ) x := by
    intro γ hγ
    have hV : IsOpen (repairBall γ) := isOpen_eBall _ _
    have hρ' : next.rho =ᵐ[volume.restrict (repairBall γ)]
        fun x => c.gGroup n γ (w γ) x * (c.upd n).rho x := by
      filter_upwards [ae_restrict_of_ae hρ, ae_restrict_mem hV.measurableSet] with x hx hxV
      rw [hx, (c.installFactors_on_repairBall kit n w hdis hγ hxV).1]
    have hh' : ∀ i j, (fun x => next.h x i j) =ᵐ[volume.restrict (repairBall γ)]
        fun x => c.gGroup n γ (w γ) x * (c.upd n).h x i j + c.haddGroup kit n γ (w γ) x i j := by
      intro i j
      filter_upwards [ae_restrict_of_ae hh, ae_restrict_mem hV.measurableSet] with x hx hxV
      obtain ⟨h1, h2⟩ := c.installFactors_on_repairBall kit n w hdis hγ hxV
      rw [hx, h1, h2]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hP : ∃ DP, IsW1pMat (2 * d : ℕ) (eBall γ.center (1.50 * γ.radius))
        (c.pGroup kit n γ (w γ)) DP ∧
        ∀ᵐ x ∂(volume.restrict (eBall γ.center (1.50 * γ.radius))),
          colDiv DP x = c.current n γ (w γ) x := by
      obtain ⟨DQ, DΘ, -, -, hΘ, -, hdiv, -⟩ := ((hkit hp n).1 _ _ hpair γ.center
        (1.50 * γ.radius) (SweepDomain.inward (1.8 * γ.radius)) _).1 _
        (hinput γ hγ (w γ) (hw γ hγ))
      exact ⟨DΘ, hΘ, hdiv⟩
    exact c.residual_on_group hd kit n (hgeom γ hγ).1 (hw γ hγ) (hcut γ hγ).2 hUpd hnext hρ' hh' hP
  refine ⟨hgroup, ?_, ?_⟩
  · filter_upwards [c.residual_off_balls hd kit n hUpd hnext w hρ hh] with x hx using hx
  · have hcount : (c.admitted n).Countable :=
      hdis.countable_of_isOpen (fun γ _ => isOpen_eBall γ.center (2 * γ.radius)) (fun γ hγ => by
        refine ⟨γ.center, ?_⟩
        change vecEuclideanNorm (γ.center - γ.center) < 2 * γ.radius
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        linarith only [(hgeom γ hγ).1])
    have hopen : IsOpen (c.newRegion n) := by
      unfold RepairCtx.newRegion
      exact isOpen_biUnion fun γ _ => isOpen_biUnion fun α _ => isOpen_eBall _ _
    have hz : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (eBall γ.center (1.26 * γ.radius))),
        (w γ).dzeta x = 0 := by
      intro γ hγ
      have hO : IsOpen (eBall γ.center (1.26 * γ.radius)) := isOpen_eBall _ _
      have hzl := c.locSob_zeta n γ hO (hw γ hγ).2.2.2.1 (hw γ hγ).2.2.2.2
      have h0 : LocSob (eBall γ.center (1.26 * γ.radius)) (fun _ : Vec d => (1 : ℝ))
          (fun _ => 0) := LocSob.const hd hO 1
      have := LocSob.grad_ae_eq hd hO hzl h0
        (ae_restrict_of_forall_mem hO.measurableSet (hcut γ hγ).1)
      filter_upwards [this] with x hx
      exact hx
    rw [ae_restrict_iff' hopen.measurableSet]
    have h1 : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ γ ∈ c.admitted n, x ∈ repairBall γ →
        gaugedDrift c.ω.a (c.ω.b (c.p.S.m (n + 1))) next.rho next.drho next.dh x =
          (c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x) • c.eNew n x +
            c.rGroup kit n γ (w γ) x :=
      (ae_ball_iff hcount).mpr fun γ hγ =>
        (ae_restrict_iff' (isOpen_eBall _ _).measurableSet).mp (hgroup γ hγ)
    have h2 : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ γ ∈ c.admitted n,
        x ∈ eBall γ.center (1.26 * γ.radius) → (w γ).dzeta x = 0 :=
      (ae_ball_iff hcount).mpr fun γ hγ =>
        (ae_restrict_iff' (isOpen_eBall _ _).measurableSet).mp (hz γ hγ)
    filter_upwards [h1, h2] with x hx1 hx2 hxN
    obtain ⟨γ, hγ, hxγ⟩ := mem_iUnion₂.mp hxN
    obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.mp hxγ
    obtain ⟨hR, hα'⟩ := hgeom γ hγ
    obtain ⟨hsub, hθ⟩ := hα' α hα
    have x1 := hsub hxα
    have hζ := (hcut γ hγ).1 x x1
    have hθx := hθ x hxα
    have hdz := hx2 γ hγ x1
    have hxn : vecEuclideanNorm (x - γ.center) < 1.26 * γ.radius := x1
    have hV : x ∈ repairBall γ := by
      change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
      linarith only [hxn, hR]
    have hB : x ∈ eBall γ.center (1.50 * γ.radius) := by
      change vecEuclideanNorm (x - γ.center) < 1.50 * γ.radius
      linarith only [hxn, hR]
    rw [hx1 γ hγ hV]
    have hg : c.gGroup n γ (w γ) x = (w γ).u x := by
      simp only [RepairCtx.gGroup, ite_eq_left hV, hζ]
      ring
    have hr : c.rGroup kit n γ (w γ) x = 0 := by
      simp only [RepairCtx.rGroup, ite_eq_left hB, hdz]
      funext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matVecMul_apply, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, sub_self]
    rw [hr, hg, hζ, hθx]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring

end IsotropicDrift.Construction

end
