/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage3.FlatPairing
public import IsotropicDrift.Construction.KitFlat
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentSolution
import IsotropicDrift.Foundations.ConstitutiveCore.SamplingCutoff
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.UpdateStage3.Tools
import IsotropicDrift.Proofs.UpdateStage3.Algebra
import PDEFoundation.Sobolev.ClassicalGradient
import PDEFoundation.Sobolev.H1.Smooth
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Stage 3: flattening on a cell against `(ṽ - c) ∇π_W` (Section 11)

`stage3_cell_flat`: for the current representative `𝐪̂` of the constitutive theorem on `2W`,
`∫_{2W} (𝐪̂ - 𝐪)·(ṽ - c)∇π_W = 0` whenever `ṽ` is constant on every ball `B_β(3.20)`: the field
`(ṽ - c)∇π_W` is the gradient of an `H¹` function on every sampling ball
`B_{3 r̂_β/4}(x_β) ⊆ B_β(3.20)`.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- **Flattening against `(ṽ - c)∇π_W` on a cell.** -/
theorem stage3_cell_flat {κ : KitConstants d} {p : ConstructionParams d} {N : ℕ}
    {H0 : Set (Label d)} {kit : Kit d} (hH0 : IsAdmissibleHierarchy p.S N H0)
    (hsupp : ∀ β ∈ H0, tsupport (sampCutoff H0 (sampLabel β)) ⊆
      closedEBall β.center (0.51 * (cRad d * β.radius)))
    (hflat : FlatSpec κ kit.currentRep) {xW : Vec d} {H : ℝ}
    (ut : H1Function (cube xW (2 * H))) (c : ℝ) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hconst : ∀ γ ∈ H0, ∃ c' : ℝ, ∀ᵐ x ∂volume,
      x ∈ eBall γ.center (3.20 * (cRad d * γ.radius)) → ut.toFun x = c')
    {q : Vec d → Vec d} (hq2 : VecMemLp 2 (cube xW (2 * H)) q)
    (heq : ∀ ψ : H10Function (cube xW (2 * H)),
      ∫ x in cube xW (2 * H), vecDot (q x) (ψ.grad x) = ∫ x in cube xW (2 * H), (0 : ℝ) * ψ.toFun x) :
    ∫ x in cube xW (2 * H), vecDot (constitutiveQhat kit H0 (cube xW (2 * H)) q (fun _ => 0) x - q x)
      ((ut.toFun x - c) • classicalGradient φ x) = 0 := by
  classical
  have hQc := IsotropicDrift.Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW (2 * H)
  have hQo : IsOpen (cube xW (2 * H)) := hQc.isOpen
  have hQb := hQc.isBoundedDomain.isBounded
  have hfin2 : IsFiniteMeasure (volume.restrict (cube xW (2 * H))) := hQc.isFiniteMeasure_volumeOn
  set τ : Vec d → Vec d := fun x => (ut.toFun x - c) • classicalGradient φ x with hτ
  have hφi : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ φ z (basisVec i)) := fun i =>
    (hφ.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  have hφic : ∀ i, HasCompactSupport (fun z => fderiv ℝ φ z (basisVec i)) := fun i =>
    hφc.fderiv_apply ℝ _
  have hτ2 : VecMemLp 2 (cube xW (2 * H)) τ := by
    intro i
    have hg : MemLp (fun x => fderiv ℝ φ x (basisVec i)) ⊤
        (volume.restrict (cube xW (2 * H))) :=
      ((hφi i).continuous).memLp_top_of_hasCompactSupport (hφic i) _
    have hf : MemLp (fun x => ut.toFun x - c) 2 (volume.restrict (cube xW (2 * H))) :=
      ut.memL2.sub (memLp_const _)
    have : MemLp ((fun x => fderiv ℝ φ x (basisVec i)) * fun x => ut.toFun x - c) 2
        (volume.restrict (cube xW (2 * H))) := hg.mul hf
    refine this.ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply, hτ, Pi.smul_apply, smul_eq_mul, classicalGradient_apply]
    ring
  have hweak := IsotropicDrift.Foundations.ConstitutiveCore.constitutiveQhat_weak_and_local_pairing
    hH0 hQo hQb hsupp hflat hq2 (f := fun _ => 0) MemLp.zero heq
  have hqh2 : VecMemLp 2 (cube xW (2 * H))
      (constitutiveQhat kit H0 (cube xW (2 * H)) q (fun _ => 0)) := hweak.1
  have hSat : ∀ x ∈ cube xW (2 * H), x ∈ fillBalls H0 10 →
      closure (connectedComponentIn (fillBalls H0 10) x) ⊆ cube xW (2 * H) →
      connectedComponentIn (fillBalls H0 10) x ⊆ cube xW (2 * H) :=
    fun x _ _ h => subset_closure.trans h
  have hτb : ∀ γ ∈ H0, eBall γ.center (10 * (cRad d * γ.radius)) ⊆ cube xW (2 * H) →
      ∃ ψ : H1Function (eBall (sampLabel γ).center (sampLabel γ).radius),
        ∀ᵐ x ∂volume.restrict (eBall (sampLabel γ).center (sampLabel γ).radius),
          τ x = ψ.grad x := by
    intro γ hγ _
    obtain ⟨c', hc'⟩ := hconst γ hγ
    have hr : 0 < (sampLabel γ).radius := by
      change 0 < 3 / 4 * (cRad d * γ.radius)
      have := IsotropicDrift.Foundations.ConstitutiveCore.expanded_radius_pos hH0 hγ
      positivity
    have hBe : eBall (sampLabel γ).center (sampLabel γ).radius =
        euclideanBall (sampLabel γ).center (sampLabel γ).radius := by
      ext x
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm
    have hBc : IsOpenBoundedConvexDomain (eBall (sampLabel γ).center (sampLabel γ).radius) := by
      rw [hBe]; exact isOpenBoundedConvexDomain_euclideanBall _ hr
    have hg1 : ContDiff ℝ 1 (fun x => (c' - c) * φ x) :=
      (contDiff_const.mul (hφ.of_le (by exact_mod_cast le_top)))
    refine ⟨H1Function.ofContDiffOnIsOpenBoundedConvexDomain hBc hg1, ?_⟩
    have hsub : eBall (sampLabel γ).center (sampLabel γ).radius ⊆
        eBall γ.center (3.20 * (cRad d * γ.radius)) := by
      intro y hy
      have h : vecEuclideanNorm (y - γ.center) < 3 / 4 * (cRad d * γ.radius) := hy
      have := IsotropicDrift.Foundations.ConstitutiveCore.expanded_radius_pos hH0 hγ
      change vecEuclideanNorm (y - γ.center) < 3.20 * (cRad d * γ.radius)
      linarith only [h, this]
    have hBm : MeasurableSet (eBall (sampLabel γ).center (sampLabel γ).radius) :=
      (hBe ▸ isOpen_euclideanBall _ _).measurableSet
    refine (ae_restrict_iff' hBm).mpr ?_
    filter_upwards [hc'] with x hx hxB
    have hxc := hx (hsub hxB)
    rw [H1Function.ofContDiffOnIsOpenBoundedConvexDomain_grad]
    funext i
    have hd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)) x
    simp only [hτ, Pi.smul_apply, smul_eq_mul, classicalGradient_apply, hxc]
    rw [fderiv_const_mul hd]
    simp
  have hpair := stage3_qhat_pairing_of_flat (U := cube xW (2 * H)) hH0 hQo hQb hsupp hflat hq2 heq
    (E := cube xW (2 * H)) hQo.measurableSet subset_rfl hSat hτ2 hτb
  have hdot : ∀ {X Y : Vec d → Vec d}, VecMemLp 2 (cube xW (2 * H)) X →
      VecMemLp 2 (cube xW (2 * H)) Y →
      IntegrableOn (fun x => vecDot (X x) (Y x)) (cube xW (2 * H)) := fun hX hY =>
    integrableOn_vecDot_of_memVectorL2On hX hY
  have hsplit : ∫ x in cube xW (2 * H), vecDot (constitutiveQhat kit H0 (cube xW (2 * H)) q
        (fun _ => 0) x - q x) (τ x) =
      (∫ x in cube xW (2 * H), vecDot (constitutiveQhat kit H0 (cube xW (2 * H)) q
        (fun _ => 0) x) (τ x)) - ∫ x in cube xW (2 * H), vecDot (q x) (τ x) := by
    rw [← integral_sub (hdot hqh2 hτ2) (hdot hq2 hτ2)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [stage3_vecDot_sub_left])
  change ∫ x in cube xW (2 * H), vecDot (constitutiveQhat kit H0 (cube xW (2 * H)) q
    (fun _ => 0) x - q x) (τ x) = 0
  rw [hsplit, hpair, sub_self]

end IsotropicDrift.UpdateStage3
