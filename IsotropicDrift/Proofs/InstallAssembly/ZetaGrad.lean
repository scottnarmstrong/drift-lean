/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Proofs.SweepInstall.Cutoff
import IsotropicDrift.Proofs.SweepInstall.WeakGradUnique

/-!
# Where the weak gradient of the cutoff `ζ_γ` vanishes

The witness `w.dzeta` of `d.install` is the bounded weak gradient of the Lipschitz cutoff `ζ_γ`.
It agrees a.e. with the classical gradient, so it vanishes a.e. on the open ball `B_{1.26 R}(x_γ)`
where `ζ_γ = 1` and a.e. outside the closed ball `B̄_{1.49 R}(x_γ)` that contains the support
(Section 13, (f)).
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem instAsm_isOpen_eBall' (z : Vec d) (r : ℝ) : IsOpen (eBall z r) := by
  have : eBall z r = (fun y => vecEuclideanNorm (y - z)) ⁻¹' Iio r := rfl
  rw [this]
  exact isOpen_Iio.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

/-- The witness `dzeta` is a.e. the classical gradient of `ζ_γ`. -/
theorem instAsm_dzeta_ae_eq (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} (hγ : 0 < γ.radius)
    (w : InstallWitness d) (hw1 : VecMemLp ⊤ Set.univ w.dzeta)
    (hw2 : HasWeakGradientOn Set.univ (c.zeta n γ) w.dzeta) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), w.dzeta x = classicalGradient (c.zeta n γ) x := by
  obtain ⟨-, -, ⟨hm, hweak⟩, -⟩ := zeta_ramp_facts c n γ hγ
  exact hasWeakGradient_ae_unique hw1 hm hw2 hweak

/-- `∇ζ_γ = 0` a.e. on `B_{1.26 R}(x_γ)`, where `ζ_γ = 1`. -/
theorem instAsm_dzeta_zero_inner (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hγ : 0 < γ.radius) (w : InstallWitness d) (hw1 : VecMemLp ⊤ Set.univ w.dzeta)
    (hw2 : HasWeakGradientOn Set.univ (c.zeta n γ) w.dzeta) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), vecEuclideanNorm (x - γ.center) < 1.26 * γ.radius →
      w.dzeta x = 0 := by
  filter_upwards [instAsm_dzeta_ae_eq c n hγ w hw1 hw2] with x hx hxb
  rw [hx]
  have hev : (c.zeta n γ) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    refine Filter.eventuallyEq_of_mem ((instAsm_isOpen_eBall' γ.center _).mem_nhds hxb) ?_
    intro y hy
    exact zeta_eq_one_of_mem_eBall c n γ hγ y hy
  funext i
  rw [classicalGradient_apply, hev.fderiv_eq]
  simp

/-- `∇ζ_γ = 0` a.e. outside the closed ball containing the support of `ζ_γ`. -/
theorem instAsm_dzeta_zero_outer (c : RepairCtx d) (n : ℕ) {γ : GroupBall d}
    (hγ : 0 < γ.radius) (w : InstallWitness d) (hw1 : VecMemLp ⊤ Set.univ w.dzeta)
    (hw2 : HasWeakGradientOn Set.univ (c.zeta n γ) w.dzeta)
    (hsupp : tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), 1.49 * γ.radius < vecEuclideanNorm (x - γ.center) →
      w.dzeta x = 0 := by
  filter_upwards [instAsm_dzeta_ae_eq c n hγ w hw1 hw2] with x hx hxb
  rw [hx]
  have hnot : x ∉ tsupport (c.zeta n γ) := fun h => by
    have : vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius := hsupp h
    linarith only [this, hxb]
  have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
  funext i
  rw [classicalGradient_apply, hev.fderiv_eq]
  simp

end IsotropicDrift.Construction

end
