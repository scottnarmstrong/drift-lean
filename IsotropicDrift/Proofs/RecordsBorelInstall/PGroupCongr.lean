/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Proofs.RecordsBorelInstall.SweepInputCongr

/-!
# `𝐏_γ` is the sweep of any representative of the current (Section 13, Section 8)

`pGroup` applies `kit.sweepTheta` to the current `𝐉_γ` with its canonical active union.  By
`p.sweep`(iv) the output is determined almost everywhere on `B_{1.50 R}(x_γ)` by the class of the
current on `B_{1.8 R}(x_γ)` (and the balls of `𝒰`, `𝒱`), so any measurable representative
`J'` of the current on `B_{1.8 R}(x_γ)` gives the same `𝐏_γ` there.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift IsotropicDrift.Construction PDE

variable {d : ℕ}

/-- **`𝐏_γ` for a representative of the current.** -/
theorem recInst_pGroup_ae_eq_datum (c : RepairCtx d) (kit : Kit d) (n : ℕ) (γ : GroupBall d)
    (w : InstallWitness d) {κ : KitConstants d} (hp : κ.Standing c.p)
    (hkit : SweepSpec κ c.p kit.sweepQ kit.sweepTheta)
    (hpair : IsIncreasingPairBalls c.p n
      (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩))
    (hinput : SweepInput (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩) γ.center (1.50 * γ.radius)
      (.inward (1.8 * γ.radius))
      (activeUnion (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
        (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩) γ.center (1.50 * γ.radius)
        (.inward (1.8 * γ.radius)) (c.current n γ w)) (c.current n γ w))
    (J' : Vec d → Vec d)
    (hJ : c.current n γ w =ᵐ[volume.restrict (eBall γ.center (1.8 * γ.radius))] J') :
    c.pGroup kit n γ w =ᵐ[volume.restrict (eBall γ.center (1.50 * γ.radius))]
      kit.sweepTheta n (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
        (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩) γ.center (1.50 * γ.radius)
        (.inward (1.8 * γ.radius))
        (activeUnion (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
          (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩) γ.center (1.50 * γ.radius)
          (.inward (1.8 * γ.radius)) J') J' := by
  let Us := dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩
  let Vs := dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩
  let z := γ.center
  let R := 1.50 * γ.radius
  let dom := SweepDomain.inward (1.8 * γ.radius)
  let J := c.current n γ w
  let VA := activeUnion Us Vs z R dom J
  have he : VA = activeUnion Us Vs z R dom J' :=
    recInst_activeUnion_inward_congr hinput.1.2.2.2.2 hJ
  have hlocal := ((hkit hp n).1 Us Vs hpair z R dom VA).2.2.1
    Us Vs hpair rfl rfl J J' hinput hJ
  change kit.sweepTheta n Us Vs z R dom VA J =ᵐ[volume.restrict (eBall z R)]
    kit.sweepTheta n Us Vs z R dom (activeUnion Us Vs z R dom J') J'
  rw [← he]
  exact hlocal.2

end IsotropicDrift.Proofs.RecordsBorelInstall

end
