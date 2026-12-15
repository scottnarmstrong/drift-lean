/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.AnnularTerms
import IsotropicDrift.Proofs.UpdateMeasStep.Trials

/-!
# `𝒥𝐪_z`, `ψ_ν`, `𝐉_ν`: the partition-of-unity sums (Section 11)

`𝒥𝐪_z = Π 𝐪_z - Σ_{i∈I_z} 𝐰_{zi}` has a measurable version on `B_{6S}(z)`.  `ψ_ν = Σ_z η_z 𝒲φ_z`
and `𝐉_ν = Σ_z η_z 𝒥𝐪_z` are sums over the countable lattice `ℤ^d`; each term lives on `B_{6S}(z)`
(the cutoff `η_z` vanishes off it), the sum needs no finiteness assumption
(`hasMeasVersion_finsum_countable`).  Input: the support of `η_z`, `η_z` jointly measurable.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- **`𝒥𝐪_z` has a measurable version on the ball.** -/
theorem hasMeasVersion_jQ {ν : ℕ} {z : Fin d → ℤ} {ι : Type*} [Countable ι]
    {ℓ : ι → Ω → Label d} {S : Ω → Set ι}
    (hl : IsListing ℓ S (fun ω => annIndex p (st ω) (substepScale p n (ν + 1)) z))
    (hPi : HasMeasVersion volume (fun ω x => piAnn p (st ω) x))
    (hq : HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (hlift : ∀ j, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω : {ω | j ∈ S ω} => fun x =>
        liftZI p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (ℓ j ω) x)) :
    HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => jQ p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) :=
  ((hPi.restrict _).smul hq).sub
    (hasMeasVersion_finsum_mem_listing hl
      (F := fun i ω x => liftZI p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z i x) hlift)

/-- **`ψ_ν = Σ_z η_z 𝒲φ_z` has a measurable version.** -/
theorem hasMeasVersion_psiNu {ν : ℕ}
    (hEta : ∀ z : Fin d → ℤ, HasMeasVersion volume
      (fun ω x => etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hsupp : ∀ ω z x, x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
      etaPart (st ω) (substepScale p n (ν + 1)) z x = 0)
    (hw : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => wPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x)) :
    HasMeasVersion volume (fun ω x => psiNu p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x) :=
  hasMeasVersion_finsum_countable fun z =>
    hasMeasVersion_of_restrict_of_zero_off (isOpen_trialBall p n ν z).measurableSet (hEta z)
      (hw z) fun ω x hx => hsupp ω z x hx

/-- **`𝐉_ν = Σ_z η_z 𝒥𝐪_z` has a measurable version.** -/
theorem hasMeasVersion_jNu {ν : ℕ}
    (hEta : ∀ z : Fin d → ℤ, HasMeasVersion volume
      (fun ω x => etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hsupp : ∀ ω z x, x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
      etaPart (st ω) (substepScale p n (ν + 1)) z x = 0)
    (hJ : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => jQ p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x)) :
    HasMeasVersion volume (fun ω x => jNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x) :=
  hasMeasVersion_finsum_countable fun z =>
    hasMeasVersion_of_restrict_of_zero_off (isOpen_trialBall p n ν z).measurableSet (hEta z)
      (hJ z) fun ω x hx => hsupp ω z x hx

end IsotropicDrift.Proofs.UpdateMeasStep

end
