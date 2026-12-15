/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.TrialCapped
public import IsotropicDrift.Proofs.UpdateMeasStep.LiftMeas
public import IsotropicDrift.Proofs.UpdateMeasStep.Listing
import IsotropicDrift.Proofs.UpdateMeasStep.Trials

/-!
# The annular terms of a substep: means, lifts, `𝒲φ_z`, `𝒥𝐪_z` (Section 11)

For a random label `i ω ∈ I_z` (a member of the annular index set) the mean `c_{zi}` of `φ_z` on
`A_i ∩ V_ext` is measurable in the parameter, the lift `𝐰_{zi} = L_{A_i}(∇λ_i · 𝐪_z)` has a
measurable version, and so do `𝒲φ_z = Π φ_z + Σ_{i∈I_z} λ_i c_{zi}` and
`𝒥𝐪_z = Π 𝐪_z - Σ_{i ∈ I_z} 𝐰_{zi}` on the ball `B_{6S}(z)`, by the listing of `I_z`.

Inputs from the geometry module, stated per use: the cutoffs `Π`, `λ_i` jointly
measurable; the listing of `I_z`; the graph of `A_i ∩ V_ext` and of `A_i ∖ 𝒦_n`; the old balls a
measurable configuration.  Inputs from the update relation: the domain facts of the lift.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- `A_i ⊆ eBall (centre) (1.62 b)`: the annulus lies in the closure of the ball. -/
theorem clearA_subset_closure_eBall (xs : PDE.Vec d) (R : ℝ) :
    clearA xs R ⊆ closure (eBall xs (1.62 * R)) := by
  intro x hx
  have h1 : PDE.vecEuclideanNorm (x - xs) < 1.60 * R := hx.2
  have hR : 0 < R := by
    have := PDE.vecEuclideanNorm_nonneg (x - xs)
    linarith only [h1, this]
  refine subset_closure ?_
  change PDE.vecEuclideanNorm (x - xs) < 1.62 * R
  linarith only [h1, hR]

/-- **The mean `c_{zi}`** of the capped trial over `A_i ∩ V_ext` is measurable in the parameter. -/
theorem measurable_meanPhiAnn {ν : ℕ} {z : Fin d → ℤ} {i : Ω → Label d}
    (hAV : MeasurableSet {q : Ω × PDE.Vec d |
      q.2 ∈ clearA (i q.1).center (i q.1).radius ∩ Vext p (st q.1).labels})
    (hAB : ∀ ω, clearA (i ω).center (i ω).radius ∩ Vext p (st ω).labels ⊆
      eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
    (htp : HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x)) :
    Measurable fun ω => meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω) :=
  measurable_setAverage_random_on hAV hAB htp

/-- **The term `λ_i c_{zi}` of `𝒲φ_z`.** -/
theorem hasMeasVersion_lamMean {ν : ℕ} {z : Fin d → ℤ} {i : Ω → Label d} {B : Set (PDE.Vec d)}
    (hlam : HasMeasVersion volume (fun ω x => lamAnn p (st ω) (i ω) x))
    (hmean : Measurable fun ω => meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω)) :
    HasMeasVersion (volume.restrict B) (fun ω x => lamAnn p (st ω) (i ω) x *
      meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω)) :=
  (hlam.restrict B).mul (HasMeasVersion.of_param hmean)

/-- **`𝒲φ_z` has a measurable version on the ball.** -/
theorem hasMeasVersion_wPhi {ν : ℕ} {z : Fin d → ℤ} {ι : Type*} [Countable ι]
    {ℓ : ι → Ω → Label d} {S : Ω → Set ι}
    (hl : IsListing ℓ S (fun ω => annIndex p (st ω) (substepScale p n (ν + 1)) z))
    (hPi : HasMeasVersion volume (fun ω x => piAnn p (st ω) x))
    (htp : HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (hterm : ∀ j, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω : {ω | j ∈ S ω} => fun x => lamAnn p (st ω) (ℓ j ω) x *
        meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (ℓ j ω))) :
    HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => wPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) :=
  ((hPi.restrict _).mul htp).add
    (hasMeasVersion_finsum_mem_listing hl
      (F := fun i ω x => lamAnn p (st ω) i x *
        meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z i) hterm)

/-- **The lift `𝐰_{zi}` of the current datum has a measurable version** for a random label with
the domain facts of the lift, a measurable random generation, and a measurable version of the datum
`∇λ_i · 𝐪_z` on `A_i ∖ 𝒦_n`. -/
theorem hasMeasVersion_liftZI {κ : KitConstants d} (hKit : LiftSpec κ p kit.lift)
    (hstand : κ.Standing p) (hd : 0 < d) {ν : ℕ} {z : Fin d → ℤ} {i : Ω → Label d}
    (hic : Measurable fun ω => (i ω).center) (hir : Measurable fun ω => (i ω).radius)
    (hig : Measurable fun ω => (i ω).generation)
    (hOld : Measurable[_, ballsSigma] fun ω => oldBalls p (st ω).labels)
    (hfix : ∀ ω, IsFixedObstacleBalls p n (oldBalls p (st ω).labels))
    (hclear : ∀ ω, ClearHyp p n (oldBalls p (st ω).labels) (i ω).center (i ω).radius
      (i ω).generation)
    (hdom : ∀ ω, ClearDomain (obstacleSet (oldBalls p (st ω).labels)) (i ω).center (i ω).radius
      (fun y => PDE.vecDot ((dt ω).dlam (i ω) y)
        (trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z y)))
    (hAK : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ clearA (i q.1).center (i q.1).radius \
      obstacleSet (oldBalls p (st q.1).labels)})
    (hAKB : ∀ ω, clearA (i ω).center (i ω).radius \ obstacleSet (oldBalls p (st ω).labels) ⊆
      eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
    (hdlam : HasMeasVersion volume (fun ω x => (dt ω).dlam (i ω) x))
    (hq : HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x)) :
    HasMeasVersion volume
      (fun ω x => liftZI p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω) x) := by
  set B := eBall (latticePoint z) (6 * substepScale p n (ν + 1)) with hB
  have hBm : MeasurableSet B := (isOpen_trialBall p n ν z).measurableSet
  have hF : HasMeasVersion (volume.restrict B) (fun ω y => PDE.vecDot ((dt ω).dlam (i ω) y)
      (trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z y)) :=
    (hdlam.restrict B).vecDot hq
  have hF' := (HasMeasVersion.restrict_iff_indicator hBm).1 hF
  have hg' := hF'.indicator (A := fun ω => clearA (i ω).center (i ω).radius \
    obstacleSet (oldBalls p (st ω).labels)) hAK
  refine hasMeasVersion_lift_randomGen p kit hKit hstand hd hig hOld hic hir (g' := fun ω =>
    (clearA (i ω).center (i ω).radius \ obstacleSet (oldBalls p (st ω).labels)).indicator
      (B.indicator fun y => PDE.vecDot ((dt ω).dlam (i ω) y)
        (trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z y))) hg' hfix hclear hdom ?_
  intro ω
  have hm : MeasurableSet (clearA (i ω).center (i ω).radius \
      obstacleSet (oldBalls p (st ω).labels)) :=
    HasMeasVersion.measurableSet_section (A := fun ω => clearA (i ω).center (i ω).radius \
      obstacleSet (oldBalls p (st ω).labels)) hAK ω
  refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun y hy => ?_)
  rw [indicator_of_mem hy, indicator_of_mem (hAKB ω hy)]

end IsotropicDrift.Proofs.UpdateMeasStep

end
