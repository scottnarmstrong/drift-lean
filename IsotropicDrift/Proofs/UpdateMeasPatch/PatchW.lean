/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Defs
public import IsotropicDrift.Proofs.UpdateMeasPatch.DirichletField
import IsotropicDrift.Foundations.MeasFields.RandomSums
import IsotropicDrift.Proofs.UpdateMeasPatch.CutoffFields
import IsotropicDrift.Proofs.UpdateMeasGeometry.Averages

/-!
# The scalar `w` of the compact correction is a measurable random field

`w = v + Π_D χ d_F + ∑_{i ∈ I} χ(x_i) ω_i d̄_i` (Section 11).  The mask `Π_D χ` vanishes off
the equation ball and the annuli `A_i ∖ K` lie in it, so `d_F` may be replaced by its cut-off to
the equation ball, which has a measurable version.  The sum over the random list `I` is a sum over
the listing.
-/

public section

open MeasureTheory Set
open IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA
  IsotropicDrift.Foundations.MeasFields PDE

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {p : ConstructionParams d}
  {H : Ω → Set (Label d)} {D : Ω → Hole d} {Dl : ι → Ω → Hole d} {S : Ω → Set ι}

/-- **`w` has a measurable version.** -/
theorem hasMeasVersion_patchW (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hinj : ∀ ω, InjOn (fun i => Dl i ω) (S ω))
    (himg : ∀ ω, (fun i => Dl i ω) '' S ω = patchI p (H ω) (D ω))
    (hfin : ∀ ω, (S ω).Finite)
    (hgen : ∀ i, Measurable fun ω => holeGen p (H ω) (Dl i ω))
    (hlc : ∀ i, Measurable fun ω => (Dl i ω).rootCenter)
    (hχ : Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (D q.1) q.2)
    (hχl : ∀ i, Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (Dl i q.1) q.2)
    {v : Ω → Vec d → ℝ} (hv : HasMeasVersion volume v) {dF : Ω → Vec d → ℝ}
    (hdFB : HasMeasVersion volume fun ω => (eqBall D ω).indicator (dF ω))
    (hgraph : ∀ i, MeasurableSet {q : Ω × Vec d | q.2 ∈
      clearA (Dl i q.1).rootCenter (Dl i q.1).rootRadius \ obstacleSet (holeBalls p (H q.1))})
    (hmask : ∀ ω x, x ∉ eqBall D ω →
      patchPi p (H ω) (D ω) x * holeCutoff p (H ω) (D ω) x = 0)
    (hAsub : ∀ ω, ∀ i ∈ S ω, clearA (Dl i ω).rootCenter (Dl i ω).rootRadius \
      obstacleSet (holeBalls p (H ω)) ⊆ eqBall D ω) :
    HasMeasVersion volume fun ω => patchW p (H ω) (D ω) (v ω) (dF ω) := by
  have hmean : ∀ i, Measurable fun ω => ⨍ x in clearA (Dl i ω).rootCenter (Dl i ω).rootRadius \
      obstacleSet (holeBalls p (H ω)), (eqBall D ω).indicator (dF ω) x :=
    fun i => IsotropicDrift.Proofs.UpdateMeasGeometry.measurable_setAverage_random hdFB
      (hgraph i)
  have hpi := measurable_patchPi hS hinj himg hfin hχl (D := D)
  have hom := measurable_patchOmega hS hinj himg hfin hgen hχl (D := D)
  have hcχ : ∀ i, Measurable fun ω => holeCutoff p (H ω) (D ω) (Dl i ω).rootCenter :=
    fun i => measurable_cutoff_center (χ := fun ω => holeCutoff p (H ω) (D ω)) hχ (hlc i)
  have hsum : HasMeasVersion volume fun ω x => ∑ᶠ i ∈ S ω,
      holeCutoff p (H ω) (D ω) (Dl i ω).rootCenter * patchOmega p (H ω) (D ω) (Dl i ω) x *
        ⨍ x in clearA (Dl i ω).rootCenter (Dl i ω).rootRadius \
          obstacleSet (holeBalls p (H ω)), (eqBall D ω).indicator (dF ω) x :=
    HasMeasVersion.finsum_mem_random hS hfin fun i => HasMeasVersion.of_measurable
      (((hcχ i).comp measurable_fst).mul (hom i) |>.mul ((hmean i).comp measurable_fst))
  have hmain : HasMeasVersion volume fun ω x => v ω x +
      patchPi p (H ω) (D ω) x * holeCutoff p (H ω) (D ω) x * (eqBall D ω).indicator (dF ω) x +
      ∑ᶠ i ∈ S ω, holeCutoff p (H ω) (D ω) (Dl i ω).rootCenter *
        patchOmega p (H ω) (D ω) (Dl i ω) x * ⨍ x in clearA (Dl i ω).rootCenter
          (Dl i ω).rootRadius \ obstacleSet (holeBalls p (H ω)), (eqBall D ω).indicator (dF ω) x :=
    (hv.add ((HasMeasVersion.of_measurable (hpi.mul hχ)).mul hdFB)).add hsum
  refine hmain.congr fun ω => Filter.Eventually.of_forall fun x => ?_
  dsimp only
  unfold patchW
  congr 1
  · congr 1
    by_cases hx : x ∈ eqBall D ω
    · rw [indicator_of_mem hx]
    · rw [hmask ω x hx, zero_mul, zero_mul]
  · rw [← himg ω, finsum_mem_image (hinj ω)]
    refine finsum_mem_congr rfl fun i hi => ?_
    congr 1
    unfold patchMean
    refine setAverage_congr_fun ((hgraph i).preimage (measurable_prodMk_left (x := ω)))
      (Filter.Eventually.of_forall fun y hy => ?_)
    rw [indicator_of_mem (hAsub ω i hi hy)]

end IsotropicDrift.Proofs.UpdateMeasPatch

end
