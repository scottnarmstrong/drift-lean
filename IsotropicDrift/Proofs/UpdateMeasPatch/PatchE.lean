/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Defs
public import PDEFoundation.Sobolev.ClassicalGradient
public import IsotropicDrift.Proofs.UpdateMeasPatch.DirichletField
import IsotropicDrift.Foundations.MeasFields.RandomSums
import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Foundations.PatchA.Cutoffs
import IsotropicDrift.Proofs.UpdateMeasPatch.CutoffFields
import IsotropicDrift.Proofs.UpdateMeasGeometry.Averages

/-!
# The error `𝓔F` of the compact correction is a measurable random field

`𝓔F = d_F 𝐜ᵗ∇χ - ∑_{i ∈ I} χ(x_i)(d_F - d̄_i) 𝐜ᵗ∇ω_i + ∑_{j ∈ I₀} a_j` (Section 11).  The weak
gradients are, almost everywhere, the classical gradients of the cutoffs (times the constants
`patchCoef` for `ω_i`), which vanish off the equation ball; the lifts `a_j` are measurable random
fields by the Borel clause of the kit (`LiftField`).
-/

public section

open MeasureTheory Set
open IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA
  IsotropicDrift.Foundations.MeasFields PDE

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {p : ConstructionParams d}
  {H : Ω → Set (Label d)} {D : Ω → Hole d} {Dl : ι → Ω → Hole d} {S : Ω → Set ι}

/-- `𝐜ᵗ u` of measurable fields. -/
theorem hasMeasVersion_matTVec {c : Ω → Vec d → Mat d} {u : Ω → Vec d → Vec d}
    (hc : HasMeasVersion volume c) (hu : HasMeasVersion volume u) :
    HasMeasVersion volume (fun ω x => matTVec (c ω x) (u ω x)) :=
  HasMeasVersion.matVecMul (HasMeasVersion.matrix_transpose hc) hu

theorem matTVec_zero' (A : Mat d) : matTVec A 0 = 0 := by
  unfold matTVec
  funext i
  simp [PDE.matVecMul]

open scoped Classical in
/-- **`𝓔F` has a measurable version.** -/
theorem hasMeasVersion_patchE (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hinj : ∀ ω, InjOn (fun i => Dl i ω) (S ω))
    (himg : ∀ ω, (fun i => Dl i ω) '' S ω = patchI p (H ω) (D ω))
    (hfin : ∀ ω, (S ω).Finite)
    (hgen : ∀ i, Measurable fun ω => holeGen p (H ω) (Dl i ω))
    (hlc : ∀ i, Measurable fun ω => (Dl i ω).rootCenter)
    (hχ : Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (D q.1) q.2)
    (hχl : ∀ i, Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (Dl i q.1) q.2)
    {c : Ω → Vec d → Mat d} (hc : HasMeasVersion volume c) {dF : Ω → Vec d → ℝ}
    (hdFB : HasMeasVersion volume fun ω => (eqBall D ω).indicator (dF ω))
    (hgraph : ∀ i, MeasurableSet {q : Ω × Vec d | q.2 ∈
      clearA (Dl i q.1).rootCenter (Dl i q.1).rootRadius \ obstacleSet (holeBalls p (H q.1))})
    (hcgD : HasMeasVersion volume fun ω => classicalGradient (holeCutoff p (H ω) (D ω)))
    (hcgl : ∀ i, HasMeasVersion volume fun ω x =>
      if i ∈ S ω then classicalGradient (holeCutoff p (H ω) (Dl i ω)) x else 0)
    {a : Ω → Hole d → Vec d → Vec d}
    (haD : HasMeasVersion volume fun ω => a ω (D ω))
    (hal : ∀ i, HasMeasVersion volume fun ω x => if i ∈ S ω then a ω (Dl i ω) x else 0)
    {Dχ : Ω → Vec d → Vec d} {Dω : Ω → Hole d → Vec d → Vec d}
    (hDχ : ∀ ω, Dχ ω =ᵐ[volume] classicalGradient (holeCutoff p (H ω) (D ω)))
    (hDω : ∀ ω, ∀ i ∈ S ω, Dω ω (Dl i ω) =ᵐ[volume] fun x =>
      patchCoef p (H ω) (D ω) (Dl i ω) • classicalGradient (holeCutoff p (H ω) (Dl i ω)) x)
    (hoffD : ∀ ω x, x ∉ eqBall D ω → classicalGradient (holeCutoff p (H ω) (D ω)) x = 0)
    (hoffl : ∀ ω, ∀ i ∈ S ω, ∀ x, x ∉ eqBall D ω →
      classicalGradient (holeCutoff p (H ω) (Dl i ω)) x = 0)
    (hAsub : ∀ ω, ∀ i ∈ S ω, clearA (Dl i ω).rootCenter (Dl i ω).rootRadius \
      obstacleSet (holeBalls p (H ω)) ⊆ eqBall D ω) :
    HasMeasVersion volume fun ω => patchE p (H ω) (D ω) (c ω) (dF ω) (Dχ ω) (Dω ω) (a ω) := by
  have hmean : ∀ i, Measurable fun ω => ⨍ x in clearA (Dl i ω).rootCenter (Dl i ω).rootRadius \
      obstacleSet (holeBalls p (H ω)), (eqBall D ω).indicator (dF ω) x :=
    fun i => IsotropicDrift.Proofs.UpdateMeasGeometry.measurable_setAverage_random hdFB
      (hgraph i)
  have hcoef := measurable_patchCoef hS hinj himg hfin hgen hlc hχl (D := D)
  have hcχ : ∀ i, Measurable fun ω => holeCutoff p (H ω) (D ω) (Dl i ω).rootCenter :=
    fun i => measurable_cutoff_center (χ := fun ω => holeCutoff p (H ω) (D ω)) hχ (hlc i)
  have hterm : ∀ i, HasMeasVersion volume fun ω x =>
      (holeCutoff p (H ω) (D ω) (Dl i ω).rootCenter *
        ((eqBall D ω).indicator (dF ω) x - ⨍ x in clearA (Dl i ω).rootCenter (Dl i ω).rootRadius \
          obstacleSet (holeBalls p (H ω)), (eqBall D ω).indicator (dF ω) x)) •
      matTVec (c ω x) (patchCoef p (H ω) (D ω) (Dl i ω) •
        (if i ∈ S ω then classicalGradient (holeCutoff p (H ω) (Dl i ω)) x else 0)) := by
    intro i
    refine ((HasMeasVersion.of_param (hcχ i)).mul
      (hdFB.sub (HasMeasVersion.of_param (hmean i)))).smul ?_
    exact hasMeasVersion_matTVec hc ((HasMeasVersion.of_param (hcoef i)).smul (hcgl i))
  have hmain : HasMeasVersion volume fun ω x =>
      (eqBall D ω).indicator (dF ω) x • matTVec (c ω x)
        (classicalGradient (holeCutoff p (H ω) (D ω)) x) -
      (∑ᶠ i ∈ S ω, (holeCutoff p (H ω) (D ω) (Dl i ω).rootCenter *
        ((eqBall D ω).indicator (dF ω) x - ⨍ x in clearA (Dl i ω).rootCenter
          (Dl i ω).rootRadius \ obstacleSet (holeBalls p (H ω)),
            (eqBall D ω).indicator (dF ω) x)) •
        matTVec (c ω x) (patchCoef p (H ω) (D ω) (Dl i ω) •
          (if i ∈ S ω then classicalGradient (holeCutoff p (H ω) (Dl i ω)) x else 0))) +
      (a ω (D ω) x + ∑ᶠ i ∈ S ω, (if i ∈ S ω then a ω (Dl i ω) x else 0)) :=
    ((hdFB.smul (hasMeasVersion_matTVec hc hcgD)).sub
      (HasMeasVersion.finsum_mem_random hS hfin hterm)).add
      (haD.add (HasMeasVersion.finsum_mem_random hS hfin hal))
  refine hmain.congr fun ω => ?_
  have hI : (patchI p (H ω) (D ω)).Finite := himg ω ▸ (hfin ω).image _
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i, i ∈ S ω → Dω ω (Dl i ω) x =
      patchCoef p (H ω) (D ω) (Dl i ω) • classicalGradient (holeCutoff p (H ω) (Dl i ω)) x :=
    ae_all_iff.2 fun i => by
      by_cases hi : i ∈ S ω
      · exact (hDω ω i hi).mono fun x hx _ => hx
      · exact ae_of_all _ fun x h => absurd h hi
  filter_upwards [hDχ ω, hall] with x h1 h2
  unfold patchE
  have hsum1 : ∀ T : Hole d → Vec d, ∑ᶠ D' ∈ patchI p (H ω) (D ω), T D' =
      ∑ᶠ i ∈ S ω, T (Dl i ω) := fun T => by
    rw [← himg ω]
    exact finsum_mem_image (hinj ω)
  rw [finsum_mem_insert _ notMem_patchI_self hI, hsum1 (fun D' => a ω D' x),
    hsum1 (fun D' => (holeCutoff p (H ω) (D ω) D'.rootCenter *
      (dF ω x - patchMean p (H ω) (dF ω) D')) •
      matTVec (c ω x) (Dω ω D' x))]
  congr 2
  · rw [h1]
    by_cases hx : x ∈ eqBall D ω
    · rw [indicator_of_mem hx]
    · rw [hoffD ω x hx, matTVec_zero', smul_zero, smul_zero]
  · refine finsum_mem_congr rfl fun i hi => ?_
    rw [h2 i hi, ite_eq_left_iff.2 (fun h => absurd hi h)]
    unfold patchMean
    have hav : ⨍ y in clearA (Dl i ω).rootCenter (Dl i ω).rootRadius \
        obstacleSet (holeBalls p (H ω)), dF ω y =
        ⨍ y in clearA (Dl i ω).rootCenter (Dl i ω).rootRadius \
          obstacleSet (holeBalls p (H ω)), (eqBall D ω).indicator (dF ω) y :=
      setAverage_congr_fun ((hgraph i).preimage (measurable_prodMk_left (x := ω)))
        (Filter.Eventually.of_forall fun y hy => by rw [indicator_of_mem (hAsub ω i hi hy)])
    rw [hav]
    by_cases hx : x ∈ eqBall D ω
    · rw [indicator_of_mem hx]
    · have hz := hoffl ω i hi x hx
      rw [indicator_of_notMem hx, hz]
      simp only [smul_zero, matTVec_zero']
  · exact finsum_mem_congr rfl fun i hi => ite_eq_left_iff.2 (fun h => absurd hi h)

end IsotropicDrift.Proofs.UpdateMeasPatch

end
