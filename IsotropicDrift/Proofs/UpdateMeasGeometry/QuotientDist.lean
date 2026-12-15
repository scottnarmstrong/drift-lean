/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Listing
import IsotropicDrift.Proofs.Fill.QuotientBorel
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.UpdateMeasurable.BallUnionGraph
import IsotropicDrift.Proofs.UpdateMeasurable.LabelsConfig
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Quotient distances of random ball families, the ramps `ϖ_z` and the partition `η_z`

The quotient distance `dist_{F ω}(x, y)` of a random countable family of closed balls is jointly
measurable in the parameter and the two points (Section 7; Section 11).  No
sign condition on the radii is needed: balls of negative radius are empty.  Hence the ramps `ϖ_z`
of d.update(iii) and the partition of unity `η_z` of a random state are jointly measurable.
-/

public section

open Set Function MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {d : ℕ}

open scoped Classical in
private theorem quotientDistBalls_filter_nonneg (F : Set (Vec d × ℝ)) (x y : Vec d) :
    quotientDistBalls F x y = quotientDistBalls {B ∈ F | 0 ≤ B.2} x y := by
  have h : paidLength F = paidLength {B ∈ F | 0 ≤ B.2} := by
    funext P
    unfold paidLength
    congr 1
    refine List.map_congr_left fun s _ => ?_
    have hiff : (∃ B ∈ F, s.1 ∈ closedEBall B.1 B.2 ∧ s.2 ∈ closedEBall B.1 B.2) ↔
        ∃ B ∈ {B ∈ F | 0 ≤ B.2}, s.1 ∈ closedEBall B.1 B.2 ∧ s.2 ∈ closedEBall B.1 B.2 :=
      ⟨fun ⟨B, hB, h1, h2⟩ =>
        ⟨B, ⟨hB, (vecEuclideanNorm_nonneg (s.1 - B.1)).trans h1⟩, h1, h2⟩,
        fun ⟨B, hB, h⟩ => ⟨B, hB.1, h⟩⟩
    exact if_congr hiff rfl rfl
  unfold quotientDistBalls
  rw [h]

/-- **The quotient distance of a `configSigma`-measurable random family of balls** is jointly
measurable in the parameter and the two points. -/
theorem measurable_quotientDistBalls_of_configSigma {F : Ω → Set (Vec d × ℝ)}
    (hF : Measurable[_, configSigma (Vec d × ℝ)] F) {φ : X → Ω} {x y : X → Vec d}
    (hφ : Measurable φ) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => quotientDistBalls (F (φ a)) (x a) (y a) := by
  have hF' : @Measurable X (Set (Vec d × ℝ)) _ (configSigma _)
      (fun a => {B ∈ F (φ a) | 0 ≤ B.2}) := by
    refine UpdateMeasurable.measurable_config_of_count fun E hE => ?_
    have hE' : MeasurableSet (E ∩ {B : Vec d × ℝ | 0 ≤ B.2}) :=
      hE.inter (measurableSet_le measurable_const measurable_snd)
    have h : Measurable fun ω => (F ω ∩ (E ∩ {B : Vec d × ℝ | 0 ≤ B.2})).encard :=
      (UpdateMeasurable.measurable_encard_configSigma hE').comp hF
    convert h.comp hφ using 1
    funext a
    refine congrArg Set.encard (Set.ext fun B => ?_)
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
  have hDist := fill_measurable_quotientDistSet_closedEBall
    (p := fun a => ((x a, y a, (0 : ℝ)) : Vec d × Vec d × ℝ))
    (hx.prodMk (hy.prodMk measurable_const)) hF' (fun _ _ hB => hB.2) (fun _ => le_rfl)
  have h := ENNReal.measurable_toReal.comp hDist
  convert h using 1
  funext a
  have hpt : closedEBall (y a) 0 = {y a} := by
    ext z
    change vecEuclideanNorm (z - y a) ≤ 0 ↔ z ∈ ({y a} : Set (Vec d))
    constructor
    · intro hz
      exact mem_singleton_iff.mpr (sub_eq_zero.mp
        (vecEuclideanNorm_eq_zero_iff.mp (le_antisymm hz (vecEuclideanNorm_nonneg _))))
    · intro hz
      rw [mem_singleton_iff.mp hz, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  change _ = (quotientDistSet {B ∈ F (φ a) | 0 ≤ B.2} (closedEBall (y a) 0) (x a)).toReal
  rw [hpt, quotientDistSet_singleton, ENNReal.toReal_ofReal (quotientDistBalls_nonneg _ _ _),
    ← quotientDistBalls_filter_nonneg]

/-- **The quotient distance of a listed random family of balls.** -/
theorem measurable_quotientDistBalls {F : Ω → Set (Vec d × ℝ)} (hF : HasMeasListing F)
    {φ : X → Ω} {x y : X → Vec d} (hφ : Measurable φ) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => quotientDistBalls (F (φ a)) (x a) (y a) :=
  measurable_quotientDistBalls_of_configSigma hF.measurable_configSigma hφ hx hy

/-- `(ω, x, y) ↦ dist_{F ω}(x, y)` is jointly measurable. -/
theorem measurable_quotientDistBalls_joint {F : Ω → Set (Vec d × ℝ)} (hF : HasMeasListing F) :
    Measurable fun q : Ω × Vec d × Vec d => quotientDistBalls (F q.1) q.2.1 q.2.2 :=
  measurable_quotientDistBalls hF measurable_fst measurable_snd.fst measurable_snd.snd

/-- The quotient distance for the balls attached to the members of a listed random set. -/
theorem measurable_quotientDistBalls_image {Z : Type*} [MeasurableSpace Z] {F : Ω → Set Z}
    (hF : HasMeasListing F) {g : Ω × Z → Vec d × ℝ} (hg : Measurable g) {φ : X → Ω}
    {x y : X → Vec d} (hφ : Measurable φ) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a =>
      quotientDistBalls ((fun z => g (φ a, z)) '' F (φ a)) (x a) (y a) :=
  measurable_quotientDistBalls (hF.image_random hg) hφ hx hy

/-- The ramp of the update is a measurable function of its levels and its argument. -/
theorem measurable_updateRamp {a b t : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ht : Measurable t) : Measurable fun x => ramp (a x) (b x) (t x) := by
  unfold ramp
  exact measurable_const.max (measurable_const.min ((hb.sub ht).div (hb.sub ha)))

/-- **The ramp `ϖ_z`** of a random state (Section 11). -/
theorem measurable_varpiRamp {st : Ω → State d} (hL : HasMeasListing fun ω => (st ω).labels)
    {φ : X → Ω} {s : X → ℝ} {y : X → Vec d} (hφ : Measurable φ) (hs : Measurable s)
    (hy : Measurable y) (z : Fin d → ℤ) :
    Measurable fun a => varpiRamp (st (φ a)) (s a) z (y a) := by
  have hg : Measurable fun β : Label d => ((β.center, 4 * (cRad d * β.radius)) : Vec d × ℝ) := by
    have hc : Measurable fun β : Label d => β.center :=
      (Measurable.of_comap_le le_rfl : Measurable (Label.toTuple : Label d → _)).fst
    have hr : Measurable fun β : Label d => β.radius :=
      (Measurable.of_comap_le le_rfl : Measurable (Label.toTuple : Label d → _)).snd.fst
    exact hc.prodMk ((hr.const_mul (cRad d)).const_mul 4)
  have hF : HasMeasListing fun ω =>
      (fun β : Label d => ((β.center, 4 * (cRad d * β.radius)) : Vec d × ℝ)) '' (st ω).labels :=
    hL.image hg
  have hset : ∀ ω, {q : Vec d × ℝ | ∃ β ∈ (st ω).labels, q = (β.center, 4 * (cRad d * β.radius))} =
      (fun β : Label d => ((β.center, 4 * (cRad d * β.radius)) : Vec d × ℝ)) '' (st ω).labels :=
    fun ω => Set.ext fun q => ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.symm⟩,
      fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.symm⟩⟩
  have hd := measurable_quotientDistBalls hF hφ hy
    (measurable_const (a := latticePoint z))
  unfold varpiRamp
  simp only [hset]
  exact measurable_updateRamp (hs.const_mul _) (hs.const_mul _) hd

/-- **The partition of unity `η_z`** of a random state (Section 11). -/
theorem measurable_etaPart {st : Ω → State d} (hL : HasMeasListing fun ω => (st ω).labels)
    {φ : X → Ω} {s : X → ℝ} {y : X → Vec d} (hφ : Measurable φ) (hs : Measurable s)
    (hy : Measurable y) (z : Fin d → ℤ) :
    Measurable fun a => etaPart (st (φ a)) (s a) z (y a) := by
  unfold etaPart
  exact (measurable_varpiRamp hL hφ hs hy z).div
    (measurable_finsum_countable (fun z' a => varpiRamp (st (φ a)) (s a) z' (y a))
      fun z' => measurable_varpiRamp hL hφ hs hy z')

/-- `(ω, x) ↦ η_z(x)` is jointly measurable. -/
theorem measurable_etaPart_joint {st : Ω → State d}
    (hL : HasMeasListing fun ω => (st ω).labels) (s : ℝ) (z : Fin d → ℤ) :
    Measurable fun q : Ω × Vec d => etaPart (st q.1) s z q.2 :=
  measurable_etaPart hL measurable_fst measurable_const measurable_snd z

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
