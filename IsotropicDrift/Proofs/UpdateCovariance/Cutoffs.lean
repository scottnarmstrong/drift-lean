/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Data
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateCovariance.Geometry
public import IsotropicDrift.Foundations.PatchA.Defs

/-!
# The cutoffs of `d.update` under a motion (Section 11)

Root balls of the old obstacle, the annular cutoffs `λ_i`, `Π`, the index sets `I_z`, the
partition `η_z`, and the cutoffs `ζ_D`, `Π_D`, `ω_i` of Lemma `l.patch` commute with the motion.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA PDE

namespace UpdCovMotion

variable {d : ℕ} (g : UpdCovMotion d) {p : ConstructionParams d} {st st' : State d} {n : ℕ}
  (hl : st'.labels = g.lab '' st.labels) (hn : ∀ β ∈ st.labels, β.generation ≤ n)

include hl hn

theorem oldRoots_move : oldRoots p st' = g.lab '' oldRoots p st := by
  have hb : oldBalls p st'.labels = g.lab '' oldBalls p st.labels := by
    rw [hl, g.oldBalls_lab p hn]
  have hdisj (β γ : Label d) :
      Disjoint (eBall (g.lab β).center (2.4 * (g.lab β).radius))
        (eBall (g.lab γ).center (g.lab γ).radius) ↔
      Disjoint (eBall β.center (2.4 * β.radius)) (eBall γ.center γ.radius) := by
    simp only [g.lab_center, g.lab_radius]
    rw [← g.image_eBall, ← g.image_eBall, disjoint_image_iff g.T.injective]
  ext β
  obtain ⟨β, rfl⟩ := g.lab.surjective β
  rw [g.lab.injective.mem_set_image]
  unfold oldRoots
  rw [hb]
  refine and_congr g.lab.injective.mem_set_image ?_
  constructor
  · intro h γ hγ hgen
    exact (hdisj β γ).mp (h (g.lab γ) (mem_image_of_mem _ hγ) hgen)
  · rintro h _ ⟨γ, hγ, rfl⟩ hgen
    exact (hdisj β γ).mpr (h γ hγ hgen)

theorem mem_oldRoots_move {i : Label d} : g.lab i ∈ oldRoots p st' ↔ i ∈ oldRoots p st := by
  rw [g.oldRoots_move hl hn, g.lab.injective.mem_set_image]

theorem annularRamp_move (i : Label d) (x : Vec d) :
    annularRamp p st' (g.lab i) (g.T x) = annularRamp p st i x := by
  unfold annularRamp
  simp only [g.lab_radius, g.lab_center]
  refine congrArg _ (g.quotientDist_move ?_ _ _)
  ext q
  simp only [mem_image, mem_ofPred_eq, g.oldRoots_move (p := p) hl hn]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, hgen, rfl⟩
    exact ⟨(j.center, 1.62 * j.radius), ⟨j, hj, hgen, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, hgen, rfl⟩, rfl⟩
    exact ⟨g.lab j, ⟨j, hj, rfl⟩, hgen, rfl⟩

theorem lamAnn_move (i : Label d) (x : Vec d) :
    lamAnn p st' (g.lab i) (g.T x) = lamAnn p st i x := by
  unfold lamAnn
  rw [g.annularRamp_move hl hn, g.oldRoots_move hl hn, finprod_mem_image g.lab.injective.injOn]
  refine congrArg _ (finprod_mem_congr rfl fun j _ => ?_)
  simp only [g.lab_generation, g.annularRamp_move hl hn]

theorem piAnn_move (x : Vec d) : piAnn p st' (g.T x) = piAnn p st x := by
  unfold piAnn
  rw [g.oldRoots_move hl hn, finprod_mem_image g.lab.injective.injOn]
  exact finprod_mem_congr rfl fun j _ => by rw [g.annularRamp_move hl hn]

theorem annIndex_move (S : ℝ) (z : Fin d → ℤ) :
    annIndex p st' S (g.lat z) = g.lab '' annIndex p st S z := by
  ext i
  obtain ⟨i, rfl⟩ := g.lab.surjective i
  rw [g.lab.injective.mem_set_image]
  unfold annIndex
  refine and_congr (g.mem_oldRoots_move hl hn) ?_
  simp only [g.lab_center, g.lab_radius, g.latticePoint_lat]
  rw [← g.image_eBall, ← g.image_eBall, ← g.image_closure,
    image_subset_image_iff g.T.injective]

omit hn in
theorem varpiRamp_move (S : ℝ) (z : Fin d → ℤ) (x : Vec d) :
    varpiRamp st' S (g.lat z) (g.T x) = varpiRamp st S z x := by
  unfold varpiRamp
  rw [g.latticePoint_lat]
  refine congrArg _ (g.quotientDist_move ?_ _ _)
  ext q
  simp only [mem_image, mem_ofPred_eq, hl]
  constructor
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨(β.center, 4 * (cRad d * β.radius)), ⟨β, hβ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨g.lab β, ⟨β, hβ, rfl⟩, rfl⟩

omit hn in
theorem etaPart_move (S : ℝ) (z : Fin d → ℤ) (x : Vec d) :
    etaPart st' S (g.lat z) (g.T x) = etaPart st S z x := by
  unfold etaPart
  rw [g.varpiRamp_move hl]
  congr 1
  rw [← finsum_comp_equiv g.lat]
  exact finsum_congr fun w => g.varpiRamp_move hl S w x

theorem annInHole_move (S : ℝ) (z : Fin d → ℤ) (D : Hole d) :
    annInHole p st' S (g.lat z) (g.hole D) = g.lab '' annInHole p st S z D := by
  ext i
  obtain ⟨i, rfl⟩ := g.lab.surjective i
  rw [g.lab.injective.mem_set_image]
  unfold annInHole
  simp only [mem_ofPred_eq, g.annIndex_move hl hn, g.lab.injective.mem_set_image,
    g.lab_center, g.lab_radius, g.hole_carrier]
  rw [← g.image_eBall, image_subset_image_iff g.T.injective]

theorem holes_move : holes p st'.labels = g.hole '' holes p st.labels := by
  rw [hl, g.holes_lab p hn]

theorem holeUnion_move : holeUnion p st' = g.T '' holeUnion p st := by
  unfold holeUnion
  rw [g.holes_move hl hn, biUnion_image, image_iUnion₂]
  rfl

omit hl

/-! ### The cutoffs of `l.patch` (Section 11) -/

variable {H : Set (Label d)} (hH : ∀ β ∈ H, β.generation ≤ n)

omit hn

include hH

theorem holeCutoff_move (D : Hole d) (x : Vec d) :
    holeCutoff p (g.lab '' H) (g.hole D) (g.T x) = holeCutoff p H D x := by
  unfold holeCutoff
  simp only [g.hole_rootCenter, g.hole_rootRadius]
  refine congrArg (fun t => ramp 1.21 1.37 (t / D.rootRadius)) (g.quotientDist_move ?_ _ _)
  ext q
  simp only [mem_image, mem_ofPred_eq, g.holes_lab p hH]
  constructor
  · rintro ⟨_, ⟨E, hE, rfl⟩, hgen, rfl⟩
    rw [g.holeGen_hole p hH, g.holeGen_hole p hH] at hgen
    exact ⟨(E.rootCenter, 1.65 * E.rootRadius), ⟨E, hE, hgen, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨E, hE, hgen, rfl⟩, rfl⟩
    refine ⟨g.hole E, ⟨E, hE, rfl⟩, ?_, rfl⟩
    rwa [g.holeGen_hole p hH, g.holeGen_hole p hH]

theorem patchI_move (D : Hole d) :
    patchI p (g.lab '' H) (g.hole D) = g.hole '' patchI p H D := by
  ext E
  obtain ⟨E, rfl⟩ := g.hole.surjective E
  rw [g.hole.injective.mem_set_image]
  unfold patchI
  refine and_congr (g.hole_mem_holes hH) (and_congr g.hole.injective.ne_iff ?_)
  simp only [g.hole_carrier, g.hole_rootCenter, g.hole_rootRadius]
  rw [← g.image_eBall, ← image_inter g.T.injective, image_nonempty]

theorem patchPi_move (D : Hole d) (x : Vec d) :
    patchPi p (g.lab '' H) (g.hole D) (g.T x) = patchPi p H D x := by
  unfold patchPi
  rw [g.patchI_move hH, finprod_mem_image g.hole.injective.injOn]
  exact finprod_mem_congr rfl fun E _ => by rw [g.holeCutoff_move hH]

theorem patchOmega_move (D D' : Hole d) (x : Vec d) :
    patchOmega p (g.lab '' H) (g.hole D) (g.hole D') (g.T x) = patchOmega p H D D' x := by
  unfold patchOmega
  rw [g.holeCutoff_move hH, g.patchI_move hH, finprod_mem_image g.hole.injective.injOn]
  refine congrArg _ (finprod_mem_congr rfl fun E _ => ?_)
  simp only [g.holeGen_hole p hH, g.holeCutoff_move hH]

omit hH in
theorem patchVA_move (m tr : ℕ) (D : Hole d) :
    patchVA p m (g.lab '' H) tr (g.hole D) = g.T '' patchVA p m H tr D := by
  unfold patchVA
  simp only [g.dilatedBalls_lab, g.ballsSet_lab, g.hole_carrier]
  set U := ballsSet (dilatedBalls p m H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩) with hU
  have hset : {x ∈ g.T '' U | connectedComponentIn (g.T '' U) x ⊆ g.T '' D.carrier} =
      g.T '' {x ∈ U | connectedComponentIn U x ⊆ D.carrier} := by
    ext y
    obtain ⟨y, rfl⟩ := g.T.surjective y
    rw [g.mem_image_T]
    simp only [mem_ofPred_eq, g.mem_image_T]
    refine and_congr_right fun hy => ?_
    rw [← g.image_connectedComponentIn U hy, image_subset_image_iff g.T.injective]
  rw [hset, biUnion_image, image_iUnion₂]
  exact iUnion₂_congr fun x hx => (g.image_connectedComponentIn U hx.1).symm

theorem patchMean_move (D' : Hole d) {dF dF' : Vec d → ℝ} (h : ∀ y, dF' (g.T y) = dF y) :
    patchMean p (g.lab '' H) dF' (g.hole D') = patchMean p H dF D' := by
  unfold patchMean
  have hset : clearA (g.hole D').rootCenter (g.hole D').rootRadius \
      obstacleSet (holeBalls p (g.lab '' H)) =
      g.T '' (clearA D'.rootCenter D'.rootRadius \ obstacleSet (holeBalls p H)) := by
    rw [image_sdiff g.T.injective, g.holeBalls_lab p hH, g.obstacleSet_lab]
    unfold clearA
    rw [g.image_eAnnulus]
    rfl
  rw [hset, g.setAverage_image]
  simp only [h]

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
