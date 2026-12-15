/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.StageBasics
public import IsotropicDrift.Construction.GeometryInterface
import IsotropicDrift.Proofs.RecordsBorelGroups.HierarchyCover
import IsotropicDrift.Proofs.Fill.QuotientBorel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The cutoffs `φ_α`, `θ_γ` of the listed groups are Borel (Section 13)

The quotient distance to a measurable point is a jointly measurable function of the realization
and the point, for the balls `B̄_{4 r̂_β}(x_β)` of the labels of the stage; hence so are the
cutoffs of the candidates and of the groups.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
variable {p : ConstructionParams d} {c : Ω → RepairCtx d} {n : ℕ}

/-- The stage quotient distance `dist_k(x, y)` is jointly measurable in the realization and
the two points (Section 7). -/
theorem rbg_measurable_distN (H : RbgData p c n) {k : ℕ} (hk : k ≤ n) :
    Measurable fun q : Ω × PDE.Vec d × PDE.Vec d =>
      distN p ((c q.1).st k).labels q.2.1 q.2.2 := by
  obtain ⟨lab, SL, hlab, hSL, -, himg'⟩ := H.labels k hk
  have himg : ∀ ω, (fun j => lab j ω) '' SL ω = ((c ω).st k).labels := himg'
  let F : Ω × PDE.Vec d × PDE.Vec d → Set (PDE.Vec d × ℝ) := fun q =>
    (fun β : Label d => (β.center, 4 * cRad d * β.radius)) '' ((c q.1).st k).labels
  have hc : Measurable fun β : Label d => β.center :=
    measurable_fst.comp (comap_measurable Label.toTuple)
  have hr : Measurable fun β : Label d => β.radius :=
    measurable_fst.comp (measurable_snd.comp (comap_measurable Label.toTuple))
  have hlist : RbgListed F := by
    refine rbg_listed_of_family
      (ℓ := fun j (q : Ω × PDE.Vec d × PDE.Vec d) =>
        ((lab j q.1).center, 4 * cRad d * (lab j q.1).radius))
      (S := fun q => SL q.1)
      (fun j => ((hc.comp ((hlab j).comp measurable_fst))).prodMk
        ((hr.comp ((hlab j).comp measurable_fst)).const_mul _))
      (fun j => (hSL j).comp measurable_fst) fun q => ?_
    change _ = (fun β : Label d => (β.center, 4 * cRad d * β.radius)) '' ((c q.1).st k).labels
    rw [← himg q.1, image_image]
  have hF := rbg_measurable_config_of_listed hlist
  have hpos : ∀ q, ∀ B ∈ F q, 0 ≤ B.2 := by
    rintro q B ⟨β, hβ, rfl⟩
    have h := ((H.adm k hk q.1).1.1 β hβ).1
    have hcR : 0 ≤ cRad d := by
      unfold cRad
      positivity
    exact mul_nonneg (mul_nonneg (by norm_num) hcR) h.le
  have h := fill_measurable_quotientDistSet_closedEBall
    (p := fun q : Ω × PDE.Vec d × PDE.Vec d => (q.2.1, q.2.2, (0 : ℝ)))
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_const)) hF hpos
    fun _ => le_rfl
  have he : (fun q : Ω × PDE.Vec d × PDE.Vec d =>
      distN p ((c q.1).st k).labels q.2.1 q.2.2) =
      fun q => (quotientDistSet (F q) (closedEBall q.2.2 0) q.2.1).toReal := by
    funext q
    have hball : closedEBall q.2.2 (0 : ℝ) = {q.2.2} := by
      ext z
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · exact sub_eq_zero.mp (PDE.vecEuclideanNorm_eq_zero_iff.mp
          (le_antisymm hz (PDE.vecEuclideanNorm_nonneg _)))
      · rw [mem_singleton_iff.1 hz]
        change PDE.vecEuclideanNorm (q.2.2 - q.2.2) ≤ 0
        rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    have hnn : 0 ≤ quotientDistBalls (F q) q.2.1 q.2.2 := by
      refine Real.sInf_nonneg ?_
      rintro _ ⟨P, -, rfl⟩
      refine List.sum_nonneg fun t ht => ?_
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
      split_ifs
      · exact le_rfl
      · exact PDE.vecEuclideanNorm_nonneg _
    rw [hball, quotientDistSet_singleton, ENNReal.toReal_ofReal hnn]
    rfl
  rw [he]
  exact h.ennreal_toReal

namespace RbgStage

variable {m : ℕ} {R : RbgRecords c n} {A : Ω → Set (Record d)} (St : RbgStage R m A)

/-- The cutoff `φ_α` of the `a`-th candidate, as a function of `(ω, x)`. -/
@[expose] noncomputable def phiIdx (p : ConstructionParams d) (a : ℕ) (q : Ω × PDE.Vec d) :
    ℝ :=
  min 1 (max (3.92 * (cRad d * St.cands.r a q.1) -
      distN p ((c q.1).st m).labels q.2 (St.cands.c a q.1)) 0 /
    (0.42 * (cRad d * St.cands.r a q.1)))

open scoped Classical in
/-- The cutoff `θ_γ` of the `g`-th group, as a function of `(ω, x)`. -/
@[expose] noncomputable def thetaIdx (p : ConstructionParams d) (g : ℕ)
    (q : Ω × PDE.Vec d) : ℝ :=
  1 - ∏ᶠ a ∈ {a | g ∈ St.groups.S q.1 ∧ a ∈ St.groups.M g q.1}, (1 - St.phiIdx p a q)

theorem measurable_thetaIdx (H : RbgData p c n) (hm : m ≤ n) (g : ℕ) :
    Measurable (St.thetaIdx p g) := by
  have hphi : ∀ a, Measurable (St.phiIdx p a) := by
    intro a
    have hrad : Measurable fun q : Ω × PDE.Vec d => cRad d * St.cands.r a q.1 :=
      ((St.cands.hr a).comp measurable_fst).const_mul _
    exact measurable_const.min (((((hrad.const_mul 3.92).sub
      ((rbg_measurable_distN H hm).comp (measurable_fst.prodMk (measurable_snd.prodMk
        ((St.cands.hc a).comp measurable_fst))))).max measurable_const).div
        (hrad.const_mul 0.42)))
  refine measurable_const.sub (rbg_measurable_finprod
    (A := fun q : Ω × PDE.Vec d => {a | g ∈ St.groups.S q.1 ∧ a ∈ St.groups.M g q.1})
    (f := fun a q => 1 - St.phiIdx p a q) (fun a => ?_) (fun q => ?_)
    fun a => measurable_const.sub (hphi a))
  · exact ((St.groups.hS g).comp measurable_fst).and
      ((St.groups.hM g a).comp measurable_fst)
  · by_cases h : g ∈ St.groups.S q.1
    · exact (St.members_finite h).subset fun a ha => ha.2
    · refine finite_empty.subset fun a ha => absurd ha.1 h

/-- On a listed group the cutoff `θ_γ` is `thetaIdx`. -/
theorem theta_eq (H : RbgData p c n) {g : ℕ} {ω : Ω} (hg : g ∈ St.groups.S ω)
    (x : PDE.Vec d) : (c ω).theta m (St.group g ω) x = St.thetaIdx p g (ω, x) := by
  have hio : InjOn (fun a => St.cand a ω) (St.groups.M g ω) :=
    (St.cand_injOn ω).mono (St.members_subset hg)
  have hset : {a | g ∈ St.groups.S ω ∧ a ∈ St.groups.M g ω} = St.groups.M g ω := by
    ext a
    exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
  have hphi : ∀ a, (c ω).phi m (St.cand a ω) x = St.phiIdx p a (ω, x) := fun a =>
    congrArg (fun P : ConstructionParams d =>
      min 1 (max (3.92 * (cRad d * St.cands.r a ω) -
          distN P ((c ω).st m).labels x (St.cands.c a ω)) 0 /
        (0.42 * (cRad d * St.cands.r a ω)))) (H.par ω)
  unfold RepairCtx.theta thetaIdx
  change 1 - ∏ᶠ α ∈ (fun a => St.cand a ω) '' St.groups.M g ω, (1 - (c ω).phi m α x) = _
  rw [finprod_mem_image hio, hset]
  simp only [hphi]

end RbgStage

end IsotropicDrift.Proofs.RecordsBorelGroups

end
