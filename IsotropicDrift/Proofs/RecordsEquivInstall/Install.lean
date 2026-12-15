/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivInstall.Sweep
import IsotropicDrift.Proofs.Merge.Repair

/-!
# Installation under a motion (`p.records`(v), Section 13)

If the history `cz` is the history `c` moved by `g` and `next` is an installation for `c`, then any
representative `F'` whose values are those of `next` moved by `g` is an installation for `cz`: the
witnesses and the factors `g_all`, `h^add_all` move.
-/

@[expose] public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem recinst_isOpen_eBall (z : Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).isOpen_preimage _
    isOpen_Iio

namespace RepairCtx.InstMoved

variable {g : UpdCovMotion d} {M : Motion d} {c cz : RepairCtx d} {n : ℕ}

theorem mem_eBall_move (hm : InstMoved g M c cz n) (γ : GroupBall d) (r : ℝ) (y : Vec d) :
    g.T y ∈ eBall (M.moveGroup γ).center r ↔ y ∈ eBall γ.center r := by
  rw [hm.point]
  exact M.mem_eBall_iff y γ.center r

/-- The correction `h^add_γ` of the moved witness is the moved correction, a.e. -/
theorem haddGroup_move (hm : InstMoved g M c cz n) {κ : KitConstants d} (kit : Kit d)
    (hstand : κ.Standing c.p) (hkit : SweepSpec κ c.p kit.sweepQ kit.sweepTheta)
    (hpair : IsIncreasingPairBalls c.p n (c.instUs n) (c.instVs n))
    (hpair' : IsIncreasingPairBalls cz.p n (cz.instUs n) (cz.instVs n))
    {γ : GroupBall d} {w : InstallWitness d}
    (hS : SweepInput (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
      (SweepDomain.inward (1.8 * γ.radius))
      (activeUnion (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius)) (c.current n γ w)) (c.current n γ w))
    (hS' : SweepInput (cz.instUs n) (cz.instVs n) (M.moveGroup γ).center (1.50 * γ.radius)
      (SweepDomain.inward (1.8 * γ.radius))
      (activeUnion (cz.instUs n) (cz.instVs n) (M.moveGroup γ).center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius)) (cz.current n (M.moveGroup γ) (moveWitness g w)))
      (cz.current n (M.moveGroup γ) (moveWitness g w))) :
    cz.haddGroup kit n (M.moveGroup γ) (moveWitness g w) =ᵐ[volume]
      actMat g.O g.z (c.haddGroup kit n γ w) := by
  have hP := hm.pGroup_move kit hstand hkit hpair hpair' hS hS'
  have hmeas : MeasurableSet (eBall (M.moveGroup γ).center (1.50 * γ.radius)) :=
    (recinst_isOpen_eBall _ _).measurableSet
  refine g.ae_eq_of_T ?_
  filter_upwards [(g.ae_iff _).mp ((ae_restrict_iff' hmeas).mp hP)] with y hy
  rw [g.actMat_T]
  unfold RepairCtx.haddGroup
  have hrad : (M.moveGroup γ).radius = γ.radius := rfl
  rw [hrad]
  by_cases hyB : y ∈ eBall γ.center (1.50 * γ.radius)
  · have hyB' : g.T y ∈ eBall (M.moveGroup γ).center (1.50 * γ.radius) :=
      (hm.mem_eBall_move γ _ y).2 hyB
    rw [ite_eq_left hyB', ite_eq_left hyB, hm.zeta_move, hy hyB', g.actMat_T, g.conj_smul]
  · have hyB' : g.T y ∉ eBall (M.moveGroup γ).center (1.50 * γ.radius) :=
      fun h => hyB ((hm.mem_eBall_move γ _ y).1 h)
    rw [ite_eq_right hyB', ite_eq_right hyB, g.conj_zero]

/-- The correction `h^add_all` of the moved witnesses is the moved correction, a.e. -/
theorem hAddAll_move (hd : 1 ≤ d) (hm : InstMoved g M c cz n) {κ : KitConstants d} (kit : Kit d)
    (hstand : κ.Standing c.p) (hkit : SweepSpec κ c.p kit.sweepQ kit.sweepTheta)
    (hpair : IsIncreasingPairBalls c.p n (c.instUs n) (c.instVs n))
    (hpair' : IsIncreasingPairBalls cz.p n (cz.instUs n) (cz.instVs n))
    (hS : ∀ γ ∈ c.admitted n, ∀ w, c.IsWitness n γ w →
      SweepInput (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius))
        (activeUnion (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
          (SweepDomain.inward (1.8 * γ.radius)) (c.current n γ w)) (c.current n γ w))
    (hS' : ∀ γ ∈ cz.admitted n, ∀ w, cz.IsWitness n γ w →
      SweepInput (cz.instUs n) (cz.instVs n) γ.center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius))
        (activeUnion (cz.instUs n) (cz.instVs n) γ.center (1.50 * γ.radius)
          (SweepDomain.inward (1.8 * γ.radius)) (cz.current n γ w)) (cz.current n γ w))
    (w : GroupBall d → InstallWitness d) (hw : ∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) :
    cz.hAddAll kit n (wMoved g M w) =ᵐ[volume] actMat g.O g.z (c.hAddAll kit n w) := by
  classical
  have hcorr (γ : c.admitted n) : cz.haddGroup kit n (M.moveGroup γ) (moveWitness g (w γ)) =ᵐ[volume]
      actMat g.O g.z (c.haddGroup kit n γ (w γ)) := by
    have hγ := γ.2
    exact hm.haddGroup_move kit hstand hkit hpair hpair'
      (hS γ hγ (w γ) (hw γ hγ))
      (hS' (M.moveGroup γ) (by rw [hm.admitted]; exact mem_image_of_mem _ hγ) _
        (hm.isWitness hd (hw γ hγ)))
  have hdis : (c.admitted n).PairwiseDisjoint repairBall := by
    intro γ hγ γ' hγ' hne
    exact c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n hγ.2.1 hγ'.2.1 hne
  have hcount := hdis.countable_of_isOpen
    (fun γ _ => recinst_isOpen_eBall γ.center (2 * γ.radius)) (fun γ hγ => by
      have h := (hS γ hγ (w γ) (hw γ hγ)).1.1
      refine ⟨γ.center, ?_⟩
      change vecEuclideanNorm (γ.center - γ.center) < 2 * γ.radius
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      linarith only [h])
  let : Countable (c.admitted n) := hcount.to_subtype
  have hall : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ γ : c.admitted n,
      cz.haddGroup kit n (M.moveGroup γ) (moveWitness g (w γ)) (g.T y) =
        actMat g.O g.z (c.haddGroup kit n γ (w γ)) (g.T y) :=
    ae_all_iff.mpr fun γ => (g.ae_iff _).mp (hcorr γ)
  refine g.ae_eq_of_T ?_
  filter_upwards [hall] with y hy
  rw [g.actMat_T]
  unfold RepairCtx.hAddAll
  rw [hm.admitted, finsum_mem_image M.moveGroup_injective.injOn]
  simp only [wMoved_apply]
  rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem, g.conj_finsum]
  exact finsum_congr fun γ => by rw [hy γ, g.actMat_T]

/-- **Installation is carried along a motion** (Section 13): a representative with the moved
values of an installation of `c` is an installation of the moved history `cz`. -/
theorem installRel_move (hd : 1 ≤ d) (hm : InstMoved g M c cz n) {κ : KitConstants d}
    (kit : Kit d) (hstand : κ.Standing c.p) (hkit : SweepSpec κ c.p kit.sweepQ kit.sweepTheta)
    (hpair : IsIncreasingPairBalls c.p n (c.instUs n) (c.instVs n))
    (hpair' : IsIncreasingPairBalls cz.p n (cz.instUs n) (cz.instVs n))
    (hS : ∀ γ ∈ c.admitted n, ∀ w, c.IsWitness n γ w →
      SweepInput (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius))
        (activeUnion (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
          (SweepDomain.inward (1.8 * γ.radius)) (c.current n γ w)) (c.current n γ w))
    (hS' : ∀ γ ∈ cz.admitted n, ∀ w, cz.IsWitness n γ w →
      SweepInput (cz.instUs n) (cz.instVs n) γ.center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius))
        (activeUnion (cz.instUs n) (cz.instVs n) γ.center (1.50 * γ.radius)
          (SweepDomain.inward (1.8 * γ.radius)) (cz.current n γ w)) (cz.current n γ w))
    {next F' : FieldPair d} (hF' : F'.IsRepresentative)
    (hρ : ∀ y, F'.rho (g.T y) = next.rho y)
    (hh : ∀ y, F'.h (g.T y) = g.O * next.h y * g.O.transpose)
    (h : c.InstallRel kit n next) : cz.InstallRel kit n F' := by
  obtain ⟨-, w, hw, hρe, hhe⟩ := h
  have hadd := hm.hAddAll_move hd kit hstand hkit hpair hpair' hS hS' w hw
  refine ⟨hF', wMoved g M w, ?_, ?_, ?_⟩
  · intro γ' hγ'
    rw [hm.admitted] at hγ'
    obtain ⟨γ, hγ, rfl⟩ := hγ'
    rw [wMoved_apply]
    exact hm.isWitness hd (hw γ hγ)
  · refine g.ae_eq_of_T ?_
    filter_upwards [hρe] with y hy
    rw [hρ, hm.gAll_move, hm.rho, hy]
  · refine g.ae_eq_of_T ?_
    filter_upwards [hhe, (g.ae_iff _).mp hadd] with y hy hy'
    rw [hh, hy, g.actMat_T] at *
    simp only [hm.gAll_move, hm.h, hy', g.conj_add, g.conj_smul]

end RepairCtx.InstMoved

end IsotropicDrift.Construction

end
