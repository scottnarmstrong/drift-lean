/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivInstall.Factors
public import IsotropicDrift.Construction.KitSpec
import IsotropicDrift.Proofs.UpdateCovariance.Geometry

/-!
# The primitive and the correction of a group under a motion (`p.records`(v), Section 13)

Let the history `cz` be the history `c` moved by `g`. The current of the moved witness is the moved
current a.e., so by `activeUnion_act` the canonical active union moves; the covariance clause of
`p.sweep`(iv) (for the moved data) and its locality clause (for the null set on which the currents
differ) then show that `𝐏_γ` moves a.e. on `B`, and hence so does `h^add_γ`.
-/

@[expose] public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The potential `Θ` of `p.sweep` for moved data and a moved current (up to a null set), with the
canonical active union (Section 13). -/
theorem sweepTheta_move {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    (hstand : κ.Standing p) (hkit : SweepSpec κ p kit.sweepQ kit.sweepTheta) (g : UpdCovMotion d)
    (n : ℕ) {Us Vs : Set (Label d)} {x₀ : Vec d} {ρ : ℝ} {dom : SweepDomain}
    {J J' : Vec d → Vec d}
    (hpair : IsIncreasingPairBalls p n Us Vs)
    (hpair' : IsIncreasingPairBalls p n (Label.act g.O g.z '' Us) (Label.act g.O g.z '' Vs))
    (hS : SweepInput Us Vs x₀ ρ dom (activeUnion Us Vs x₀ ρ dom J) J)
    (hS' : SweepInput (Label.act g.O g.z '' Us) (Label.act g.O g.z '' Vs) (actPoint g.O g.z x₀) ρ
      dom (activeUnion (Label.act g.O g.z '' Us) (Label.act g.O g.z '' Vs) (actPoint g.O g.z x₀)
        ρ dom J') J')
    (hJ : J' =ᵐ[volume] actVec g.O g.z J) :
    kit.sweepTheta n (Label.act g.O g.z '' Us) (Label.act g.O g.z '' Vs) (actPoint g.O g.z x₀) ρ
        dom (activeUnion (Label.act g.O g.z '' Us) (Label.act g.O g.z '' Vs)
          (actPoint g.O g.z x₀) ρ dom J') J' =ᵐ[volume.restrict (eBall (actPoint g.O g.z x₀) ρ)]
      actMat g.O g.z (kit.sweepTheta n Us Vs x₀ ρ dom (activeUnion Us Vs x₀ ρ dom J) J) := by
  have hTa : (⇑g.T : Vec d → Vec d) = actPoint g.O g.z := funext g.T_apply
  have hVA := activeUnion_act g Us Vs x₀ ρ dom hJ
  rw [hTa] at hVA
  rw [hVA] at hS' ⊢
  have hcov := (((hkit hstand n).1 Us Vs hpair x₀ ρ dom (activeUnion Us Vs x₀ ρ dom J)).2.2.2
    g.O g.signed g.z J hS).2
  have hloc := (((hkit hstand n).1 (Label.act g.O g.z '' Us) (Label.act g.O g.z '' Vs) hpair'
    (actPoint g.O g.z x₀) ρ dom (actPoint g.O g.z '' activeUnion Us Vs x₀ ρ dom J)).2.2.1
    (Label.act g.O g.z '' Us) (Label.act g.O g.z '' Vs) hpair' rfl rfl J' (actVec g.O g.z J) hS'
    (ae_restrict_of_ae hJ)).2
  exact hloc.trans hcov

/-- The balls `𝒲_6` of the primitive of a group (Section 13). -/
abbrev RepairCtx.instUs (c : RepairCtx d) (n : ℕ) : Set (Label d) :=
  dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩

/-- The balls `𝒲_7` of the primitive of a group (Section 13). -/
abbrev RepairCtx.instVs (c : RepairCtx d) (n : ℕ) : Set (Label d) :=
  dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩

namespace RepairCtx.InstMoved

variable {g : UpdCovMotion d} {M : Motion d} {c cz : RepairCtx d} {n : ℕ}

theorem mapLabel_eq_act (hm : InstMoved g M c cz n) : mapLabel M.e = Label.act g.O g.z := by
  rw [hm.eq_T, ← g.lab_eq_mapLabel, g.lab_eq_act]

theorem nextLabels_move (hm : InstMoved g M c cz n) :
    cz.nextLabels n = Label.act g.O g.z '' c.nextLabels n := by
  unfold RepairCtx.nextLabels
  rw [hm.labels, hm.newLabels, ← image_union, hm.mapLabel_eq_act]

theorem dilatedBalls_move (hm : InstMoved g M c cz n) (i : Fin 8) :
    dilatedBalls cz.p n (cz.nextLabels n) i =
      Label.act g.O g.z '' dilatedBalls c.p n (c.nextLabels n) i := by
  rw [hm.nextLabels_move, ← g.lab_eq_act, g.dilatedBalls_lab]
  rfl

theorem current_move (hm : InstMoved g M c cz n) (γ : GroupBall d) (w : InstallWitness d) :
    cz.current n (M.moveGroup γ) (moveWitness g w) =ᵐ[volume]
      actVec g.O g.z (c.current n γ w) :=
  hm.flux_move γ w.u w.du

theorem instUs_move (hm : InstMoved g M c cz n) :
    cz.instUs n = Label.act g.O g.z '' c.instUs n := hm.dilatedBalls_move _

theorem instVs_move (hm : InstMoved g M c cz n) :
    cz.instVs n = Label.act g.O g.z '' c.instVs n := hm.dilatedBalls_move _

theorem center_move (hm : InstMoved g M c cz n) (γ : GroupBall d) :
    (M.moveGroup γ).center = actPoint g.O g.z γ.center := by
  change M.e γ.center = _
  rw [← g.T_apply, hm.point]

/-- The primitive `𝐏_γ` of the moved witness is the moved primitive, a.e. on `B` (Section 13). -/
theorem pGroup_move (hm : InstMoved g M c cz n) {κ : KitConstants d} (kit : Kit d)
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
    cz.pGroup kit n (M.moveGroup γ) (moveWitness g w) =ᵐ[volume.restrict
        (eBall (M.moveGroup γ).center (1.50 * γ.radius))]
      actMat g.O g.z (c.pGroup kit n γ w) := by
  rw [hm.instUs_move, hm.instVs_move, hm.center_move] at hS'
  rw [hm.instUs_move, hm.instVs_move, hm.params] at hpair'
  have h := sweepTheta_move hstand hkit g n hpair hpair' hS hS' (hm.current_move γ w)
  have e : cz.pGroup kit n (M.moveGroup γ) (moveWitness g w) =
      kit.sweepTheta n (cz.instUs n) (cz.instVs n) (M.moveGroup γ).center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius))
        (activeUnion (cz.instUs n) (cz.instVs n) (M.moveGroup γ).center (1.50 * γ.radius)
          (SweepDomain.inward (1.8 * γ.radius)) (cz.current n (M.moveGroup γ) (moveWitness g w)))
        (cz.current n (M.moveGroup γ) (moveWitness g w)) := rfl
  rw [e, hm.instUs_move, hm.instVs_move, hm.center_move]
  exact h

end RepairCtx.InstMoved


end IsotropicDrift.Construction

end
