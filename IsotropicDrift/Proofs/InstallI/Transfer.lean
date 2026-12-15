/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Construction.Representative
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.Merge.Repair

/-!
# The installed values for any family of witnesses (Section 13)

Any family of witnesses of the admitted groups gives the same installed values a.e. as the one
in `InstallRel`: the unit solutions agree on `W_γ`, so the currents agree a.e. on `B_{1.8R}(x_γ)`,
and the sweep operator is local (`p.sweep`(iv)).

The private lemmas `activeUnion_inward_congr` and `pGroup_ae_eq` repeat those of
`Proofs/Unit/InstallCongr`.
-/

public section

open PDE MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem activeUnion_inward_congr {Us Vs : Set (Label d)} {z : Vec d} {R R' : ℝ}
    {J J' : Vec d → Vec d}
    (hcomponent : ∀ x ∈ ballsSet Vs ∩ closure (eBall z R),
      connectedComponentIn (ballsSet Vs) x ⊆ eBall z R')
    (hJ : J =ᵐ[volume.restrict (eBall z R')] J') :
    activeUnion Us Vs z R (.inward R') J = activeUnion Us Vs z R (.inward R') J' := by
  let V := ballsSet (sweepRelevantBalls z R (.inward R') Vs)
  have hsub : V ⊆ ballsSet Vs := by
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨β, hβ.1, hxβ⟩
  have heq (x : Vec d) (hx : x ∈ V ∩ closure (eBall z R)) :
      (∫⁻ y in ballsSet Us ∩ connectedComponentIn V x,
        ENNReal.ofReal (vecEuclideanNorm (J y)) ^ (2 * d)) =
      ∫⁻ y in ballsSet Us ∩ connectedComponentIn V x,
        ENNReal.ofReal (vecEuclideanNorm (J' y)) ^ (2 * d) := by
    have hc := (connectedComponentIn_mono x hsub).trans (hcomponent x ⟨hsub hx.1, hx.2⟩)
    apply lintegral_congr_ae
    have hj : J =ᵐ[volume.restrict (ballsSet Us ∩ connectedComponentIn V x)] J' :=
      ae_mono (Measure.restrict_mono_set volume (inter_subset_right.trans hc)) hJ
    exact hj.mono fun _ hy => congrArg (fun v => ENNReal.ofReal (vecEuclideanNorm v) ^ (2 * d)) hy
  have hactive : {x ∈ V ∩ closure (eBall z R) | 0 < ∫⁻ y in ballsSet Us ∩
      connectedComponentIn V x, ENNReal.ofReal (vecEuclideanNorm (J y)) ^ (2 * d)} =
      {x ∈ V ∩ closure (eBall z R) | 0 < ∫⁻ y in ballsSet Us ∩
      connectedComponentIn V x, ENNReal.ofReal (vecEuclideanNorm (J' y)) ^ (2 * d)} := by
    ext x
    change (_ ∧ _) ↔ (_ ∧ _)
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, heq x hx ▸ h⟩, fun ⟨hx, h⟩ => ⟨hx, (heq x hx).symm ▸ h⟩⟩
  change (⋃ x ∈ _, connectedComponentIn V x) = ⋃ x ∈ _, connectedComponentIn V x
  rw [hactive]

private theorem RepairCtx.pGroup_ae_eq (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (γ : GroupBall d) (w w' : InstallWitness d) {κ : KitConstants d}
    (hp : κ.Standing c.p) (hkit : SweepSpec κ c.p kit.sweepQ kit.sweepTheta)
    (hpair : IsIncreasingPairBalls c.p n
      (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩))
    (hinput : let Us := dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩
      let Vs := dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩
      let dom := SweepDomain.inward (1.8 * γ.radius)
      SweepInput Us Vs γ.center (1.50 * γ.radius) dom
        (activeUnion Us Vs γ.center (1.50 * γ.radius) dom (c.current n γ w)) (c.current n γ w))
    (hJ : c.current n γ w =ᵐ[volume.restrict (eBall γ.center (1.8 * γ.radius))]
      c.current n γ w') :
    c.pGroup kit n γ w =ᵐ[volume.restrict (eBall γ.center (1.50 * γ.radius))]
      c.pGroup kit n γ w' := by
  let Us := dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩
  let Vs := dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩
  let z := γ.center
  let R := 1.50 * γ.radius
  let dom := SweepDomain.inward (1.8 * γ.radius)
  let J := c.current n γ w
  let J' := c.current n γ w'
  let VA := activeUnion Us Vs z R dom J
  have he : VA = activeUnion Us Vs z R dom J' :=
    activeUnion_inward_congr hinput.1.2.2.2.2 hJ
  have hlocal := ((hkit hp n).1 Us Vs hpair z R dom VA).2.2.1
    Us Vs hpair rfl rfl J J' hinput hJ
  change kit.sweepTheta n Us Vs z R dom VA J =ᵐ[volume.restrict (eBall z R)]
    kit.sweepTheta n Us Vs z R dom (activeUnion Us Vs z R dom J') J'
  rw [← he]
  exact hlocal.2

private theorem finsum_ae_congr_countable {ι A : Type*} [Countable ι] [AddCommMonoid A]
    {μ : Measure (Vec d)} {f g : ι → Vec d → A}
    (h : ∀ i, f i =ᵐ[μ] g i) :
    (fun x => ∑ᶠ i, f i x) =ᵐ[μ] fun x => ∑ᶠ i, g i x := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact congrArg finsum (funext hx)


/-- Any family of witnesses of the admitted groups gives the installed values of `InstallRel`
a.e. (Section 13; the unit solutions are unique, `l.unit`). -/
theorem RepairCtx.installRel_values_of_witness (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    {κ : KitConstants d} (hp : κ.Standing c.p)
    (hkit : SweepSpec κ c.p kit.sweepQ kit.sweepTheta)
    (hpair : IsIncreasingPairBalls c.p n
      (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩))
    (hinput : ∀ γ ∈ c.admitted n, ∀ w, c.IsWitness n γ w →
      let Us := dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩
      let Vs := dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩
      let dom := SweepDomain.inward (1.8 * γ.radius)
      SweepInput Us Vs γ.center (1.50 * γ.radius) dom
        (activeUnion Us Vs γ.center (1.50 * γ.radius) dom (c.current n γ w)) (c.current n γ w))
    (hagree : ∀ γ ∈ c.admitted n, ∀ w w', c.IsWitness n γ w → c.IsWitness n γ w' →
      w.u =ᵐ[volume.restrict (repairBall γ)] w'.u ∧
        w.du =ᵐ[volume.restrict (repairBall γ)] w'.du)
    {next : FieldPair d} (hs : c.InstallRel kit n next)
    (w : GroupBall d → InstallWitness d) (hw : ∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) :
    next.rho =ᵐ[volume] (fun x => c.gAll n w x * (c.upd n).rho x) ∧
      next.h =ᵐ[volume] (fun x => c.gAll n w x • (c.upd n).h x + c.hAddAll kit n w x) := by
  classical
  obtain ⟨hrep, w', hw', hρ, hh⟩ := hs
  have hu (γ : c.admitted n) := hagree γ γ.2 (w γ) (w' γ) (hw γ γ.2) (hw' γ γ.2)
  have hvalues (γ : c.admitted n) : EqOn (w γ).u (w' γ).u (repairBall γ) :=
    Measure.eqOn_open_of_ae_eq (hu γ).1 (isOpen_eBall _ _)
      (hw γ γ.2).2.1 (hw' γ γ.2).2.1
  have hfactor (x : Vec d) : c.gAll n w x = c.gAll n w' x := by
    unfold RepairCtx.gAll
    apply finprod_mem_congr rfl
    intro γ hγ
    unfold RepairCtx.gGroup
    split_ifs with hx
    · rw [hvalues ⟨γ, hγ⟩ hx]
    · rfl
  have hcorrection (γ : c.admitted n) :
      c.haddGroup kit n γ (w γ) =ᵐ[volume] c.haddGroup kit n γ (w' γ) := by
    have hS := hinput γ γ.2 (w γ) (hw γ γ.2)
    have hR : 0 < (γ : GroupBall d).radius := by
      have h := hS.1.1
      linarith only [h]
    have hsub : eBall (γ : GroupBall d).center (1.8 * (γ : GroupBall d).radius) ⊆
        repairBall γ := by
      intro x hx
      exact (show vecEuclideanNorm (x - (γ : GroupBall d).center) < _ from hx).trans_le
        (by linarith only [hR])
    have hJ : c.current n γ (w γ) =ᵐ[volume.restrict
        (eBall (γ : GroupBall d).center (1.8 * (γ : GroupBall d).radius))]
          c.current n γ (w' γ) := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hsub) (hu γ).1,
        ae_mono (Measure.restrict_mono_set volume hsub) (hu γ).2] with x hv hg
      simp only [RepairCtx.current, hv, hg]
    have hP := c.pGroup_ae_eq kit n γ (w γ) (w' γ) hp hkit hpair hS hJ
    filter_upwards [(ae_restrict_iff' (isOpen_eBall _ _).measurableSet).mp hP] with x hx
    unfold RepairCtx.haddGroup
    split_ifs with h
    · rw [hx h]
    · rfl
  have hdis : (c.admitted n).PairwiseDisjoint repairBall := by
    intro γ hγ γ' hγ' hne
    exact c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n hγ.2.1 hγ'.2.1 hne
  have hcount := hdis.countable_of_isOpen
    (fun γ _ => isOpen_eBall γ.center (2 * γ.radius)) (fun γ hγ => by
      have h := (hinput γ hγ (w γ) (hw γ hγ)).1.1
      refine ⟨γ.center, ?_⟩
      change vecEuclideanNorm (γ.center - γ.center) < 2 * γ.radius
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      linarith only [h])
  let : Countable (c.admitted n) := hcount.to_subtype
  have hsum : c.hAddAll kit n w =ᵐ[volume] c.hAddAll kit n w' := by
    have h := finsum_ae_congr_countable hcorrection
    filter_upwards [h] with x hx
    simpa only [← finsum_set_coe_eq_finsum_mem, RepairCtx.hAddAll] using hx
  constructor
  · refine hρ.trans (Eventually.of_forall fun x => ?_)
    simp only [hfactor x]
  · refine hh.trans ?_
    filter_upwards [hsum] with x hx
    rw [hfactor x, hx]

end IsotropicDrift.Construction

end
