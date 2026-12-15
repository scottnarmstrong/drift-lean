/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Proofs.RecordsLocalFields.Sweep
import IsotropicDrift.Proofs.RecordsLocal.LocalSearch
import IsotropicDrift.Proofs.RecordsLocal.LocalRecords
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.Merge.Repair

/-!
# The installed factors of one group, and the installed fields, near `U` (Section 13)

For an admitted group `γ` whose repair ball meets `U`, the solutions `u_γ` of two witnesses
coincide on `W_γ` (uniqueness of the unit-trace problem), hence the currents `𝐉_γ` agree a.e. on
`W_γ`, the factors `g_γ` agree everywhere and the corrections `h^add_γ` agree a.e. The installed
pairs of the two histories then agree a.e. on `U`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace RecordsAgree

variable {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n : ℕ} (A : RecordsAgree c c' U n)

include A

/-- Two witnesses of a group meeting `U`, one for each history, have the same unit-trace solution
on `W_γ` and a.e. the same current (Section 13), given uniqueness of the unit-trace
problem for the second history. -/
theorem reclocF_witness_agree (hn : 8 ≤ n) {γ : GroupBall d}
    (hγ : γ ∈ c.groups (c.activeAfter n) n) (hm : (repairBall γ ∩ U).Nonempty)
    (ha : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      RecNear U (3 * c.p.S.r (n + 1)) x → c.aNew n x = c'.aNew n x)
    (huniq : ∀ (u u' : PDE.Vec d → ℝ) (du du' : PDE.Vec d → PDE.Vec d),
      c'.IsUnitSolution n γ u du → c'.IsUnitSolution n γ u' du' →
        (∀ᵐ x ∂(volume.restrict (repairBall γ)), u x = u' x) ∧
          ∀ᵐ x ∂(volume.restrict (repairBall γ)), du x = du' x)
    {w w' : InstallWitness d} (hw : c.IsWitness n γ w) (hw' : c'.IsWitness n γ w') :
    EqOn w.u w'.u (repairBall γ) ∧
      ∀ᵐ x ∂(volume.restrict (repairBall γ)), c.current n γ w x = c'.current n γ w' x := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hopen : IsOpen (repairBall γ) := isOpen_eBall _ _
  obtain ⟨hu, hdu⟩ := huniq w.u w'.u w.du w'.du
    (A.reclocF_isUnitSolution hn hγ hm ha hw.1) hw'.1
  have heq : EqOn w.u w'.u (repairBall γ) :=
    Measure.eqOn_open_of_ae_eq hu hopen hw.2.1 hw'.2.1
  refine ⟨heq, ?_⟩
  have hcoef : ∀ᵐ x ∂(volume.restrict (repairBall γ)),
      c.aNew n x = c'.aNew n x ∧ c.eNew n x = c'.eNew n x ∧ c.theta n γ x = c'.theta n γ x := by
    refine (ae_restrict_iff' hopen.measurableSet).mpr ?_
    filter_upwards [ha, A.eNew] with x ha he hxB
    have hxn := A.reclocF_repairBall_near hn hγ hm hxB
    exact ⟨ha (hxn.mono (by linarith only [hT])), he (hxn.mono (by linarith only [hT])),
      A.reclocF_theta_eq hn hγ (hxn.mono (by linarith only [hT]))⟩
  filter_upwards [hcoef, hdu, ae_restrict_mem hopen.measurableSet] with x hx hdx hxB
  unfold RepairCtx.current
  rw [hx.1, hx.2.1, hx.2.2, hdx, heq hxB]

/-- **The factors of one group near `U`** (Section 13): for an admitted group whose
repair ball meets `U`, `g_γ` is the same for both histories, and `h^add_γ` agrees a.e. -/
theorem reclocF_group_agree (hn : 8 ≤ n) (kit : Kit d) {κ : KitConstants d}
    (hspec : SweepSpec κ c.p kit.sweepQ kit.sweepTheta) (hstand : κ.Standing c.p)
    (henl : ∀ (H : Set (Label d)), IsAdmissibleHierarchy c.p.S (n + 1) H →
      ∀ H' : Set (Label d), IsAdmissibleHierarchy c.p.S (n + 1) H' →
      10000 * c.p.S.r n ≤ c.p.S.r (n + 1) → ∀ E : Set (PDE.Vec d),
      (∀ z ∈ E, ∀ β : Label d, PDE.vecEuclideanNorm (β.center - z) ≤ 0.45 * c.p.S.r (n + 1) →
        (β ∈ H ↔ β ∈ H')) →
      ∀ i : Fin 8, ballsMeeting E (wBalls n H i) = ballsMeeting E (wBalls n H' i))
    (hadm : IsAdmissibleHierarchy c.p.S (n + 1) (c.nextLabels n))
    (hadm' : IsAdmissibleHierarchy c.p.S (n + 1) (c'.nextLabels n))
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) (hm : (repairBall γ ∩ U).Nonempty)
    (ha : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      RecNear U (3 * c.p.S.r (n + 1)) x → c.aNew n x = c'.aNew n x)
    (huniq : ∀ (u u' : PDE.Vec d → ℝ) (du du' : PDE.Vec d → PDE.Vec d),
      c'.IsUnitSolution n γ u du → c'.IsUnitSolution n γ u' du' →
        (∀ᵐ x ∂(volume.restrict (repairBall γ)), u x = u' x) ∧
          ∀ᵐ x ∂(volume.restrict (repairBall γ)), du x = du' x)
    (hpair : IsIncreasingPairBalls c.p n
      (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩))
    (hpair' : IsIncreasingPairBalls c.p n
      (dilatedBalls c'.p n (c'.nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls c'.p n (c'.nextLabels n) ⟨7, by decide⟩))
    (hcomp : ∀ x ∈ ballsSet (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩) ∩
        closure (eBall γ.center (1.50 * γ.radius)),
      connectedComponentIn (ballsSet (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩)) x ⊆
        eBall γ.center (1.51 * γ.radius))
    {w w' : InstallWitness d} (hw : c.IsWitness n γ w) (hw' : c'.IsWitness n γ w')
    (hinput : SweepInput (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩) γ.center (1.50 * γ.radius)
      (SweepDomain.inward (1.8 * γ.radius))
      (activeUnion (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
        (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩) γ.center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius)) (c.current n γ w)) (c.current n γ w)) :
    (∀ x, c.gGroup n γ w x = c'.gGroup n γ w' x) ∧
      c.haddGroup kit n γ w =ᵐ[volume] c'.haddGroup kit n γ w' := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hg := hγ.2.1
  obtain ⟨h0, hR⟩ := (A.sizes hn).2.2 γ hg
  obtain ⟨hu, hJ⟩ := A.reclocF_witness_agree hn hg hm ha huniq hw hw'
  have hzeta (x : PDE.Vec d) (hx : x ∈ repairBall γ) : c.zeta n γ x = c'.zeta n γ x :=
    A.reclocF_zeta_eq h0 hR
      ((A.reclocF_repairBall_near hn hg hm hx).mono (by linarith only [hT]))
  constructor
  · intro x
    unfold RepairCtx.gGroup
    split_ifs with hx
    · rw [hzeta x hx, hu hx]
    · rfl
  have hsubB : eBall γ.center (1.8 * γ.radius) ⊆ repairBall γ := by
    intro z hz
    have h1 : PDE.vecEuclideanNorm (z - γ.center) < 1.8 * γ.radius := hz
    change PDE.vecEuclideanNorm (z - γ.center) < 2 * γ.radius
    linarith only [h1, h0]
  have hJ' : ∀ᵐ x ∂volume.restrict (eBall γ.center (1.8 * γ.radius)),
      c.current n γ w x = c'.current n γ w' x :=
    ae_restrict_of_ae_restrict_of_subset hsubB hJ
  have hrel := A.reclocF_relevantBalls_eq hn henl hadm hadm' hg hm
  have hcomp' : ∀ x ∈ ballsSet (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩) ∩
        closure (eBall γ.center (1.50 * γ.radius)),
      connectedComponentIn (ballsSet (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩)) x ⊆
        eBall γ.center (1.8 * γ.radius) := by
    intro x hx z hz
    have h1 : PDE.vecEuclideanNorm (z - γ.center) < 1.51 * γ.radius := hcomp x hx hz
    change PDE.vecEuclideanNorm (z - γ.center) < 1.8 * γ.radius
    linarith only [h1, h0]
  have hVA := reclocF_activeUnion_congr (hrel ⟨6, by decide⟩) (hrel ⟨7, by decide⟩) hcomp' hJ'
  have hP := (((hspec hstand n).1 _ _ hpair γ.center (1.50 * γ.radius)
      (SweepDomain.inward (1.8 * γ.radius)) _).2.2.1 _ _ hpair' (hrel ⟨6, by decide⟩)
      (hrel ⟨7, by decide⟩) (c.current n γ w) (c'.current n γ w') hinput hJ').2
  rw [hVA] at hP
  have hP' : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ eBall γ.center (1.50 * γ.radius) →
      c.pGroup kit n γ w x = c'.pGroup kit n γ w' x := by
    refine (ae_restrict_iff' (isOpen_eBall _ _).measurableSet).mp ?_
    rw [← hVA] at hP
    refine hP.trans (Filter.EventuallyEq.of_eq ?_)
    unfold RepairCtx.pGroup
    rw [hVA, A.p]
  filter_upwards [hP'] with x hx
  unfold RepairCtx.haddGroup
  split_ifs with hxB
  · have hxW : x ∈ repairBall γ := by
      refine hsubB ?_
      have h1 : PDE.vecEuclideanNorm (x - γ.center) < 1.50 * γ.radius := hxB
      change PDE.vecEuclideanNorm (x - γ.center) < 1.8 * γ.radius
      linarith only [h1, h0]
    rw [hzeta x hxW, hx hxB]
  · rfl

/-- **The installed fields near `U`** (Section 13): if the updated pairs agree a.e. near
`U` and the factors of the admitted groups whose repair balls meet `U` agree, then any two
installations agree a.e. on `U`. -/
theorem reclocF_install_agree (hU : IsOpen U) (kit : Kit d)
    (hupd : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), RecNear U (3 * c.p.S.r (n + 1)) x →
      (c.upd n).rho x = (c'.upd n).rho x ∧ (c.upd n).h x = (c'.upd n).h x)
    (hgroup : 8 ≤ n → ∀ γ ∈ c.admitted n, (repairBall γ ∩ U).Nonempty →
      ∀ w w' : InstallWitness d, c.IsWitness n γ w → c'.IsWitness n γ w' →
        (∀ x, c.gGroup n γ w x = c'.gGroup n γ w' x) ∧
          c.haddGroup kit n γ w =ᵐ[volume] c'.haddGroup kit n γ w')
    {next next' : FieldPair d} (hnext : c.InstallRel kit n next)
    (hnext' : c'.InstallRel kit n next') :
    ∀ᵐ x ∂volume.restrict U, next.rho x = next'.rho x ∧ next.h x = next'.h x := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  obtain ⟨-, w, hw, hρ, hh⟩ := hnext
  obtain ⟨-, w', hw', hρ', hh'⟩ := hnext'
  have hstage {γ : GroupBall d} (hγ : γ ∈ c.admitted n) : 8 ≤ n := by
    have := hγ.1
    omega
  have hboth (γ : GroupBall d) (hm : (repairBall γ ∩ U).Nonempty) :
      γ ∈ c.admitted n ↔ γ ∈ c'.admitted n := by
    refine ⟨fun h => A.reclocF_admitted (hstage h) h hm, fun h => ?_⟩
    have : 8 ≤ n := by
      have := h.1
      omega
    exact A.symm.reclocF_admitted this h hm
  set G : Set (GroupBall d) := {γ | γ ∈ c.admitted n ∧ (repairBall γ ∩ U).Nonempty} with hG
  have hagree (γ : GroupBall d) (hγ : γ ∈ G) :
      (∀ x, c.gGroup n γ (w γ) x = c'.gGroup n γ (w' γ) x) ∧
        c.haddGroup kit n γ (w γ) =ᵐ[volume] c'.haddGroup kit n γ (w' γ) :=
    hgroup (hstage hγ.1) γ hγ.1 hγ.2 _ _ (hw γ hγ.1) (hw' γ ((hboth γ hγ.2).mp hγ.1))
  have hcount : G.Countable := by
    have hdis : G.PairwiseDisjoint repairBall := fun _ h₁ _ h₂ hne =>
      c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n h₁.1.2.1 h₂.1.2.1 hne
    exact hdis.countable_of_isOpen (fun _ _ => isOpen_eBall _ _)
      (fun _ hγ => hγ.2.mono inter_subset_left)
  have : Countable G := hcount.to_subtype
  have hadd : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ γ : G,
      c.haddGroup kit n γ (w γ) x = c'.haddGroup kit n γ (w' γ) x :=
    ae_all_iff.mpr fun γ => (hagree γ.1 γ.2).2
  filter_upwards [ae_restrict_of_ae hρ, ae_restrict_of_ae hρ', ae_restrict_of_ae hh,
    ae_restrict_of_ae hh', ae_restrict_of_ae hupd, ae_restrict_of_ae hadd,
    ae_restrict_mem hU.measurableSet] with x h1 h2 h3 h4 h5 h6 hxU
  obtain ⟨huρ, huh⟩ := h5 (recNear_of_mem hxU (by positivity))
  have hmeet {γ : GroupBall d} (hx : x ∈ repairBall γ) : (repairBall γ ∩ U).Nonempty :=
    ⟨x, hx, hxU⟩
  have hgAll : c.gAll n w x = c'.gAll n w' x := by
    unfold RepairCtx.gAll
    rw [finprod_mem_def, finprod_mem_def]
    refine finprod_congr fun γ => ?_
    by_cases hx : x ∈ repairBall γ
    · by_cases hγ : γ ∈ c.admitted n
      · rw [mulIndicator_of_mem hγ, mulIndicator_of_mem ((hboth γ (hmeet hx)).mp hγ)]
        exact (hagree γ ⟨hγ, hmeet hx⟩).1 x
      · rw [mulIndicator_of_notMem hγ,
          mulIndicator_of_notMem (fun h => hγ ((hboth γ (hmeet hx)).mpr h))]
    · have e1 : c.gGroup n γ (w γ) x = 1 := by simp only [RepairCtx.gGroup, hx, ↓reduceIte]
      have e2 : c'.gGroup n γ (w' γ) x = 1 := by simp only [RepairCtx.gGroup, hx, ↓reduceIte]
      classical
      simp only [mulIndicator_apply, e1, e2, ite_self]
  have hhAll : c.hAddAll kit n w x = c'.hAddAll kit n w' x := by
    unfold RepairCtx.hAddAll
    rw [finsum_mem_def, finsum_mem_def]
    refine finsum_congr fun γ => ?_
    by_cases hx : x ∈ eBall γ.center (1.50 * γ.radius)
    · have hxW : x ∈ repairBall γ := by
        have h1 : PDE.vecEuclideanNorm (x - γ.center) < 1.50 * γ.radius := hx
        have h0 := PDE.vecEuclideanNorm_nonneg (x - γ.center)
        change PDE.vecEuclideanNorm (x - γ.center) < 2 * γ.radius
        linarith only [h0, h1]
      by_cases hγ : γ ∈ c.admitted n
      · rw [indicator_of_mem hγ, indicator_of_mem ((hboth γ (hmeet hxW)).mp hγ)]
        exact h6 ⟨γ, hγ, hmeet hxW⟩
      · rw [indicator_of_notMem hγ,
          indicator_of_notMem (fun h => hγ ((hboth γ (hmeet hxW)).mpr h))]
    · have e1 : c.haddGroup kit n γ (w γ) x = 0 := by
        simp only [RepairCtx.haddGroup, hx, ↓reduceIte]
      have e2 : c'.haddGroup kit n γ (w' γ) x = 0 := by
        simp only [RepairCtx.haddGroup, hx, ↓reduceIte]
      classical
      simp only [indicator_apply, e1, e2, ite_self]
  exact ⟨by rw [h1, h2, hgAll, huρ], by rw [h3, h4, hgAll, hhAll, huh]⟩

end RecordsAgree

end IsotropicDrift.Construction

end
