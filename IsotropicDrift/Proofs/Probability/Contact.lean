/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.Probability.ContactWitnesses
import IsotropicDrift.Proofs.Probability.ContactGeometry
import IsotropicDrift.Proofs.Probability.ContactWeight
import IsotropicDrift.Proofs.Probability.ContactMeasurable
import IsotropicDrift.Proofs.Probability.ContactScales
import IsotropicDrift.Proofs.Probability.CapTail
import IsotropicDrift.Proofs.Probability.Realizations
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.Probability.Separated
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Foundations.ProbIndep.FieldSigma

/-! # Contact with a repair ball (Section 14) -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem contactCores_eq_of_unique {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {j : ℕ} {z : Fin d → ℤ} {ω : Realization d} {γ : GroupBall d}
    (hγ : γ ∈ contactGroups p kit run j z ω)
    (hu : ∀ γ' ∈ contactGroups p kit run j z ω, γ' = γ) :
    contactCores p kit run j z ω = (groupCores γ).ncard := by
  have he : contactGroups p kit run j z ω = {γ} := by
    ext x
    exact ⟨fun hx => mem_singleton_iff.mpr (hu x hx), fun hx => (mem_singleton_iff.mp hx).symm ▸ hγ⟩
  rw [contactCores, he, finsum_mem_singleton]

private theorem contact_witnesses_at {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {n : ℕ} {ω : Realization d} {z : Fin d → ℤ}
    (hd : 0 < d) (hn : 8 ≤ n) (hsize : Real.sqrt d ≤ p.S.r n)
    (hω : ω ∈ contactEvent p kit run (n + 1) z)
    (hH : IsAdmissibleHierarchy p.S n (run.state n ω).labels)
    (hHoles : ∀ h ≤ n, ∀ D ∈ holeSet (run.state h ω).labels,
      D.rootRadius ≤ p.S.r h / 4 ∧ D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hR : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n, γ.radius ≤ p.S.r (n + 1) ∧
      ∀ q ∈ groupRecords γ, (RepairCtx.ofRun p (good p kit run) run ω).cluster q ⊆
        closedEBall γ.center γ.radius)
    (A : Finset (Fin d → ℤ))
    (hA : ∀ w : Fin d → ℤ, latticePoint w ∈ cube (latticePoint z) (61 * p.S.r (n + 1)) → w ∈ A) :
    ∃ W : Fin 5 → Finset (Fin d → ℤ), contactCores p kit run (n + 1) z ω ≤ ∑ i, (W i).card ∧
      1 ≤ (W 0).card ∧ ∀ i : Fin 5, let h := n + 1 - 9 + (i : ℕ)
        W i ⊆ A ∧
        (∀ w ∈ W i, ∀ v ∈ W i, w ≠ v → 64 * p.S.r h ≤ dist (latticePoint w) (latticePoint v)) ∧
        ∀ w ∈ W i, failure p run h (good p kit run h) w ω := by
  obtain ⟨γ, hγ, hu⟩ := contactGroup_unique (p := p) (kit := kit) (run := run) (j := n + 1) hd
    (by simpa only [Nat.succ_sub_one] using hsize) z hω
  have hg : γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n := by
    have hg' := hγ.1
    rw [Nat.succ_sub_one] at hg'
    exact hg'
  have ha := hR γ hg
  rw [contactCores_eq_of_unique (p := p) (kit := kit) (run := run) (j := n + 1) hγ hu]
  exact contactGroup_witness_sets (p := p) (kit := kit) (run := run) (n := n) (ω := ω) (z := z)
    hd hn hγ hH hHoles ha.1 ha.2 A hA

/-- Lemma `l.contact` (Section 14), conditional on `records_and_sealing` (Records.lean,
part (iv), Section 14), `records_measurable` (Records.lean, part (v), Section 14), and
`update_a` (Update.lean, the update locality used to compose the Borel output at Section 14). -/
theorem contact_of_inputs (hd : 3 ≤ d)
    (hRecords :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis  p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          -- (i)
          (pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ⊆ c.mask (n + 1) ∧
            ∀ e ∈ (run.state (n + 1) ω).pending,
              ∀ x ∈ region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius),
                ∀ ε : ℝ, 0 < ε → ∃ y ∈ c.cluster e.owner,
                  PDE.vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε) ∧
          -- (ii)
          (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω → ∀ h : ℕ, h ≤ n → n + 1 ≤ h + 9 →
            ∀ S : Set (PDE.Vec d), c.IsRawSites h S →
              (c.clusterSet h S ∩ cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty →
              ∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
                PDE.vecEuclideanNorm (y - y') ≤ c.aRad h) ∧
          -- (iii)
          (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω →
            SealAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
            ResidualBoundAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
            c.mask n ∩ cube (latticePoint z) (32 * p.S.r (n + 1)) ⊆
              pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ∪ c.newRegion n) ∧
          -- (iv)
          (IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
            LabelCountFive p.S (run.state (n + 1) ω).labels ∧
            ∀ γ ∈ c.admitted n, γ.radius ≤ p.S.r (n + 1) ∧
              ∀ q ∈ groupRecords γ, c.cluster q ⊆ closedEBall γ.center γ.radius))
    (hMeas :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        let m := recordsInputSigma p run (good p kit run) n (thicken (3 * p.S.r (n + 1)) U)
        @Measurable (RealSpace d p.Lam) (State d) m (stateSigma U)
            (fun ω => run.state (n + 1) ω.1) ∧
          ∀ z : Fin d → ℤ, closure (cube (latticePoint z) 1) ⊆ U →
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
            Measurable[m] (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z})
    (hUpdate :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
      (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
        (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
      (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
          (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
        let jj' : PDE.Vec d → PDE.Mat d := fun x =>
          (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
        IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
          ((run.upd n ω).dh i j)) ∧
        (∀ x, IsSkew ((run.upd n ω).h x)) ∧
        (∀ x, 0 < χ x) ∧
        (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
          (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
          A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
        (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
          |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
          OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
            (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
              |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
        (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ j : ℕ, 9 ≤ j → IsRunUpTo p kit P X run j →
      (∀ i ≤ j - 1, InductionHypothesis p kit P X run i) →
      ∀ z : Fin d → ℤ,
        (∀ ω : RealSpace d p.Lam, ω.1 ∈ contactEvent p kit run j z →
          ∃! γ, γ ∈ contactGroups p kit run j z ω.1) ∧
        AEMeasurable (fun ω => contactCores p kit run j z (X ω)) P ∧
        NullMeasurableSet (X ⁻¹' contactEvent p kit run j z) P ∧
        NullMeasurableSet (X ⁻¹' coreHitEvent p kit run j z) P ∧
        ∀ q : ℝ, (p.K.upsilon p.α : ℝ) ≤ q → q ≤ 100 * (j + 1 : ℝ) ^ 2 * p.K.upsilon p.α →
          ∫⁻ ω, (X ⁻¹' contactEvent p kit run j z).indicator
            (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
              (q * (contactCores p kit run j z (X ω) : ℝ)))) ω ∂P ≤
            ENNReal.ofReal (2 * p.S.r (j - 9) ^
              (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) := by
  obtain ⟨C, hSep⟩ := separated_failures hd
  have hRoots := hole_roots hd
  unfold ForConstructionsK EventuallyDim at hSep hRecords hMeas hUpdate ⊢
  unfold ForHierarchyScales EventuallyDim at hRoots
  intro κ
  specialize hSep κ
  specialize hRecords κ
  specialize hMeas κ
  specialize hUpdate κ
  filter_upwards [hSep, hRecords, hMeas, hUpdate, hRoots] with γA hSep hRecords hMeas hUpdate hRoots
  filter_upwards [hSep, hRecords, hMeas, hUpdate, hRoots] with cEff hSep hRecords hMeas hUpdate hRoots
  filter_upwards [hSep, hRecords, hMeas, hUpdate, hRoots] with rSep hSep hRecords hMeas hUpdate hRoots
  filter_upwards [hSep, hRecords, hMeas, hUpdate, hRoots] with cShell hSep hRecords hMeas hUpdate hRoots
  filter_upwards [hSep, hRecords, hMeas, hUpdate, hRoots] with cB hSep hRecords hMeas hUpdate hRoots
  filter_upwards [hSep, hRecords, hMeas, hUpdate, hRoots] with cCap hSep hRecords hMeas hUpdate hRoots
  filter_upwards [hSep, hRecords, hMeas, hUpdate, hRoots] with cDep hSep hRecords hMeas hUpdate hRoots
  filter_upwards [hSep, hRecords, hMeas, hUpdate, hRoots] with c0 hSep hRecords hMeas hUpdate hRoots
  intro K hγ hEff hR hShell h0 E hB hCap hDep α hα hαd
  specialize hSep K hγ hEff hR hShell h0 E hB hCap hDep α hα hαd
  specialize hRecords K hγ hEff hR hShell h0 E hB hCap hDep α hα hαd
  specialize hMeas K hγ hEff hR hShell h0 E hB hCap hDep α hα hαd
  specialize hUpdate K hγ hEff hR hShell h0 E hB hCap hDep α hα hαd
  specialize hRoots K hγ hEff hR hShell h0 E hB hCap hDep α hα hαd
  obtain ⟨M, hM⟩ := contact_scale_threshold K hd hα
  unfold EventuallyScales at hSep hRecords hMeas hUpdate hRoots ⊢
  filter_upwards [hSep, hRecords, hMeas, hUpdate, hRoots, eventually_ge_atTop M]
    with m hSep hRecords hMeas hUpdate hRoots hm
  filter_upwards [hSep, hRecords, hMeas, hUpdate, hRoots, self_mem_nhdsWithin]
    with η hSep hRecords hMeas hUpdate hRoots hη
  intro S hS Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  let X := realize a bs
  have hX := ae_realize_mem hd hα (show 0 < η from hη) henv hell hscale
  have hd0 : 0 < d := by omega
  obtain ⟨hD, hsize, hsmall, hlarge, hpow⟩ := hM S (hS ▸ hm)
  have hSep' := hSep S hS Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hRec' := hRecords S hS Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hMeas' := hMeas S hS Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hUpd' := hUpdate S hS Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  intro run j hj hr hi z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hn : 8 ≤ n := by omega
  have hInd (h : ℕ) (hh : h ≤ n) : InductionHypothesis p kit P X run h :=
    hi h (by simpa only [Nat.succ_sub_one] using hh)
  have hUpd := (hUpd' run n (hr.restrict (Nat.le_succ n)) hInd
    (fun ω hω => (hr.step n (Nat.lt_succ_self n) ω hω).1)).1
  obtain ⟨hN, hContact, hHit⟩ := contact_observables_of_records (P := P) (a := a) (bs := bs)
    (p := p) (kit := kit) (run := run) (n := n) henv hX hInd hUpd
    (fun U ho hb => (hMeas' run n hr hInd U ho hb).2) z
  refine ⟨fun ω hω => contactGroup_unique (p := p) (kit := kit) (run := run) (j := n + 1)
    hd0 (by simpa only [Nat.succ_sub_one] using hsize n) z hω, hN, hContact, hHit, ?_⟩
  intro q hq hq'
  let R : ℕ := 3 ^ S.m (n + 1)
  have hcast : (R : ℝ) = S.r (n + 1) := by simp only [R, ScaleParameters.r, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨A, hA⟩ := exists_lattice_window z R (c := 61) (by norm_num)
  rw [hcast] at hA
  let date (i : Fin 5) := n + 1 - 9 + (i : ℕ)
  have hdate (i : Fin 5) : date i ≤ n := by
    dsimp [date]
    have := i.isLt
    omega
  have hSepAt (i : Fin 5) :=
    let H := hInd (date i) (hdate i)
    hSep' run (date i) (hr.restrict ((hdate i).trans (Nat.le_succ n))) H.h1_state H.h1_events H.h5 H.h6
  apply contact_integral_from_witnesses (X := X) (p := p) (kit := kit) (run := run) (j := n + 1)
    z A q ((Nat.cast_nonneg _).trans hq) hX hContact hN hD.le (hlarge _)
    (fun i => hpow (n + 1) (date i) q (by dsimp [date]; omega) hq')
    (fun i => failureBound C p (date i)) ?_ (fun i => (hSepAt i).2.1 A) ?_ ?_
  · intro i w
    have h := (hSepAt i).1 w
    obtain ⟨B, hB, he⟩ := exists_fieldSigma_event (S.m (date i))
      (cube (latticePoint w) (60 * S.r (date i))) hX
      (E := {ω | failure p run (date i) (good p kit run (date i)) w ω}) h.1
    exact ⟨⟨B, Foundations.fieldSigma_le henv _ _ _ hB, he⟩, h.2⟩
  · intro i
    have hh := (hSepAt i).2.2 (n + 1) (Nat.succ_pos n) (by dsimp [date]; omega)
      (Nat.lt_succ_of_le (hdate i)) A z (fun w hw => (hA w).mp hw)
    rw [show -(7 * (K.upsilon α : ℝ) * K.delta1 α / 8) =
      -(7 * ((K.upsilon α : ℝ) * K.delta1 α)) / 8 by ring] at hh
    exact hh
  · intro ω hω hw
    have hHoles (h : ℕ) (hh : h ≤ n) (D : Hole d) (hD : D ∈ holeSet (run.state h (X ω)).labels) :
        D.rootRadius ≤ p.S.r h / 4 ∧ D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) := by
      have hH := ((hInd h hh).h2 (X ω) hω).1
      obtain ⟨⟨β, hβ, _, he, _⟩, _, _, hsub⟩ := hRoots S hS h _ hH D hD
      exact ⟨contact_root_radius_le hH hsmall ⟨β, hβ, he⟩, hsub⟩
    let c := RepairCtx.ofRun p (good p kit run) run (X ω)
    have hRadii := (hRec' run n hr hInd (X ω) hω c rfl).2.2.2.2.2
    exact contact_witnesses_at (p := p) (kit := kit) (run := run) (n := n) (ω := X ω) (z := z)
      hd0 hn (hsize n) hw
      ((hInd n le_rfl).h2 (X ω) hω).1 hHoles hRadii A (fun w => (hA w).mpr)

end IsotropicDrift.Construction
