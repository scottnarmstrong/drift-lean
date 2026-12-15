/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.StepRel
import IsotropicDrift.Foundations.Blackwell.CountingFamily
import IsotropicDrift.Foundations.Blackwell.Records
import PDEFoundation.Sobolev.WeakDerivative.Congruence

/-!
# The records input principle for agreeing histories (Section 13)

`p.records` states its locality in terms of two histories which agree on `V`
(`RepairCtx.AgreeOn`: values and weak gradients of the states and of the updated pair, labels,
pending entries, good events and the realization). For continuous representatives, two
realizations with the same observables on an open set `V` have agreeing histories, so an
`F_L(ℝ^d)`-measurable function determined by the agreement of histories is
`recordsInputSigma`-measurable.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Two representatives with the same local integrals over the open set `V` agree a.e. on `V`,
together with their weak gradients. -/
theorem FieldPair.IsRepresentative.ae_agree_of_localIntegrals_eq {V : Set (PDE.Vec d)}
    (hV : IsOpen V) {F G : FieldPair d} (hF : F.IsRepresentative) (hG : G.IsRepresentative)
    (h : localIntegrals V F.values = localIntegrals V G.values) :
    ∀ᵐ x ∂(volume.restrict V),
      F.rho x = G.rho x ∧ F.drho x = G.drho x ∧ F.h x = G.h x ∧
        ∀ i j, F.dh i j x = G.dh i j x := by
  obtain ⟨T, hT⟩ := Foundations.blackwell_exists_determining_testSets hV.measurableSet
  have hval : ∀ᵐ x ∂(volume.restrict V), ∀ o, F.values x o = G.values x o :=
    ae_all_iff.mpr fun o => hT _ _
      (fun B => integrableOn_values_of_isRepresentative hF B.2.2.1 o)
      (fun B => integrableOn_values_of_isRepresentative hG B.2.2.1 o)
      fun n => congrFun (congrFun h (T n)) o
  have hρ : F.rho =ᵐ[volume.restrict V] G.rho := hval.mono fun x hx => hx none
  have hh : ∀ i j, (fun x => F.h x i j) =ᵐ[volume.restrict V] fun x => G.h x i j :=
    fun i j => hval.mono fun x hx => hx (some (i, j))
  have hp : ∀ _ : Fin d, (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := fun i => by
    exact_mod_cast (show 1 ≤ 2 * d by have := i.pos; omega)
  have hloc : ∀ (i : Fin d) {g : PDE.Vec d → ℝ},
      (∀ K : Set (PDE.Vec d), Bornology.IsBounded K →
        MemLp g (2 * d : ℕ) (volume.restrict K)) → LocallyIntegrableOn g V volume := by
    intro i g hg
    refine LocallyIntegrable.locallyIntegrableOn (locallyIntegrable_iff.mpr fun K hK => ?_) V
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (hg K hK.isBounded).integrable (hp i)
  have hdρ : ∀ᵐ x ∂(volume.restrict V), ∀ i, F.drho x i = G.drho x i := by
    refine ae_all_iff.mpr fun i => ?_
    exact PDE.HasWeakPartialDerivOn.ae_eq_of_ae_eq_value (i := i) hV
      (hF.1.locallyIntegrable.locallyIntegrableOn V)
      (hG.1.locallyIntegrable.locallyIntegrableOn V)
      (hloc i fun K hK => (hF.2.2.2.2 K hK).1 i) (hloc i fun K hK => (hG.2.2.2.2 K hK).1 i)
      hρ ((hF.2.2.1.restrict hV (subset_univ V)) i) ((hG.2.2.1.restrict hV (subset_univ V)) i)
  have hdh : ∀ᵐ x ∂(volume.restrict V), ∀ i j k, F.dh i j x k = G.dh i j x k := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
    have hcF : Continuous fun x => F.h x i j :=
      (continuous_apply j).comp ((continuous_apply i).comp hF.2.1)
    have hcG : Continuous fun x => G.h x i j :=
      (continuous_apply j).comp ((continuous_apply i).comp hG.2.1)
    exact PDE.HasWeakPartialDerivOn.ae_eq_of_ae_eq_value (i := k) hV
      (hcF.locallyIntegrable.locallyIntegrableOn V)
      (hcG.locallyIntegrable.locallyIntegrableOn V)
      (hloc k fun K hK => (hF.2.2.2.2 K hK).2 i j k)
      (hloc k fun K hK => (hG.2.2.2.2 K hK).2 i j k)
      (hh i j) (((hF.2.2.2.1 i j).restrict hV (subset_univ V)) k)
      (((hG.2.2.2.1 i j).restrict hV (subset_univ V)) k)
  filter_upwards [hval, hdρ, hdh] with x h1 h2 h3
  refine ⟨h1 none, funext h2, ?_, fun i j => funext (h3 i j)⟩
  ext i j
  exact h1 (some (i, j))

/-- An `F_L(ℝ^d)`-measurable function which takes the same value at two realizations whose
histories agree on the open set `V` is `recordsInputSigma`-measurable (continuous
representatives, finitely many labels and pending entries meeting `V`). -/
theorem measurable_recordsInputSigma_of_agreeOn {p : ConstructionParams d} {run : Run d}
    {E : ℕ → (Fin d → ℤ) → Realization d → Prop} {n L : ℕ} {V : Set (PDE.Vec d)}
    (hV : IsOpen V) (hLam : 0 < p.Lam) (hL : p.S.m (n + 1) ≤ L)
    (hst : ∀ k ≤ n, Measurable[realSigmaOn p.Lam L univ, stateSigma V]
      (fun ω : RealSpace d p.Lam => run.state k ω.1))
    (hev : ∀ k ≤ n, ∀ z : Fin d → ℤ, latticePoint z ∈ V →
      MeasurableSet[realSigmaOn p.Lam L univ] {ω : RealSpace d p.Lam | E k z ω.1})
    (hup : Measurable[realSigmaOn p.Lam L univ]
      (fun ω : RealSpace d p.Lam => localIntegrals V (run.upd n ω.1).values))
    (hrep : ∀ k ≤ n, ∀ ω : RealSpace d p.Lam, (run.state k ω.1).fields.IsRepresentative)
    (huprep : ∀ ω : RealSpace d p.Lam, (run.upd n ω.1).IsRepresentative)
    (hlab : ∀ k ≤ n, ∀ ω : RealSpace d p.Lam,
      (labelsMeeting V (run.state k ω.1).labels).Finite)
    (hpen : ∀ k ≤ n, ∀ ω : RealSpace d p.Lam,
      (pendingMeeting V (run.state k ω.1).pending).Finite)
    {β : Type*} [MeasurableSpace β] {f : RealSpace d p.Lam → β}
    (hf : Measurable[realSigmaOn p.Lam L univ] f)
    (hdet : ∀ ω ω' : RealSpace d p.Lam,
      (RepairCtx.ofRun p E run ω.1).AgreeOn (RepairCtx.ofRun p E run ω'.1) V n →
      f ω = f ω') :
    Measurable[recordsInputSigma p run E n V] f := by
  refine measurable_recordsInputSigma_of_determined hV.measurableSet hLam hL hst hev hup
    (fun k hk ω B o => integrableOn_values_of_isRepresentative (hrep k hk ω) B.2.2.1 o)
    (fun ω B o => integrableOn_values_of_isRepresentative (huprep ω) B.2.2.1 o)
    hlab hpen hf fun ω ω' hs he hu ha hb => hdet ω ω' ?_
  refine ⟨fun k hk => ⟨?_, (hs k hk).2.1, (hs k hk).2.2, he k hk⟩, ?_, ha, hb⟩
  · exact FieldPair.IsRepresentative.ae_agree_of_localIntegrals_eq hV (hrep k hk ω)
      (hrep k hk ω') (hs k hk).1
  · exact FieldPair.IsRepresentative.ae_agree_of_localIntegrals_eq hV (huprep ω) (huprep ω') hu

end IsotropicDrift.Construction

end
