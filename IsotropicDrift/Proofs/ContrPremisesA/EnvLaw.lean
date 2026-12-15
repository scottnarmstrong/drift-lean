/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Proofs.Cover.Stationary
import IsotropicDrift.Proofs.RunExists.Perm
public import Mathlib.Probability.IdentDistrib

/-!
# Laws of functions of the realization under translations and signed permutations

A function of the realization which is a measurable function `Ψ` of the local integrals of the
whole field (on the realization space) has the same law at `ω.shift z` and at `ω` (by (A1)), and
at `ω.perm R` and `ω` (by (A4)).
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The whole-field restriction datum (local integrals) of a realization. -/
noncomputable abbrev wholeDatum (ω : Realization d) :=
  restrictField (Set.univ : Set (PDE.Vec d)) ω.a ω.b

theorem envLaw_measurable_shift {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} (hEnv : IsRandomEnvironment a bs)
    (z : Fin d → ℤ) :
    Measurable fun ω => wholeDatum ((realize a bs ω).shift z) := by
  have hp : Measurable (fun q : Ω × PDE.Vec d => (q.1, q.2 + latticePoint z)) :=
    measurable_fst.prodMk (measurable_snd.add measurable_const)
  have henv' : IsRandomEnvironment (fun ω x => a ω (x + latticePoint z))
      (fun m ω x => bs m ω (x + latticePoint z)) :=
    ⟨hEnv.1.comp hp, fun m => (hEnv.2 m).comp hp⟩
  exact Foundations.measurable_restrictField henv' Set.univ

theorem envLaw_measurable_perm {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} (hEnv : IsRandomEnvironment a bs)
    (O : PDE.Mat d) :
    Measurable fun ω => wholeDatum ((realize a bs ω).perm O) := by
  have hmv : Continuous fun x : PDE.Vec d => O *ᵥ x :=
    continuous_const.matrix_mulVec continuous_id
  have hq : Measurable fun q : Ω × PDE.Vec d => (q.1, O *ᵥ q.2) :=
    measurable_fst.prodMk (hmv.measurable.comp measurable_snd)
  have henvR : IsRandomEnvironment (fun ω => ((realize a bs ω).perm O).a)
      (fun m ω => ((realize a bs ω).perm O).b m) := by
    refine ⟨?_, fun m => ?_⟩
    · refine Measurable.of_eval_matrix _ fun i j => ?_
      change Measurable fun q : Ω × PDE.Vec d =>
        ∑ k, (∑ l, Oᵀ i l * a q.1 (O *ᵥ q.2) l k) * O k j
      exact Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun l _ =>
        measurable_const.mul ((hEnv.1.eval_matrix (i := l) (j := k)).comp hq)).mul_const _
    · refine Measurable.of_eval fun i => ?_
      change Measurable fun q : Ω × PDE.Vec d => ∑ l, Oᵀ i l * bs m q.1 (O *ᵥ q.2) l
      exact Finset.measurable_sum _ fun l _ =>
        measurable_const.mul ((measurable_pi_apply l).comp ((hEnv.2 m).comp hq))
  exact Foundations.measurable_restrictField henvR Set.univ

/-- Generic transport of a law along a map `ξ'` with `ξ' ∼ ξ`: functions of the realization
which are a measurable function of the whole-field datum on the realization space have the
same law. -/
private theorem envLaw_identDistrib {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {P : Measure Ω} {Lam : ℝ}
    (hEnv : IsRandomEnvironment a bs)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    {S : Type*} [MeasurableSpace S]
    {Ψ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) → S}
    (hΨ : Measurable Ψ) {T : Realization d → S}
    (hT : ∀ ω : RealSpace d Lam, Ψ (wholeDatum ω.1) = T ω.1)
    {τ : Realization d → Realization d}
    (hτ : ∀ ω, InRealizationSpace Lam ω → InRealizationSpace Lam (τ ω))
    (hξ' : Measurable fun ω => wholeDatum (τ (realize a bs ω)))
    (hlaw : P.map (fun ω => wholeDatum (τ (realize a bs ω))) =
      P.map (fun ω => wholeDatum (realize a bs ω))) :
    IdentDistrib (fun ω => T (τ (realize a bs ω))) (fun ω => T (realize a bs ω)) P P := by
  have hξ : Measurable fun ω => wholeDatum (realize a bs ω) :=
    Foundations.measurable_restrictField hEnv Set.univ
  have h1 : (fun ω => T (τ (realize a bs ω))) =ᵐ[P]
      fun ω => Ψ (wholeDatum (τ (realize a bs ω))) := by
    filter_upwards [hReal] with ω hω
    exact (hT ⟨_, hτ _ hω⟩).symm
  have h0 : (fun ω => T (realize a bs ω)) =ᵐ[P] fun ω => Ψ (wholeDatum (realize a bs ω)) := by
    filter_upwards [hReal] with ω hω
    exact (hT ⟨_, hω⟩).symm
  have hid : IdentDistrib (fun ω => Ψ (wholeDatum (τ (realize a bs ω))))
      (fun ω => Ψ (wholeDatum (realize a bs ω))) P P :=
    (IdentDistrib.mk hξ'.aemeasurable hξ.aemeasurable hlaw).comp hΨ
  exact (IdentDistrib.of_ae_eq ((hΨ.comp hξ').aemeasurable.congr h1.symm) h1).trans
    (hid.trans (IdentDistrib.of_ae_eq (hid.aemeasurable_snd) h0.symm))

/-- Stationarity (A1): a measurable function of the whole-field datum, on the realization
space, has the same law at an integer translate of the realization. -/
theorem identDistrib_shift_of_univ_factor {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {P : Measure Ω} {Lam : ℝ}
    (hEnv : IsRandomEnvironment a bs) (hSt : Stationarity P a bs)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    {S : Type*} [MeasurableSpace S]
    {Ψ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) → S}
    (hΨ : Measurable Ψ) {T : Realization d → S}
    (hT : ∀ ω : RealSpace d Lam, Ψ (restrictField Set.univ ω.1.a ω.1.b) = T ω.1)
    (z : Fin d → ℤ) :
    IdentDistrib (fun ω => T ((realize a bs ω).shift z)) (fun ω => T (realize a bs ω)) P P :=
  envLaw_identDistrib hEnv hReal hΨ hT (τ := Realization.shift z)
    (fun _ h => Cover.inRealizationSpace_shift h z) (envLaw_measurable_shift hEnv z) (hSt z)

/-- Symmetry (A4): the same for a signed permutation of the realization. -/
theorem identDistrib_perm_of_univ_factor {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {P : Measure Ω} {Lam : ℝ}
    (hEnv : IsRandomEnvironment a bs) (hSym : SignedPermutationSymmetry P a bs)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    {S : Type*} [MeasurableSpace S]
    {Ψ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) → S}
    (hΨ : Measurable Ψ) {T : Realization d → S}
    (hT : ∀ ω : RealSpace d Lam, Ψ (restrictField Set.univ ω.1.a ω.1.b) = T ω.1)
    {O : PDE.Mat d} (hO : Homogenization.IsSignedPermutationMatrix O) :
    IdentDistrib (fun ω => T ((realize a bs ω).perm O)) (fun ω => T (realize a bs ω)) P P :=
  envLaw_identDistrib hEnv hReal hΨ hT (τ := Realization.perm O)
    (fun _ h => existsrun_inRealizationSpace_perm h hO) (envLaw_measurable_perm hEnv O)
    (hSym O hO)

end IsotropicDrift.Construction

end
