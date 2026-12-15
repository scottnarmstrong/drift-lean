/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Weak
public import IsotropicDrift.Foundations.MeasFields.Vector
public import IsotropicDrift.Foundations.Blackwell.Coordinates
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.State

/-!
# The updated pair as measurable random fields (Section 11, Section 13)

If the updated pair `F = run.upd n` is a local field pair at level `m ≤ M` (`p.update`(a)) with
representative fields at every realization, then `ρ'`, the entries of `h'` and their weak gradients
are measurable random fields of any parameter `ω ↦ g ω ∈ RealSpace` measurable for `F_M(ℝ^d)`.
(The same statements as `UpdateMeasurable.StateFields` for a state rule, with the same proofs.)
-/

public section

open MeasureTheory Set PDE IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.RecordsBorelInstall

variable {d : ℕ} {Lam R : ℝ} {m M : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

private theorem recInst_measurable_integral_pair {F : Realization d → FieldPair d}
    (hF : IsLocalFieldPair Lam m R F) (hmM : m ≤ M) {E : Set (PDE.Vec d)}
    (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) (o : Option (Fin d × Fin d)) :
    Measurable[realSigmaOn Lam M univ]
      (fun ω : RealSpace d Lam => ∫ x in E, (F ω.1).values x o) := by
  obtain ⟨r, hr⟩ := hEb.subset_ball (0 : PDE.Vec d)
  have h := hF (Metric.ball (0 : PDE.Vec d) r) Metric.isOpen_ball Metric.isBounded_ball
  have h' : Measurable[realSigmaOn Lam M univ]
      (fun ω : RealSpace d Lam =>
        localIntegrals (Metric.ball (0 : PDE.Vec d) r) (F ω.1).values) :=
    h.mono (realSigmaOn_le_realSigmaOn hmM (subset_univ _)) le_rfl
  exact (measurable_pi_apply o).comp
    ((measurable_pi_apply (⟨E, hE, hEb, hr⟩ : BoundedBorel (Metric.ball (0 : PDE.Vec d) r))).comp h')

/-- `ρ'` is a measurable random field. -/
theorem recInst_measField_upd_rho {F : Realization d → FieldPair d}
    (hF : IsLocalFieldPair Lam m R F) (hmM : m ≤ M)
    (hrep : ∀ ω : RealSpace d Lam, (F ω.1).IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) :
    MeasField (fun ω x => (F (g ω).1).rho x) :=
  ⟨fun ω => ((hrep (g ω)).1).locallyIntegrable,
    fun _ hE hEb => (recInst_measurable_integral_pair hF hmM hE hEb none).comp hg⟩

/-- The entries of `h'` are measurable random fields. -/
theorem recInst_measField_upd_h {F : Realization d → FieldPair d}
    (hF : IsLocalFieldPair Lam m R F) (hmM : m ≤ M)
    (hrep : ∀ ω : RealSpace d Lam, (F ω.1).IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) (i j : Fin d) :
    MeasField (fun ω x => (F (g ω).1).h x i j) :=
  ⟨fun ω => (((hrep (g ω)).2.1).matrix_elem i j).locallyIntegrable,
    fun _ hE hEb => (recInst_measurable_integral_pair hF hmM hE hEb (some (i, j))).comp hg⟩

private theorem recInst_locallyIntegrable_of_memLp {f : PDE.Vec d → ℝ} (hd : 0 < d)
    (hf : ∀ K : Set (PDE.Vec d), Bornology.IsBounded K →
      MemLp f (2 * d : ℕ) (volume.restrict K)) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    have : (1 : ℕ) ≤ 2 * d := by omega
    exact_mod_cast this
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (memLp_one_iff_integrable.1 ((hf K hK.isBounded).mono_exponent hp))

/-- The weak gradient `∇ρ'` is a measurable random vector field. -/
theorem recInst_measVecField_upd_drho {F : Realization d → FieldPair d}
    (hF : IsLocalFieldPair Lam m R F) (hmM : m ≤ M)
    (hrep : ∀ ω : RealSpace d Lam, (F ω.1).IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) (hd : 0 < d) :
    MeasVecField (fun ω x => (F (g ω).1).drho x) :=
  (recInst_measField_upd_rho hF hmM hrep hg).weakGradient
    (fun ω i => recInst_locallyIntegrable_of_memLp hd fun K hK =>
      ((hrep (g ω)).2.2.2.2 K hK).1 i)
    fun ω => (hrep (g ω)).2.2.1

/-- The weak gradients `∇h_{ij}` are measurable random vector fields. -/
theorem recInst_measVecField_upd_dh {F : Realization d → FieldPair d}
    (hF : IsLocalFieldPair Lam m R F) (hmM : m ≤ M)
    (hrep : ∀ ω : RealSpace d Lam, (F ω.1).IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) (hd : 0 < d)
    (i j : Fin d) : MeasVecField (fun ω x => (F (g ω).1).dh i j x) :=
  (recInst_measField_upd_h hF hmM hrep hg i j).weakGradient
    (fun ω k => recInst_locallyIntegrable_of_memLp hd fun K hK =>
      ((hrep (g ω)).2.2.2.2 K hK).2 i j k)
    fun ω => (hrep (g ω)).2.2.2.1 i j

end IsotropicDrift.Proofs.RecordsBorelInstall

end
