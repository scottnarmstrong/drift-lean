/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Weak
public import IsotropicDrift.Foundations.MeasFields.Vector
public import IsotropicDrift.Foundations.Blackwell.Coordinates
public import IsotropicDrift.Construction.Locality

/-!
# The fields of a local state are measurable random fields (Section 11)

If a state rule `st` is local at level `m` (`IsLocalState`, clause (H1)) with representative
fields at every realization, then `ρ_n`, `h_n` and their weak gradients are measurable random
fields of any parameter `ω ↦ g ω ∈ RealSpace` which is measurable for `F_M(ℝ^d)`, `m ≤ M`.
The local integrals of the pair `(ρ_n, h_n)` over bounded open sets are the only input; the
integrals over bounded Borel sets are measurable because every bounded Borel set lies in a
ball.
-/

public section

open MeasureTheory Set PDE IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasurable

variable {d : ℕ} {Lam R : ℝ} {m M : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The local integrals over `E ⊆ U` of the entry `o` of the pair are measurable for `F_M(ℝ^d)`
if the state rule is local. -/
private theorem measurable_integral_values {st : Realization d → State d}
    (hst : IsLocalState Lam m R st) (hmM : m ≤ M) {E : Set (PDE.Vec d)} (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (o : Option (Fin d × Fin d)) :
    Measurable[realSigmaOn Lam M univ]
      (fun ω : RealSpace d Lam => ∫ x in E, (st ω.1).fields.values x o) := by
  obtain ⟨r, hr⟩ := hEb.subset_ball (0 : PDE.Vec d)
  have hU : IsOpen (Metric.ball (0 : PDE.Vec d) r) := Metric.isOpen_ball
  have h := (hst _ hU Metric.isBounded_ball).1
  have h' : Measurable[realSigmaOn Lam M univ]
      (fun ω : RealSpace d Lam =>
        localIntegrals (Metric.ball (0 : PDE.Vec d) r) (st ω.1).fields.values) :=
    h.mono (realSigmaOn_le_realSigmaOn hmM (subset_univ _)) le_rfl
  have hev := (measurable_pi_apply o).comp
    ((measurable_pi_apply (⟨E, hE, hEb, hr⟩ : BoundedBorel (Metric.ball (0 : PDE.Vec d) r))).comp h')
  exact hev

/-- `ρ_n` is a measurable random field. -/
theorem measField_state_rho {st : Realization d → State d} (hst : IsLocalState Lam m R st)
    (hmM : m ≤ M) (hrep : ∀ ω : RealSpace d Lam, (st ω.1).fields.IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) :
    MeasField (fun ω x => (st (g ω).1).fields.rho x) :=
  ⟨fun ω => ((hrep (g ω)).1).locallyIntegrable,
    fun _ hE hEb => (measurable_integral_values hst hmM hE hEb none).comp hg⟩

/-- The entries of `h_n` are measurable random fields. -/
theorem measField_state_h {st : Realization d → State d} (hst : IsLocalState Lam m R st)
    (hmM : m ≤ M) (hrep : ∀ ω : RealSpace d Lam, (st ω.1).fields.IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) (i j : Fin d) :
    MeasField (fun ω x => (st (g ω).1).fields.h x i j) :=
  ⟨fun ω => (((hrep (g ω)).2.1).matrix_elem i j).locallyIntegrable,
    fun _ hE hEb => (measurable_integral_values hst hmM hE hEb (some (i, j))).comp hg⟩

/-- `h_n` is a measurable random matrix field. -/
theorem measMatField_state_h {st : Realization d → State d} (hst : IsLocalState Lam m R st)
    (hmM : m ≤ M) (hrep : ∀ ω : RealSpace d Lam, (st ω.1).fields.IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) :
    MeasMatField (fun ω x => (st (g ω).1).fields.h x) :=
  fun i j => measField_state_h hst hmM hrep hg i j

/-- A function with `L^{2d}` components on bounded sets is locally integrable. -/
private theorem locallyIntegrable_of_memLp_bounded {f : PDE.Vec d → ℝ} (hd : 0 < d)
    (hf : ∀ K : Set (PDE.Vec d), Bornology.IsBounded K →
      MemLp f (2 * d : ℕ) (volume.restrict K)) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    have : (1 : ℕ) ≤ 2 * d := by omega
    exact_mod_cast this
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact memLp_one_iff_integrable.1 ((hf K hK.isBounded).mono_exponent hp)

/-- The weak gradient `∇ρ_n` is a measurable random vector field. -/
theorem measVecField_state_drho {st : Realization d → State d} (hst : IsLocalState Lam m R st)
    (hmM : m ≤ M) (hrep : ∀ ω : RealSpace d Lam, (st ω.1).fields.IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) (hd : 0 < d) :
    MeasVecField (fun ω x => (st (g ω).1).fields.drho x) :=
  (measField_state_rho hst hmM hrep hg).weakGradient
    (fun ω i => locallyIntegrable_of_memLp_bounded hd fun K hK => ((hrep (g ω)).2.2.2.2 K hK).1 i)
    fun ω => (hrep (g ω)).2.2.1

/-- The weak gradients `∇h_{ij}` are measurable random vector fields. -/
theorem measVecField_state_dh {st : Realization d → State d} (hst : IsLocalState Lam m R st)
    (hmM : m ≤ M) (hrep : ∀ ω : RealSpace d Lam, (st ω.1).fields.IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) (hd : 0 < d)
    (i j : Fin d) : MeasVecField (fun ω x => (st (g ω).1).fields.dh i j x) :=
  (measField_state_h hst hmM hrep hg i j).weakGradient
    (fun ω k => locallyIntegrable_of_memLp_bounded hd fun K hK =>
      ((hrep (g ω)).2.2.2.2 K hK).2 i j k)
    fun ω => (hrep (g ω)).2.2.2.1 i j

end IsotropicDrift.Proofs.UpdateMeasurable

end
