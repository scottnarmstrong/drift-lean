/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.ExistsUnique
public import IsotropicDrift.Foundations.CoarseGrainedMore.BlockMeasurable
import IsotropicDrift.Foundations.MeasTools.DenseFamily
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Measurability of the entries of `A(U; c)` in the coefficient field

The paper, Lemma `l.cg`(c) (Section 6) and Section 10: for a
jointly measurable random coefficient field `c`, `P · A(U; c) P` is the infimum of the
energies of a countable dense set of trial fields, each measurable in `c`; the entries of
`A(U; c)` follow by polarization.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)}

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

/-- The corrections `∇H¹₀(U) × L²_sol,0(U)` (copy of the private object of `ExistsUnique`). -/
noncomputable def correctionSpace (hU : IsOpen U) : Submodule ℝ (DoubledL2 U) :=
  (potentialL2 hU).comap (LinearMap.pi fun i =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ScalarL2 U) (Sum.inl i)).toLinearMap) ⊓
    (solenoidalL2 U).comap (LinearMap.pi fun i =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ScalarL2 U) (Sum.inr i)).toLinearMap)

theorem mem_correctionSpace {hU : IsOpen U} {X : DoubledL2 U} :
    X ∈ correctionSpace hU ↔
      (fun i => X (Sum.inl i)) ∈ potentialL2 hU ∧
        (fun i => X (Sum.inr i)) ∈ solenoidalL2 U :=
  Iff.rfl

variable [IsFiniteMeasure (volume.restrict U)]

/-- The constant doubled field with value `P`. -/
noncomputable def constDoubled (P : Fin d ⊕ Fin d → ℝ) : DoubledL2 U :=
  WithLp.toLp 2 fun α => (memLp_const (P α)).toLp (fun _ : PDE.Vec d => P α)

theorem coeFn_constDoubled (P : Fin d ⊕ Fin d → ℝ) (α : Fin d ⊕ Fin d) :
    ((constDoubled (U := U) P) α : PDE.Vec d → ℝ) =ᵐ[volume.restrict U] fun _ => P α :=
  (memLp_const (P α)).coeFn_toLp

theorem admissible_ae_eq' (p q : PDE.Vec d) (v : DoubledL2 U)
    (φ : PDE.H10Function U) (g : PDE.Vec d → PDE.Vec d)
    (hφ : ∀ i, (v (Sum.inl i) : PDE.Vec d → ℝ) =ᵐ[volume.restrict U]
      fun x => φ.toH1Function.grad x i)
    (hg : ∀ i, (v (Sum.inr i) : PDE.Vec d → ℝ) =ᵐ[volume.restrict U] fun x => g x i)
    (α : Fin d ⊕ Fin d) :
    (fun x => Sum.elim (p + φ.toH1Function.grad x) (q + g x) α)
      =ᵐ[volume.restrict U] ((constDoubled (U := U) (Sum.elim p q) + v) α : PDE.Vec d → ℝ) := by
  have hadd : ((constDoubled (U := U) (Sum.elim p q) + v) α : PDE.Vec d → ℝ) =ᵐ[volume.restrict U]
      fun x => (constDoubled (U := U) (Sum.elim p q) α : PDE.Vec d → ℝ) x +
        (v α : PDE.Vec d → ℝ) x :=
    Lp.coeFn_add _ _
  have hc := coeFn_constDoubled (U := U) (Sum.elim p q) α
  cases α with
  | inl i =>
    filter_upwards [hadd, hc, hφ i] with x e1 e2 e3
    rw [e1, e2, e3]
    rfl
  | inr i =>
    filter_upwards [hadd, hc, hg i] with x e1 e2 e3
    rw [e1, e2, e3]
    rfl

variable {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}

omit [IsFiniteMeasure (volume.restrict U)] in
theorem setAverage_energy' (h : EllipticOn U c μ M) (Y : DoubledL2 U)
    (V : PDE.Vec d → Fin d ⊕ Fin d → ℝ)
    (hV : ∀ α, (fun x => V x α) =ᵐ[volume.restrict U] (Y α : PDE.Vec d → ℝ)) :
    (⨍ x in U, (1 / 2 : ℝ) * (V x ⬝ᵥ (blockMatrix (c x) *ᵥ V x))) =
      (1 / 2 : ℝ) * ((volume.real U)⁻¹ * h.form Y Y) := by
  rw [setAverage_eq, integral_const_mul, h.form_apply hV hV, smul_eq_mul]
  ring

/-- The energy of the trial field `P + t`. -/
@[expose] noncomputable def trialEnergy (h : EllipticOn U c μ M) (P : Fin d ⊕ Fin d → ℝ)
    (t : DoubledL2 U) : ℝ :=
  (1 / 2 : ℝ) * ((volume.real U)⁻¹ *
    h.form (constDoubled P + t) (constDoubled P + t))

/-- The energies of the trial fields in `P + corrections` are the energies of admissible
fields. -/
theorem trialEnergy_range (hU : IsOpen U) (h : EllipticOn U c μ M) (p q : PDE.Vec d) :
    {e | ∃ t ∈ correctionSpace hU, e = trialEnergy h (Sum.elim p q) t} =
      cgEnergies U c p q := by
  ext e
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hpot, hsol⟩ := mem_correctionSpace.1 ht
    obtain ⟨φ, hφ⟩ := hpot
    refine ⟨φ, fun x i => (t (Sum.inr i) : PDE.Vec d → ℝ) x, isSolenoidalZero_of_mem hsol, ?_⟩
    have hV := admissible_ae_eq' p q t φ (fun x i => (t (Sum.inr i) : PDE.Vec d → ℝ) x) hφ
      (fun i => Filter.EventuallyEq.rfl)
    exact (setAverage_energy' h _ _ hV).symm
  · rintro ⟨φ, g, hg, rfl⟩
    set v : DoubledL2 U := WithLp.toLp 2 (Sum.elim
      (fun i => (φ.toH1Function.gradMemL2 i).toLp _) (fun i => (hg.1 i).toLp _)) with hv
    have hvW : v ∈ correctionSpace hU :=
      mem_correctionSpace.2 ⟨toLp_mem_potentialL2 hU φ, toLp_mem_solenoidalL2 hg⟩
    have hV := admissible_ae_eq' p q v φ g
      (fun i => (φ.toH1Function.gradMemL2 i).coeFn_toLp) (fun i => (hg.1 i).coeFn_toLp)
    exact ⟨v, hvW, (setAverage_energy' h _ _ hV)⟩

/-- `½ P · A P` is the infimum of the trial energies. -/
theorem iInf_trialEnergy (hU : IsOpen U) (h : EllipticOn U c μ M)
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained U c A)
    (P : Fin d ⊕ Fin d → ℝ) :
    ⨅ t : correctionSpace hU, trialEnergy h P t = (1 / 2 : ℝ) * (P ⬝ᵥ (A *ᵥ P)) := by
  have hr := trialEnergy_range hU h (P ∘ Sum.inl) (P ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at hr
  have hS : Set.range (fun t : correctionSpace hU => trialEnergy h P t) =
      cgEnergies U c (P ∘ Sum.inl) (P ∘ Sum.inr) := by
    rw [← hr]
    ext e
    simp [eq_comm]
  have hL := hA.2 (P ∘ Sum.inl) (P ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at hL
  change sInf (Set.range (fun t : correctionSpace hU => trialEnergy h P t)) = _
  rw [hS]
  exact hL.csInf_eq

theorem continuous_trialEnergy (hU : IsOpen U) (h : EllipticOn U c μ M)
    (P : Fin d ⊕ Fin d → ℝ) :
    Continuous fun t : correctionSpace hU => trialEnergy h P t := by
  have hk : Continuous fun t : correctionSpace hU => constDoubled (U := U) P + (t : DoubledL2 U) :=
    continuous_const.add continuous_subtype_val
  unfold trialEnergy
  exact continuous_const.mul (continuous_const.mul ((h.form.continuous.comp hk).clm_apply hk))

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {c' : Ω → PDE.Vec d → PDE.Mat d} {μ' M' : Ω → ℝ}

theorem measurable_trialEnergy (hc : Measurable fun z : Ω × PDE.Vec d => c' z.1 z.2)
    (h : ∀ ω, EllipticOn U (c' ω) (μ' ω) (M' ω)) (P : Fin d ⊕ Fin d → ℝ) (t : DoubledL2 U) :
    Measurable fun ω => trialEnergy (h ω) P t := by
  set X : DoubledL2 U := constDoubled P + t with hX
  have hB : Measurable fun z : Ω × PDE.Vec d => blockMatrix (c' z.1 z.2) :=
    measurable_blockMatrix.comp hc
  have hW : ∀ α, Measurable fun z : Ω × PDE.Vec d => (X α : PDE.Vec d → ℝ) z.2 := fun α =>
    (Lp.stronglyMeasurable (X α)).measurable.comp measurable_snd
  have hΦ : Measurable fun z : Ω × PDE.Vec d =>
      (fun α => (X α : PDE.Vec d → ℝ) z.2) ⬝ᵥ
        (blockMatrix (c' z.1 z.2) *ᵥ fun α => (X α : PDE.Vec d → ℝ) z.2) := by
    simp only [dotProduct, mulVec]
    exact Finset.measurable_sum _ fun α _ => (hW α).mul
      (Finset.measurable_sum _ fun β _ => (hB.eval_matrix (i := α) (j := β)).mul (hW β))
  have e : ∀ ω, trialEnergy (h ω) P t = (1 / 2 : ℝ) * ((volume.real U)⁻¹ *
      ∫ x in U, (fun α => (X α : PDE.Vec d → ℝ) x) ⬝ᵥ
        (blockMatrix (c' ω x) *ᵥ fun α => (X α : PDE.Vec d → ℝ) x)) := by
    intro ω
    unfold trialEnergy
    rw [(h ω).form_apply (X := X) (Y := X) (Z := fun x α => (X α : PDE.Vec d → ℝ) x)
      (W := fun x α => (X α : PDE.Vec d → ℝ) x) (fun α => Filter.EventuallyEq.rfl)
      (fun α => Filter.EventuallyEq.rfl)]
  simp only [e]
  exact ((hΦ.stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)).measurable.const_mul
    _).const_mul _

omit [IsFiniteMeasure (volume.restrict U)] in
/-- **Measurability of `A(U; c)`** (`l.cg`(c)): for a jointly measurable random coefficient field,
the entries of the coarse-grained matrices are random variables. -/
theorem measurable_coarseGrained (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : Measurable fun z : Ω × PDE.Vec d => c' z.1 z.2)
    (hell : ∀ ω, ∃ μ M : ℝ, EllipticOn U (c' ω) μ M)
    {A : Ω → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hA : ∀ ω, IsCoarseGrained U (c' ω) (A ω)) : Measurable A := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  choose μ' M' hh using hell
  refine measurable_matrix_of_quadraticForm (fun ω => (hA ω).1) fun P => ?_
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (correctionSpace hU)
  have hm := measurable_iInf_countable_of_continuous hDd hDc
    (fun ω t => trialEnergy (hh ω) P t) (fun t _ => measurable_trialEnergy hc hh P t)
    (fun ω => continuous_trialEnergy hU (hh ω) P)
  have e : (fun ω => P ⬝ᵥ (A ω *ᵥ P)) = fun ω => 2 * ⨅ t : correctionSpace hU, trialEnergy (hh ω) P t := by
    funext ω
    rw [iInf_trialEnergy hU (hh ω) (hA ω) P]
    ring
  rw [e]
  exact hm.const_mul 2

end Random

end IsotropicDrift.Foundations
