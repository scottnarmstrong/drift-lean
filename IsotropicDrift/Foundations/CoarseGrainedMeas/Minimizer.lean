/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Measurability
import IsotropicDrift.Foundations.CoarseGrained.Minimization
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Borel dependence of the minimizer in the doubled L² space -/

public section

open MeasureTheory Matrix Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}

private theorem isClosed_correctionSpace (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    IsClosed (correctionSpace hU : Set (DoubledL2 U)) := by
  suffices IsClosed ({t : DoubledL2 U | (fun i => t (Sum.inl i)) ∈ potentialL2 hU} ∩
    {t : DoubledL2 U | (fun i => t (Sum.inr i)) ∈ solenoidalL2 U}) by
    convert this using 1
    ext t
    exact mem_correctionSpace
  refine IsClosed.inter ((isClosed_potentialL2 hU hUb).preimage ?_)
    ((isClosed_solenoidalL2 U).preimage ?_)
  · exact continuous_pi fun i => (PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin d ⊕ Fin d => ScalarL2 U) (Sum.inl i)).continuous
  · exact continuous_pi fun i => (PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin d ⊕ Fin d => ScalarL2 U) (Sum.inr i)).continuous

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
noncomputable section

local instance : MeasurableSpace (ScalarL2 U) := borel _
local instance : BorelSpace (ScalarL2 U) := ⟨rfl⟩

variable [IsFiniteMeasure (volume.restrict U)]

private theorem trialEnergy_gap (hU : IsOpen U) (h : EllipticOn U c μ M)
    (P : Fin d ⊕ Fin d → ℝ) (s t : correctionSpace hU)
    (hs : ∀ v ∈ correctionSpace hU, h.form (constDoubled P + s.val) v = 0) :
    trialEnergy h P t - trialEnergy h P s =
      (1 / 2 : ℝ) * (volume.real U)⁻¹ * h.form (t.val - s.val) (t.val - s.val) := by
  let X := constDoubled (U := U) P + s.val
  let v := t.val - s.val
  have he : constDoubled P + t.val = X + v := by dsimp [X, v]; abel
  have hz : h.form X v = 0 := hs _ (Submodule.sub_mem _ t.property s.property)
  have hz' : h.form v X = 0 := (h.form_comm _ _).trans hz
  unfold trialEnergy
  rw [he]
  change 1 / 2 * ((volume.real U)⁻¹ * h.form (X + v) (X + v)) -
    1 / 2 * ((volume.real U)⁻¹ * h.form X X) = _
  simp only [map_add, _root_.add_apply, hz, hz']
  ring

/-- Section 6. The unique minimizing correction is Borel in a jointly
measurable coefficient parameter, as a map into the doubled L² space. -/
theorem exists_measurable_trialMinimizer (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty) {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → PDE.Vec d → PDE.Mat d} {μ' M' : Ω → ℝ}
    (ha : Measurable fun z : Ω × PDE.Vec d => a z.1 z.2)
    (h : ∀ ω, EllipticOn U (a ω) (μ' ω) (M' ω)) (P : Fin d ⊕ Fin d → ℝ) :
    ∃ s : Ω → correctionSpace hU, (∀ i, @Measurable Ω (ScalarL2 U) _ (borel _) (fun ω => (s ω).val i)) ∧
      ∀ ω, ∀ t : correctionSpace hU,
        trialEnergy (h ω) P t.val ≤ trialEnergy (h ω) P (s ω).val → t = s ω := by
  classical
  have hv : 0 < volume.real U :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne
  have hsol (ω : Ω) : ∃ s : correctionSpace hU, ∀ v ∈ correctionSpace hU,
      (h ω).form (constDoubled P + s.val) v = 0 := by
    obtain ⟨s, hm, hs⟩ := exists_mem_forall_form_add_eq_zero (h ω).form (h ω).coercivity_pos
      (h ω).form_coercive (correctionSpace hU) (isClosed_correctionSpace hU hUb) (constDoubled P)
    exact ⟨⟨s, hm⟩, hs⟩
  choose s hs using hsol
  let κ (ω : Ω) : ℝ := (1 / 2) * (volume.real U)⁻¹ *
    (μ' ω / (1 + 2 * (d : ℝ) ^ 2 * (M' ω) ^ 2))
  have hκ (ω : Ω) : 0 < κ ω :=
    mul_pos (mul_pos (by norm_num) (inv_pos.mpr hv)) (h ω).coercivity_pos
  have hgap (ω : Ω) (t : correctionSpace hU) :
      κ ω * dist t (s ω) ^ 2 ≤ trialEnergy (h ω) P t.val - trialEnergy (h ω) P (s ω).val := by
    rw [trialEnergy_gap hU (h ω) P (s ω) t (hs ω)]
    have hm := (h ω).form_coercive (t.val - (s ω).val)
    have hk : 0 ≤ (1 / 2 : ℝ) * (volume.real U)⁻¹ := by positivity
    simpa only [κ, ← Subtype.dist_eq, ← dist_eq_norm, mul_assoc] using mul_le_mul_of_nonneg_left hm hk
  have hmin (ω : Ω) (t : correctionSpace hU) :
      trialEnergy (h ω) P (s ω).val ≤ trialEnergy (h ω) P t.val :=
    sub_nonneg.mp ((mul_nonneg (hκ ω).le (sq_nonneg _)).trans (hgap ω t))
  refine ⟨s, ?_, fun ω t ht => ?_⟩
  · intro i
    let e := TopologicalSpace.denseSeq (correctionSpace hU)
    have he := TopologicalSpace.denseRange_denseSeq (correctionSpace hU)
    let E (k : ℕ) (ω : Ω) := trialEnergy (h ω) P (e k).val
    have hE (k : ℕ) : Measurable (E k) := measurable_trialEnergy ha h P (e k).val
    have hinf (ω : Ω) : (⨅ k, E k ω) = trialEnergy (h ω) P (s ω).val := by
      have hc := continuous_trialEnergy hU (h ω) P
      have hbd : BddBelow (range fun k => E k ω) := ⟨_, by rintro _ ⟨k,rfl⟩; exact hmin ω (e k)⟩
      apply le_antisymm _ (le_ciInf fun k => hmin ω (e k))
      have hclosed : IsClosed {t : correctionSpace hU | (⨅ k, E k ω) ≤
          trialEnergy (h ω) P t.val} := isClosed_le continuous_const hc
      have hsub : range e ⊆ {t : correctionSpace hU | (⨅ k, E k ω) ≤
          trialEnergy (h ω) P t.val} := by rintro _ ⟨k,rfl⟩; exact ciInf_le hbd k
      exact closure_minimal hsub hclosed (he (s ω))
    have hm : Measurable fun ω => trialEnergy (h ω) P (s ω).val := by
      simp_rw [← hinf]
      exact Measurable.iInf hE
    let ε (n : ℕ) : ℝ := 1 / (n + 1)
    have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
    have hex (n : ℕ) (ω : Ω) :
        ∃ k, E k ω < trialEnergy (h ω) P (s ω).val + ε n := by
      by_contra! hn
      have he' := le_ciInf hn
      rw [hinf] at he'
      linarith only [he', hε n]
    let t (n : ℕ) (ω : Ω) := e (Nat.find (hex n ω))
    have ht (n : ℕ) : Measurable (fun ω => (t n ω).val i) :=
      Measurable.find (f := fun k _ => (e k).val i) (fun _ => measurable_const) (fun k => measurableSet_lt (hE k)
        (hm.add_const _)) (hex n)
    apply measurable_of_tendsto_metrizable ht
    apply tendsto_pi_nhds.mpr
    intro ω
    apply (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ScalarL2 U) i).continuous.comp
      continuous_subtype_val).tendsto (s ω)).comp
    refine Metric.tendsto_atTop.mpr fun r hr => ?_
    have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hεlim.eventually_lt_const (mul_pos (hκ ω) (sq_pos_of_pos hr)))
    refine ⟨N, fun n hn => ?_⟩
    have ht' := Nat.find_spec (hex n ω)
    change trialEnergy (h ω) P (t n ω).val < _ at ht'
    by_contra! hnr
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hnr 2) (hκ ω).le
    linarith only [hc, hgap ω (t n ω), ht', hN n hn]
  · apply dist_eq_zero.mp
    have hh := (hgap ω t).trans (sub_nonpos.mpr ht)
    by_contra hn
    exact (not_lt_of_ge hh) (mul_pos (hκ ω) (sq_pos_of_ne_zero hn))

omit [IsFiniteMeasure (volume.restrict U)] in
/-- Section 6. Two minimizing doubled fields agree almost everywhere
on every nonempty bounded open domain. -/
theorem minimizer_unique_ae_of_bounded_open {U : Set (PDE.Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty)
    {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ} (h : EllipticOn U c μ M) (p q : PDE.Vec d)
    (φ φ' : PDE.H10Function U) {g g' : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U g) (hg' : IsSolenoidalZero U g')
    (hmin : ∀ e ∈ cgEnergies U c p q,
      (⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) ≤ e)
    (hmin' : ∀ e ∈ cgEnergies U c p q,
      (⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ'.toH1Function.grad x) (q + g' x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ'.toH1Function.grad x) (q + g' x)))) ≤ e) :
    (∀ᵐ x ∂volume.restrict U, φ.toH1Function.grad x = φ'.toH1Function.grad x) ∧
      ∀ᵐ x ∂volume.restrict U, g x = g' x := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hv : 0 < volume.real U :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne
  let P := Sum.elim p q
  obtain ⟨s, hs, horth⟩ := exists_mem_forall_form_add_eq_zero h.form h.coercivity_pos
    h.form_coercive (correctionSpace hU) (isClosed_correctionSpace hU hUb) (constDoubled P)
  have he : trialEnergy h P s ∈ cgEnergies U c p q := by
    rw [← trialEnergy_range hU h]
    exact ⟨s, hs, rfl⟩
  have hrep (ψ : PDE.H10Function U) (j : PDE.Vec d → PDE.Vec d)
      (hj : IsSolenoidalZero U j)
      (hψ : ∀ e ∈ cgEnergies U c p q,
        (⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p + ψ.grad x) (q + j x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + ψ.grad x) (q + j x)))) ≤ e) :
      (∀ i, (s (Sum.inl i) : PDE.Vec d → ℝ) =ᵐ[volume.restrict U] fun x => ψ.grad x i) ∧
      (∀ i, (s (Sum.inr i) : PDE.Vec d → ℝ) =ᵐ[volume.restrict U] fun x => j x i) := by
    let t : DoubledL2 U := WithLp.toLp 2 (Sum.elim
      (fun i => (ψ.gradMemL2 i).toLp _) (fun i => (hj.1 i).toLp _))
    have ht : t ∈ correctionSpace hU :=
      mem_correctionSpace.2 ⟨toLp_mem_potentialL2 hU ψ, toLp_mem_solenoidalL2 hj⟩
    have h₁ (i : Fin d) : (t (Sum.inl i) : PDE.Vec d → ℝ) =ᵐ[volume.restrict U] fun x => ψ.grad x i :=
      (ψ.gradMemL2 i).coeFn_toLp
    have h₂ (i : Fin d) : (t (Sum.inr i) : PDE.Vec d → ℝ) =ᵐ[volume.restrict U] fun x => j x i :=
      (hj.1 i).coeFn_toLp
    have hmin' : trialEnergy h P t ≤ trialEnergy h P s := by
      have hE := setAverage_energy' h _ _ (admissible_ae_eq' p q t ψ j h₁ h₂)
      change _ = trialEnergy h P t at hE
      rw [← hE]
      exact hψ _ he
    have hgap := trialEnergy_gap hU h P ⟨s, hs⟩ ⟨t, ht⟩ horth
    have hk : 0 < (1 / 2 : ℝ) * (volume.real U)⁻¹ := mul_pos (by norm_num) (inv_pos.mpr hv)
    have hnonpos : h.form (t - s) (t - s) ≤ 0 :=
      nonpos_of_mul_nonpos_right (hgap ▸ sub_nonpos.mpr hmin') hk
    have hts : t = s := by
      by_contra hn
      exact (not_lt_of_ge ((h.form_coercive (t - s)).trans hnonpos))
        (mul_pos h.coercivity_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))))
    rw [hts] at h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨h₁, h₂⟩ := hrep φ g hg hmin
  obtain ⟨h₁', h₂'⟩ := hrep φ' g' hg' hmin'
  constructor
  · filter_upwards [ae_all_iff.2 fun i => (h₁ i).symm.trans (h₁' i)] with x hx
    exact funext hx
  · filter_upwards [ae_all_iff.2 fun i => (h₂ i).symm.trans (h₂' i)] with x hx
    exact funext hx

end

end IsotropicDrift.Foundations
