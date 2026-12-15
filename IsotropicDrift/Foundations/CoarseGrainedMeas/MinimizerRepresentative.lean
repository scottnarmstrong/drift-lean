/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMeas.Minimizer
import IsotropicDrift.Foundations.CoarseGrainedMeas.L2Representative

/-! # The jointly measurable minimizing doubled field -/

public section

open MeasureTheory Matrix Filter Set
open scoped ENNReal

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)}

/-- Section 6. The unique minimizing doubled field has a jointly
measurable representative that agrees with every minimizer, almost everywhere
in space for each coefficient realization. -/
theorem exists_jointlyMeasurable_minimizer (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty) {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → PDE.Vec d → PDE.Mat d} {μ M : Ω → ℝ}
    (ha : Measurable fun z : Ω × PDE.Vec d => a z.1 z.2)
    (h : ∀ ω, EllipticOn U (a ω) (μ ω) (M ω)) (p q : PDE.Vec d) :
    ∃ X : Ω × PDE.Vec d → (Fin d ⊕ Fin d → ℝ), Measurable X ∧
      ∀ ω (φ : PDE.H10Function U) (g : PDE.Vec d → PDE.Vec d),
        IsSolenoidalZero U g →
        IsLeast (cgEnergies U (a ω) p q)
          (⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p + φ.grad x) (q + g x) ⬝ᵥ
            (blockMatrix (a ω x) *ᵥ Sum.elim (p + φ.grad x) (q + g x)))) →
        ∀ᵐ x ∂volume.restrict U, X (ω, x) = Sum.elim (p + φ.grad x) (q + g x) := by
  classical
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  obtain ⟨s, hs, huniq⟩ := exists_measurable_trialMinimizer hU hUb hne ha h (Sum.elim p q)
  choose f hf hrep using fun i => exists_jointlyMeasurable_scalarL2 (hs i)
  refine ⟨fun z i => Sum.elim p q i + f i z,
    Measurable.of_eval fun i => (hf i).const_add _, fun ω φ g hg hmin => ?_⟩
  let t : DoubledL2 U := WithLp.toLp 2 (Sum.elim
    (fun i => (φ.gradMemL2 i).toLp _) (fun i => (hg.1 i).toLp _))
  have ht : t ∈ correctionSpace hU :=
    mem_correctionSpace.2 ⟨toLp_mem_potentialL2 hU φ, toLp_mem_solenoidalL2 hg⟩
  have hV := admissible_ae_eq' p q t φ g
    (fun i => (φ.gradMemL2 i).coeFn_toLp) (fun i => (hg.1 i).coeFn_toLp)
  have hEt := setAverage_energy' (h ω) _ _ hV
  change _ = trialEnergy (h ω) (Sum.elim p q) t at hEt
  have hEs : trialEnergy (h ω) (Sum.elim p q) (s ω).val ∈ cgEnergies U (a ω) p q := by
    rw [← trialEnergy_range hU (h ω)]
    exact ⟨(s ω).val, (s ω).property, rfl⟩
  have hts : (⟨t, ht⟩ : correctionSpace hU) = s ω := huniq ω ⟨t, ht⟩ (by rw [← hEt]; exact hmin.2 hEs)
  have et : t = (s ω).val := congrArg Subtype.val hts
  have e (i : Fin d ⊕ Fin d) : ∀ᵐ x ∂volume.restrict U,
      Sum.elim p q i + f i (ω, x) = Sum.elim (p + φ.grad x) (q + g x) i := by
    have hadd : ((constDoubled (U := U) (Sum.elim p q) + t) i : PDE.Vec d → ℝ)
        =ᵐ[volume.restrict U] fun x => (constDoubled (U := U) (Sum.elim p q) i : PDE.Vec d → ℝ) x +
          (t i : PDE.Vec d → ℝ) x := Lp.coeFn_add _ _
    filter_upwards [hrep i ω, coeFn_constDoubled (U := U) (Sum.elim p q) i, hadd, hV i]
      with x hf hc ha hv
    rw [hf, ← et, ← hc, ← ha, ← hv]
  filter_upwards [ae_all_iff.2 e] with x hx
  exact funext hx

end IsotropicDrift.Foundations
