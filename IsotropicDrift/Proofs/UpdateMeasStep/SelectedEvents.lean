/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Proofs.UpdateMeasStep.RandomEvents
public import IsotropicDrift.Foundations.MeasFields.Field
import IsotropicDrift.Foundations.MeasFields.Integrals

/-!
# The selected and passing events of the holes are measurable (Section 11)

For a random hole `D ω` (open carrier with measurable graph, measurable root radius, membership in
`𝒟_n` a measurable event: the form in which the listing of the holes is proved), a random open
mask `Pm ω` with measurable graph, the measurable residual `e_n`, the continuous measurable `ρ_n`
and the drifts `b_{m_n}`, `b_{m_{n+1}}`:

* `measurableSet_isSelectedHole`: `{ω | IsSelectedHole p n (Pm ω) (st ω) (rl ω) (D ω)}`;
* `measurableSet_isPassingHole`: `{ω | IsPassingHole p n (Pm ω) (st ω) (rl ω) (D ω)}`.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (n : ℕ)
  {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {D : Ω → Hole d}

/-- **The selected event of a random hole, without the membership `D ∈ 𝒟_n`, is measurable.** -/
theorem measurableSet_selectedCore
    (hDo : ∀ ω, IsOpen (D ω).carrier)
    (hDg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (D q.1).carrier})
    (hPo : ∀ ω, IsOpen (Pm ω)) (hPg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Pm q.1})
    (hres : MeasVecField (fun ω x => (st ω).residual (rl ω) (p.S.m n) x))
    (hρ : MeasField (fun ω x => (st ω).fields.rho x))
    (hρc : ∀ ω, Continuous (st ω).fields.rho) :
    MeasurableSet {ω | Disjoint (D ω).carrier (Pm ω) ∧
      (∀ᵐ x ∂volume.restrict (D ω).carrier, (st ω).residual (rl ω) (p.S.m n) x = 0) ∧
      ∀ x ∈ (D ω).carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ (st ω).fields.rho x ∧
        (st ω).fields.rho x ≤ p.S.r n ^ (p.K.delta1 p.α)} := by
  have hmeas := measurable_uncurry_of_continuous_measField hρ hρc
  have hlo := measurableSet_forall_mem_le (U := fun ω => (D ω).carrier) hDo hDg
    (a := fun _ _ => p.S.r n ^ (-(p.K.delta1 p.α))) (b := fun ω x => (st ω).fields.rho x)
    measurable_const hmeas (fun _ => continuous_const) hρc
  have hhi := measurableSet_forall_mem_le (U := fun ω => (D ω).carrier) hDo hDg
    (a := fun ω x => (st ω).fields.rho x) (b := fun _ _ => p.S.r n ^ (p.K.delta1 p.α))
    hmeas measurable_const hρc (fun _ => continuous_const)
  have hdis := measurableSet_disjoint_open hDo hPo hDg hPg
  have hae := measurableSet_ae_restrict_eq_zero (A := fun ω => (D ω).carrier) hDg
    hres.hasMeasVersion
  have heq : {ω | Disjoint (D ω).carrier (Pm ω) ∧
      (∀ᵐ x ∂volume.restrict (D ω).carrier, (st ω).residual (rl ω) (p.S.m n) x = 0) ∧
      ∀ x ∈ (D ω).carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ (st ω).fields.rho x ∧
        (st ω).fields.rho x ≤ p.S.r n ^ (p.K.delta1 p.α)} =
      {ω | Disjoint (D ω).carrier (Pm ω)} ∩
        ({ω | ∀ᵐ x ∂volume.restrict (D ω).carrier, (st ω).residual (rl ω) (p.S.m n) x = 0} ∩
          ({ω | ∀ x ∈ (D ω).carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ (st ω).fields.rho x} ∩
            {ω | ∀ x ∈ (D ω).carrier, (st ω).fields.rho x ≤ p.S.r n ^ (p.K.delta1 p.α)})) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, forall₂_and]
  rw [heq]
  exact hdis.inter (hae.inter (hlo.inter hhi))

/-- **The selected event of a random hole is measurable.** -/
theorem measurableSet_isSelectedHole
    (hmem : MeasurableSet {ω | D ω ∈ holes p (st ω).labels})
    (hDo : ∀ ω, IsOpen (D ω).carrier)
    (hDg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (D q.1).carrier})
    (hPo : ∀ ω, IsOpen (Pm ω)) (hPg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Pm q.1})
    (hres : MeasVecField (fun ω x => (st ω).residual (rl ω) (p.S.m n) x))
    (hρ : MeasField (fun ω x => (st ω).fields.rho x))
    (hρc : ∀ ω, Continuous (st ω).fields.rho) :
    MeasurableSet {ω | IsSelectedHole p n (Pm ω) (st ω) (rl ω) (D ω)} := by
  have hcore := measurableSet_selectedCore p n hDo hDg hPo hPg hres hρ hρc
  have heq : {ω | IsSelectedHole p n (Pm ω) (st ω) (rl ω) (D ω)} =
      {ω | D ω ∈ holes p (st ω).labels} ∩ {ω | Disjoint (D ω).carrier (Pm ω) ∧
      (∀ᵐ x ∂volume.restrict (D ω).carrier, (st ω).residual (rl ω) (p.S.m n) x = 0) ∧
      ∀ x ∈ (D ω).carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ (st ω).fields.rho x ∧
        (st ω).fields.rho x ≤ p.S.r n ^ (p.K.delta1 p.α)} := by
    ext ω
    simp only [IsSelectedHole, mem_ofPred_eq, mem_inter_iff]
  rw [heq]
  exact hmem.inter hcore

/-- **The size condition of a passing hole is a measurable event.** -/
theorem measurableSet_passIneq
    (hDg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (D q.1).carrier})
    (hρ : MeasField (fun ω x => (st ω).fields.rho x))
    (hrad : Measurable fun ω => (D ω).rootRadius)
    (hb0 : HasMeasVersion volume (fun ω x => (rl ω).b (p.S.m n) x))
    (hb1 : HasMeasVersion volume (fun ω x => (rl ω).b (p.S.m (n + 1)) x)) :
    MeasurableSet {ω | ENNReal.ofReal (2 * p.S.r n ^ (2 * p.K.delta1 p.α) *
        (D ω).rootRadius) *
      vecAvgLpNorm (2 * d : ℕ) (D ω).carrier
        (fun x => (st ω).fields.rho x • deltaB p n (rl ω) x) ≤
      ENNReal.ofReal (9 / 10 ^ 6 * p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n)} := by
  have hΔ : HasMeasVersion volume (fun ω x => deltaB p n (rl ω) x) := hb1.sub hb0
  have hv : HasMeasVersion volume (fun ω x => (st ω).fields.rho x • deltaB p n (rl ω) x) :=
    hρ.hasMeasVersion.smul hΔ
  have hnorm := measurable_avgLpNorm_random (A := fun ω => (D ω).carrier) hDg
    hv.vecEuclideanNorm (p := ((2 * d : ℕ) : ℝ≥0∞)) (ENNReal.natCast_ne_top _)
  refine measurableSet_le ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp (hrad.const_mul _)).mul hnorm

/-- **The passing event of a random hole is measurable.** -/
theorem measurableSet_isPassingHole
    (hmem : MeasurableSet {ω | D ω ∈ holes p (st ω).labels})
    (hDo : ∀ ω, IsOpen (D ω).carrier)
    (hDg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (D q.1).carrier})
    (hPo : ∀ ω, IsOpen (Pm ω)) (hPg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Pm q.1})
    (hres : MeasVecField (fun ω x => (st ω).residual (rl ω) (p.S.m n) x))
    (hρ : MeasField (fun ω x => (st ω).fields.rho x))
    (hρc : ∀ ω, Continuous (st ω).fields.rho)
    (hrad : Measurable fun ω => (D ω).rootRadius)
    (hb0 : HasMeasVersion volume (fun ω x => (rl ω).b (p.S.m n) x))
    (hb1 : HasMeasVersion volume (fun ω x => (rl ω).b (p.S.m (n + 1)) x)) :
    MeasurableSet {ω | IsPassingHole p n (Pm ω) (st ω) (rl ω) (D ω)} := by
  have hsel := measurableSet_isSelectedHole p n hmem hDo hDg hPo hPg hres hρ hρc
  have hΔ : HasMeasVersion volume (fun ω x => deltaB p n (rl ω) x) := hb1.sub hb0
  have hv : HasMeasVersion volume (fun ω x => (st ω).fields.rho x • deltaB p n (rl ω) x) :=
    hρ.hasMeasVersion.smul hΔ
  have hnorm := measurable_avgLpNorm_random (A := fun ω => (D ω).carrier) hDg
    hv.vecEuclideanNorm (p := ((2 * d : ℕ) : ℝ≥0∞)) (ENNReal.natCast_ne_top _)
  have hle : MeasurableSet {ω | ENNReal.ofReal (2 * p.S.r n ^ (2 * p.K.delta1 p.α) *
        (D ω).rootRadius) *
      vecAvgLpNorm (2 * d : ℕ) (D ω).carrier
        (fun x => (st ω).fields.rho x • deltaB p n (rl ω) x) ≤
      ENNReal.ofReal (9 / 10 ^ 6 * p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n)} := by
    refine measurableSet_le ?_ measurable_const
    exact (ENNReal.measurable_ofReal.comp (hrad.const_mul _)).mul hnorm
  have heq : {ω | IsPassingHole p n (Pm ω) (st ω) (rl ω) (D ω)} =
      {ω | IsSelectedHole p n (Pm ω) (st ω) (rl ω) (D ω)} ∩ {ω | ENNReal.ofReal
        (2 * p.S.r n ^ (2 * p.K.delta1 p.α) * (D ω).rootRadius) *
      vecAvgLpNorm (2 * d : ℕ) (D ω).carrier
        (fun x => (st ω).fields.rho x • deltaB p n (rl ω) x) ≤
      ENNReal.ofReal (9 / 10 ^ 6 * p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n)} := by
    ext ω
    simp only [IsPassingHole, mem_ofPred_eq, mem_inter_iff]
  rw [heq]
  exact hsel.inter hle

end IsotropicDrift.Proofs.UpdateMeasStep

end
