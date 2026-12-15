/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStep7.Assembly
public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.UpdateRecords.Prefix

/-!
# `p.update`, Step 7: proof of (c) (Section 11)

`update_c_of_update_b_and_substep`: the statement `update_c` (Section 4) from the one-substep statement
`h6` of Step 6, the statement `update_b` (`hb`) and the decomposition `hdec` of `e'_{n+1}` on `E'` (Section 11).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem update_c_of_update_b_and_substep (hd : 3 ≤ d)
    (h6 : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        good p kit run (n + 1) z ω → ∀ ν < nSub d,
        (∀ y : PDE.Vec d, cube y (substepScale p n ν) ⊆
            cube (latticePoint z) (step7IncomingSide p n ν) →
          ENNReal.ofReal (substepScale p n ν) *
              vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (run.subResid n ω ν) ≤
            ENNReal.ofReal (substepD p n ν)) →
        ∀ y : PDE.Vec d, cube y (substepScale p n (ν + 1)) ⊆
            cube (latticePoint z) (workSide p n ν) →
          ENNReal.ofReal (substepScale p n (ν + 1)) *
              vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n (ν + 1)))
                (run.subResid n ω (ν + 1)) ≤
            ENNReal.ofReal (substepD p n (ν + 1)))
    (hb : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ D : Hole d,
        IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D →
        ∀ᵐ x ∂volume.restrict D.carrier,
          gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
            (run.upd n ω).dh x = 0)
    (hdec : ForConstructionsKC fun C p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        good p kit run (n + 1) z ω →
        ∃ S : PDE.Vec d → ℝ,
          (∀ᵐ y ∂(volume : Measure (PDE.Vec d)), 0 ≤ S y ∧
            (y ∉ (RepairCtx.ofRun p (good p kit run) run ω).mask n ∪ holeUnion p (run.state n ω) →
              PDE.vecEuclideanNorm (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho
                  (run.upd n ω).drho (run.upd n ω).dh y) ≤
                2 * PDE.vecEuclideanNorm (run.subResid n ω (nSub d) y) +
                  (p.E.cDepth ^ (n + 1) * Mraw p.S n / 2) *
                    PDE.vecEuclideanNorm (run.subResid n ω 0 y) +
                  8 * PDE.vecEuclideanNorm (deltaB p n ω y) + S y)) ∧
          ∀ x : PDE.Vec d, cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) →
            ENNReal.ofReal (p.S.r (n + 1)) *
                avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1))) S ≤
              ENNReal.ofReal (C * (p.E.cDepth ^ (n + 1)) ^ 2 * p.S.r n ^ (3 * p.K.delta1 p.α)) *
                (ENNReal.ofReal (p.S.r (n + 1)) *
                  avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1) + 4 * p.S.r n))
                    (fun y => PDE.vecEuclideanNorm (deltaB p n ω y)))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        good p kit run (n + 1) z ω →
        (∀ D : Hole d, IsSelectedHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D →
          (D.carrier ∩ cube (latticePoint z) (34 * p.S.r (n + 1))).Nonempty →
          IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D) ∧
        ∀ x : PDE.Vec d, cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) →
          ENNReal.ofReal (p.S.r (n + 1)) *
              avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1)))
                (((RepairCtx.ofRun p (good p kit run) run ω).mask n)ᶜ.indicator fun y => PDE.vecEuclideanNorm
                  (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
                    (run.upd n ω).dh y)) ≤
            ENNReal.ofReal (1 / 2 * p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))) := by
  intro κ
  obtain ⟨C, hC⟩ := hdec κ
  have hnum := UpdateStep7.step7_numerics hd C
  have h6' : BAt d _ := h6 κ
  have hb' : BAt d _ := hb κ
  have hC' : BAt d _ := hC
  have hf : BAt d _ := (UpdateRecords.forConstructionsK_of_facts
    (Ψ := fun p kit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Realization d) =>
      (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H → ∀ D ∈ holes p H,
        eBall D.rootCenter D.rootRadius ⊆ D.carrier) → 0 < p.η → p.η ≤ 1 →
      (∀ n, 20 * (nSub d : ℝ) ≤ (3 : ℝ) ^ ((p.S.m (n + 1) - p.S.m n) / nSub d)) →
      (∀ n, 2 * d * p.E.cDrift ≤ 9 / 10 ^ 10 * p.S.r n ^ (12 * p.K.tau p.α)) →
      (∀ n, 12 * p.S.eps n * p.S.bigL n ^ (-(17 / 10 : ℝ)) +
        12 * p.E.cDepth ^ (n + 1) * Mraw p.S n * p.S.eps n * p.S.bigL n ^ (-(1 / 4 : ℝ)) +
        ((16 + 6 * |C|) * p.E.cDrift) * (p.E.cDepth ^ (n + 1)) ^ 2 * p.η * p.S.bigL n *
          p.S.r n ^ (1 - p.α + 5 * p.K.delta1 p.α) ≤
        1 / 2 * p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))) →
      (∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        IsStepReferenceScalar p P X run n →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          good p kit run (n + 1) z ω → ∀ ν < nSub d,
          (∀ y : PDE.Vec d, cube y (substepScale p n ν) ⊆
              cube (latticePoint z) (step7IncomingSide p n ν) →
            ENNReal.ofReal (substepScale p n ν) *
                vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (run.subResid n ω ν) ≤
              ENNReal.ofReal (substepD p n ν)) →
          ∀ y : PDE.Vec d, cube y (substepScale p n (ν + 1)) ⊆
              cube (latticePoint z) (workSide p n ν) →
            ENNReal.ofReal (substepScale p n (ν + 1)) *
                vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n (ν + 1)))
                  (run.subResid n ω (ν + 1)) ≤
              ENNReal.ofReal (substepD p n (ν + 1))) →
      (∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ D : Hole d,
          IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
            (run.state n ω) ω D →
          ∀ᵐ x ∂volume.restrict D.carrier,
            gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
              (run.upd n ω).dh x = 0) →
      (∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        IsStepReferenceScalar p P X run n →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          good p kit run (n + 1) z ω →
          ∃ S : PDE.Vec d → ℝ,
            (∀ᵐ y ∂(volume : Measure (PDE.Vec d)), 0 ≤ S y ∧
              (y ∉ (RepairCtx.ofRun p (good p kit run) run ω).mask n ∪
                  holeUnion p (run.state n ω) →
                PDE.vecEuclideanNorm (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho
                    (run.upd n ω).drho (run.upd n ω).dh y) ≤
                  2 * PDE.vecEuclideanNorm (run.subResid n ω (nSub d) y) +
                    (p.E.cDepth ^ (n + 1) * Mraw p.S n / 2) *
                      PDE.vecEuclideanNorm (run.subResid n ω 0 y) +
                    8 * PDE.vecEuclideanNorm (deltaB p n ω y) + S y)) ∧
            ∀ x : PDE.Vec d, cube x (p.S.r (n + 1)) ⊆
                cube (latticePoint z) (34 * p.S.r (n + 1)) →
              ENNReal.ofReal (p.S.r (n + 1)) *
                  avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1))) S ≤
                ENNReal.ofReal (C * (p.E.cDepth ^ (n + 1)) ^ 2 * p.S.r n ^ (3 * p.K.delta1 p.α)) *
                  (ENNReal.ofReal (p.S.r (n + 1)) *
                    avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1) + 4 * p.S.r n))
                      (fun y => PDE.vecEuclideanNorm (deltaB p n ω y)))) →
      ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        IsStepReferenceScalar p P X run n →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          good p kit run (n + 1) z ω →
          (∀ D : Hole d, IsSelectedHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
              (run.state n ω) ω D →
            (D.carrier ∩ cube (latticePoint z) (34 * p.S.r (n + 1))).Nonempty →
            IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
              (run.state n ω) ω D) ∧
          ∀ x : PDE.Vec d, cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) →
            ENNReal.ofReal (p.S.r (n + 1)) *
                avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1)))
                  (((RepairCtx.ofRun p (good p kit run) run ω).mask n)ᶜ.indicator
                    fun y => PDE.vecEuclideanNorm
                      (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho
                        (run.upd n ω).drho (run.upd n ω).dh y)) ≤
              ENNReal.ofReal (1 / 2 * p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))))
    (fun p hF kit Ω _ P X hball hη0 hη1 hR1 hR2 hR3 h6 hb hdec =>
      UpdateStep7.step7_core C hF hball hη0 hη1 hR1 hR2 hR3 h6 hb hdec)) κ
  refine BAt.mono ((((hf.and hnum).and h6').and hb').and hC') ?_
  rintro K E α S η ⟨⟨⟨⟨hf, hη, hball, hR1, hR2, hR3⟩, h6⟩, hb⟩, hE⟩ Lam hLam hLamη Ω _ P _ a bs henv
    hstat hell hscale hsym kit hkit
  exact hf Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit hball hη.1
    (hη.2.le.trans (K.c0_le.trans (by norm_num))) hR1 hR2 hR3
    (h6 Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit)
    (hb Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit)
    (hE Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit)
