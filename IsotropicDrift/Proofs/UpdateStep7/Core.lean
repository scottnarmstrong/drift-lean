/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStep7.Holes
public import IsotropicDrift.Proofs.UpdateStep7.Display
public import IsotropicDrift.Proofs.UpdateStep7.Chain
public import IsotropicDrift.Proofs.UpdateStep7.Start
public import IsotropicDrift.Proofs.UpdateBoundsA.Arith
public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Construction.Events
import IsotropicDrift.Proofs.UpdateRecords.Items
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Scales

/-!
# `p.update`, Step 7: the deterministic core (Section 11)
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.UpdateStep7

open IsotropicDrift.Construction UpdateRecords

variable {d : ℕ}

/-- The a.e. reduction from `ℝ^d ∖ 𝒫_n^-` to `E' = ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)` on a bounded set `U`:
every hole meeting `U` either lies in the mask or passes, hence carries `e' = 0`. -/
theorem indicator_ae_eq_of_holes {p : ConstructionParams d} {st : State d} {Pm : Set (Vec d)}
    (e : Vec d → ℝ) {U : Set (Vec d)}
    (hfin : {D ∈ holes p st.labels | (D.carrier ∩ U).Nonempty}.Finite)
    (hD : ∀ D ∈ holes p st.labels, (D.carrier ∩ U).Nonempty →
      D.carrier ⊆ Pm ∨ ∀ᵐ x ∂volume, x ∈ D.carrier → e x = 0) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U →
      Pmᶜ.indicator e x = (Pm ∪ holeUnion p st)ᶜ.indicator e x := by
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ {D ∈ holes p st.labels |
      (D.carrier ∩ U).Nonempty}, (D.carrier ⊆ Pm ∨ (x ∈ D.carrier → e x = 0)) := by
    rw [ae_ball_iff hfin.countable]
    intro D hDm
    rcases hD D hDm.1 hDm.2 with h | h
    · exact Filter.Eventually.of_forall fun _ => Or.inl h
    · filter_upwards [h] with x hx using Or.inr hx
  filter_upwards [hall] with x hx hxU
  by_cases hxm : x ∈ Pm
  · simp [indicator, hxm]
  by_cases hxh : x ∈ holeUnion p st
  · obtain ⟨D, hDm, hxD⟩ := mem_iUnion₂.mp hxh
    have := hx D ⟨hDm, ⟨x, hxD, hxU⟩⟩
    rcases this with h | h
    · exact absurd (h hxD) hxm
    · simp [indicator, hxm, hxh, h hxD]
  · simp [indicator, hxm, hxh]

/-- **Step 7 of the proof of `p.update`(c)**, deterministically: the statement of (c) at one set of
parameters, from the facts of the records, the one-substep statement `h6`, the update `(b)`
(`hb`) and the exterior display `hE` (Section 11) with the scale inequalities. -/
theorem step7_core {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Realization d} (C : ℝ) (hF : Facts p)
    (hball : ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H → ∀ D ∈ holes p H,
      eBall D.rootCenter D.rootRadius ⊆ D.carrier)
    (hη0 : 0 < p.η) (hη1 : p.η ≤ 1)
    (hR1 : ∀ n, 20 * (nSub d : ℝ) ≤ (3 : ℝ) ^ ((p.S.m (n + 1) - p.S.m n) / nSub d))
    (hR2 : ∀ n, 2 * d * p.E.cDrift ≤ 9 / 10 ^ 10 * p.S.r n ^ (12 * p.K.tau p.α))
    (hR3 : ∀ n, 12 * p.S.eps n * p.S.bigL n ^ (-(17 / 10 : ℝ)) +
        12 * p.E.cDepth ^ (n + 1) * Mraw p.S n * p.S.eps n * p.S.bigL n ^ (-(1 / 4 : ℝ)) +
        ((16 + 6 * |C|) * p.E.cDrift) * (p.E.cDepth ^ (n + 1)) ^ 2 * p.η * p.S.bigL n *
          p.S.r n ^ (1 - p.α + 5 * p.K.delta1 p.α) ≤
        1 / 2 * p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)))
    (h6 : ∀ run : Run d,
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
    (hb : ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ D : Hole d,
        IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D →
        ∀ᵐ x ∂volume.restrict D.carrier,
          gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
            (run.upd n ω).dh x = 0)
    (hdec : ∀ run : Run d,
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
    ∀ run : Run d,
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
  intro run n hRun hInd hRef hupd z ω hω hG
  have hd : 3 ≤ d := hF.dim
  have hpass : ∀ D : Hole d,
      IsSelectedHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D →
      (D.carrier ∩ cube (latticePoint z) (34 * p.S.r (n + 1))).Nonempty →
      IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D :=
    fun D hsel hmeet => step7_passing hF hRun hInd (hball n) (hR2 n) hη0.le hη1 hω hG hsel hmeet
  refine ⟨hpass, fun x hx => ?_⟩
  obtain ⟨S, hSa, hSb⟩ := hdec run n hRun hInd hRef hupd z ω hω hG
  have hE' := step7_display |C| (abs_nonneg C) hF hRun hInd hη0 (hR1 n) hω (hupd ω hω) hG
    (h6 run n hRun hInd hRef hupd z ω hω hG) S hSa
    (fun x' hx' => (hSb x' hx').trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
        (Real.rpow_nonneg (by unfold ScaleParameters.r; positivity) _))) le_rfl)) hx
  have hb' := hb run n hRun hInd hupd ω hω
  have hHF := holes_at hF hRun hInd ω (le_refl n)
  have hr3 : 3 ≤ p.S.r n := three_le_r p.S n
  have hT3 : 3 ≤ p.S.r (n + 1) := three_le_r p.S (n + 1)
  have hrT : p.S.r n ≤ p.S.r (n + 1) := by
    unfold ScaleParameters.r
    exact pow_le_pow_right₀ (by norm_num) (exponent_mono p.S (Nat.le_succ n))
  set e' : Vec d → Vec d := fun y => gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho
    (run.upd n ω).drho (run.upd n ω).dh y with he'
  set Pm := (RepairCtx.ofRun p (good p kit run) run ω).mask n with hPm
  set U := cube x (p.S.r (n + 1)) with hU
  -- the holes meeting `U` are finitely many
  have hfin : {D ∈ holes p (run.state n ω).labels | (D.carrier ∩ U).Nonempty}.Finite := by
    refine (hHF.finite (cube x (p.S.r (n + 1) + p.S.r n)) (isBounded_cube'' _ _)).subset ?_
    rintro D ⟨hD, u, huD, huU⟩
    refine ⟨hD, ?_⟩
    obtain ⟨-, hroot, hsub1, -, hRle, -⟩ := hHF.hole D hD
    have h1 : vecEuclideanNorm (u - D.rootCenter) < 1.01 * D.rootRadius := hsub1 huD
    have h2 := dist_le_euclidean u D.rootCenter
    have hrpos : 0 < p.S.r (n + 1) + p.S.r n := by linarith only [hT3, hr3]
    rw [mem_cube_iff_dist hrpos]
    rw [mem_cube_iff_dist (by linarith only [hT3])] at huU
    have h3 := dist_triangle D.rootCenter u x
    rw [dist_comm D.rootCenter u] at h3
    linarith only [h1, h2, h3, huU, hRle, hr3]
  have hD : ∀ D ∈ holes p (run.state n ω).labels, (D.carrier ∩ U).Nonempty →
      D.carrier ⊆ Pm ∨ ∀ᵐ y ∂(volume : Measure (Vec d)), y ∈ D.carrier →
        vecEuclideanNorm (e' y) = 0 := by
    intro D hDm hmeet
    by_cases hdisj : Disjoint D.carrier Pm
    · right
      have hmeet56 : (D.carrier ∩ cube (latticePoint z) (56 * p.S.r (n + 1))).Nonempty := by
        obtain ⟨u, huD, huU⟩ := hmeet
        refine ⟨u, huD, ?_⟩
        have h34 := hx huU
        rw [mem_cube_iff_dist (by linarith only [hT3])] at h34 ⊢
        linarith only [h34, hT3]
      have hmeet34 : (D.carrier ∩ cube (latticePoint z) (34 * p.S.r (n + 1))).Nonempty := by
        obtain ⟨u, huD, huU⟩ := hmeet
        exact ⟨u, huD, hx huU⟩
      have hsel := r7 hF hRun hInd ω z hG D hDm hmeet56 hdisj
      have hps := hpass D hsel hmeet34
      have hz := hb' D hps
      filter_upwards [(ae_restrict_iff' (hHF.hole D hDm).1.measurableSet).mp hz] with y hy hyD
      have h0 : e' y = 0 := hy hyD
      rw [h0]
      exact vecEuclideanNorm_eq_zero_iff.mpr rfl
    · left
      rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨y0, hy0D, hy0m⟩ := hdisj
      exact hole_subset_mask_of_meets (RepairCtx.ofRun p (good p kit run) run ω) n
        (fun E hE => (hHF.hole E hE).2.2.2.1) (fun D₁ h₁ D₂ h₂ h => hHF.disjoint D₁ h₁ D₂ h₂ h)
        hDm hy0D hy0m
  have hae := indicator_ae_eq_of_holes (p := p) (st := run.state n ω) (Pm := Pm)
    (fun y => vecEuclideanNorm (e' y)) (U := U) hfin hD
  have hUm : MeasurableSet U := measurableSet_cube' _ _
  have hae' : (Pmᶜ.indicator fun y => vecEuclideanNorm (e' y)) =ᵐ[
      ((volume U)⁻¹ • volume.restrict U : Measure (Vec d))]
      ((Pm ∪ holeUnion p (run.state n ω))ᶜ.indicator fun y => vecEuclideanNorm (e' y)) :=
    Measure.ae_smul_measure ((ae_restrict_iff' hUm).mpr hae) _
  have heq : avgLpNorm (2 * d : ℕ) U (Pmᶜ.indicator fun y => vecEuclideanNorm (e' y)) =
      avgLpNorm (2 * d : ℕ) U ((Pm ∪ holeUnion p (run.state n ω))ᶜ.indicator
        fun y => vecEuclideanNorm (e' y)) := by
    unfold avgLpNorm
    exact eLpNorm_congr_ae hae'
  rw [heq]
  exact hE'.trans (ENNReal.ofReal_le_ofReal (hR3 n))

end IsotropicDrift.Construction.UpdateStep7

end
