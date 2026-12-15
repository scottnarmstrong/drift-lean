/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.GaugeSens.MatrixMagnitude
import IsotropicDrift.Proofs.InductionStep.Bound
import IsotropicDrift.Proofs.InductionStep.InstallScale
import IsotropicDrift.Proofs.InductionStep.Prefix
import IsotropicDrift.Proofs.InductionStep.Removed
import IsotropicDrift.Proofs.Probability.GoodEvent

/-!
# (H3), the bound off the removed set, of the induction step (Section 5)

`|ρ_{n+1} - 1| + |h_{n+1}| ≤ ½ c_eff (1 - 2^{-(n+2)})` a.e. off `𝒰_{n+1} ⊇ 𝒲_4 ⊇ 𝒰_n`: the update
adds at most `c_eff 2^{-(n+4)}` (`p.update`(a)), and the installation at most
`2(|g_all - 1| + |h^add_all|) ≤ c_eff 2^{-(n+4)}` (`p.install`(ii), `l.entrance`(b)); through
stage `8` the installation is the identity. The inputs are the statements `update_a`,
`records_and_sealing` and
`installed_fields`, repeated verbatim.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem admitted_empty (c : RepairCtx d) {n : ℕ} (hn : n < 8) : c.admitted n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro γ hγ
  change 9 ≤ n + 1 ∧ _ at hγ
  omega

private theorem two_rpow_shift (x : ℝ) (k : ℕ) :
    (2 : ℝ) ^ (-(x + k)) = (2 : ℝ) ^ (-x) / 2 ^ k := by
  rw [show -(x + k) = -x + -(k : ℝ) by ring, Real.rpow_add (by norm_num),
    Real.rpow_neg (by norm_num) (k : ℝ), Real.rpow_natCast, div_eq_mul_inv]

private theorem coefficient_arith {cEff : ℝ} (hc0 : 0 < cEff) (hc : cEff ≤ 1 / 16) (n : ℕ) :
    cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) + 2 * (cEff * 2 ^ (-((n : ℝ) + 4))) =
      cEff / 2 * (1 - 2 ^ (-(((n + 1 : ℕ) : ℝ) + 1))) ∧
    cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) + cEff * 2 ^ (-((n : ℝ) + 4)) ≤ 1 ∧
    cEff * 2 ^ (-((n : ℝ) + 5)) = cEff * 2 ^ (-((n : ℝ) + 4)) / 2 := by
  have e2 : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) + 1)) = 2 ^ (-((n : ℝ) + 1)) / 2 := by
    have := two_rpow_shift ((n : ℝ) + 1) 1
    push_cast
    rw [show -((n : ℝ) + 1 + 1) = -((n : ℝ) + 1 + ((1 : ℕ) : ℝ)) by push_cast; ring, this]
    norm_num
  have e4 : (2 : ℝ) ^ (-((n : ℝ) + 4)) = 2 ^ (-((n : ℝ) + 1)) / 8 := by
    have := two_rpow_shift ((n : ℝ) + 1) 3
    rw [show -((n : ℝ) + 4) = -((n : ℝ) + 1 + ((3 : ℕ) : ℝ)) by push_cast; ring, this]
    norm_num
  have e5 : (2 : ℝ) ^ (-((n : ℝ) + 5)) = 2 ^ (-((n : ℝ) + 1)) / 16 := by
    have := two_rpow_shift ((n : ℝ) + 1) 4
    rw [show -((n : ℝ) + 5) = -((n : ℝ) + 1 + ((4 : ℕ) : ℝ)) by push_cast; ring, this]
    norm_num
  have ht : 0 < (2 : ℝ) ^ (-((n : ℝ) + 1)) := Real.rpow_pos_of_pos (by norm_num) _
  have ht1 : (2 : ℝ) ^ (-((n : ℝ) + 1)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [this]
  refine ⟨?_, ?_, ?_⟩
  · rw [e2, e4]; ring
  · rw [e4]; nlinarith only [ht, ht1, hc0, hc]
  · rw [e5, e4]; ring

/-- (H3), the bound off `𝒰_{n+1}`, at stage `n + 1` (Section 5). The inputs are the
statements `update_a`, `records_and_sealing` and `installed_fields`. -/
theorem h3_bound_succ_of_inputs
    (h_update_a : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
      (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
        (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
      (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
          (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
        let jj' : PDE.Vec d → PDE.Mat d := fun x =>
          (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
        IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
          ((run.upd n ω).dh i j)) ∧
        (∀ x, IsSkew ((run.upd n ω).h x)) ∧
        (∀ x, 0 < χ x) ∧
        (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
          (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
          A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
        (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
          |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
          OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
            (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
              |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
        (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)))
    (h_records_and_sealing : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis  p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          -- (i)
          (pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ⊆ c.mask (n + 1) ∧
            ∀ e ∈ (run.state (n + 1) ω).pending,
              ∀ x ∈ region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius),
                ∀ ε : ℝ, 0 < ε → ∃ y ∈ c.cluster e.owner,
                  PDE.vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε) ∧
          -- (ii)
          (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω → ∀ h : ℕ, h ≤ n → n + 1 ≤ h + 9 →
            ∀ S : Set (PDE.Vec d), c.IsRawSites h S →
              (c.clusterSet h S ∩ cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty →
              ∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
                PDE.vecEuclideanNorm (y - y') ≤ c.aRad h) ∧
          -- (iii)
          (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω →
            SealAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
            ResidualBoundAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
            c.mask n ∩ cube (latticePoint z) (32 * p.S.r (n + 1)) ⊆
              pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ∪ c.newRegion n) ∧
          -- (iv)
          (IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
            LabelCountFive p.S (run.state (n + 1) ω).labels ∧
            ∀ γ ∈ c.admitted n, γ.radius ≤ p.S.r (n + 1) ∧
              ∀ q ∈ groupRecords γ, c.cluster q ⊆ closedEBall γ.center γ.radius))
    (h_installed_fields : ForConstructionsKC fun C p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          -- (i)
          (IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
              (run.state (n + 1) ω).fields.drho ∧
            ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.state (n + 1) ω).fields.h x i j)
              ((run.state (n + 1) ω).fields.dh i j)) ∧
          (∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (repairBall γ)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x =
              (c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x) • c.eNew n x +
                c.rGroup kit n γ (w γ) x) ∧
          (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = c.eNew n x) ∧
          (∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0) ∧
          -- (ii)
          (∀ γ ∈ c.admitted n, ∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
            |c.gGroup n γ (w γ) x - 1| + matOpNorm (c.haddGroup kit n γ (w γ) x) ≤
              (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) * c.profile n γ x) ∧
          (∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
            |c.gAll n w x - 1| + matOpNorm (c.hAddAll kit n w x) ≤
              C * p.S.r n ^ (-(0.17 * p.K.tau p.α))) ∧
          -- (iii)
          (ENNReal.ofReal (p.S.r (n + 1)) *
              eLpNorm (fun x => PDE.vecEuclideanNorm (c.rAll kit n w x)) ⊤ volume ≤
            ENNReal.ofReal (C * p.S.r n ^ (-(2.19 * p.K.tau p.α)))) ∧
          -- (iv)
          ∀ x : PDE.Vec d,
            volume (cube x (p.S.r (n + 1))) / 2 ≤
              volume (cube x (p.S.r (n + 1)) \
                ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                  eBall β.center (4 * (cRad d * β.radius))) ∧
            avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)))
                (cube x (p.S.r (n + 1)) \
                  ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                    eBall β.center (4 * (cRad d * β.radius)))
                ((removedSet p (n + 1) (run.state (n + 1) ω).labels)ᶜ.indicator fun y =>
                  |c.gAll n w y - 1| + matOpNorm (c.hAddAll kit n w y)) ≤
              ENNReal.ofReal (C * p.S.r n ^ (-(2.55 * p.K.tau p.α))))

    (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω, InRealizationSpace p.Lam ω →
        ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels → ∀ ξ : PDE.Vec d,
            PDE.vecEuclideanNorm (PDE.matVecMul ((run.state (n + 1) ω).fields.h x) ξ) ≤
              (p.K.cEff / 2 * (1 - 2 ^ (-(((n + 1 : ℕ) : ℝ) + 1))) -
                  |(run.state (n + 1) ω).fields.rho x - 1|) *
                PDE.vecEuclideanNorm ξ := by
  have hK := (h_update_a.and h_records_and_sealing).and (forConstructionsK_removed_chain hd)
  have hKC := ForConstructionsKC.and_K hK
    (ForConstructionsKC.and_forall (fun C => forConstructionsK_install_scale C) h_installed_fields)
  refine ForConstructionsKC.toK (hKC.mono ?_)
  intro C p kit Ω _ P X h run n hrun hI ω hω
  obtain ⟨⟨⟨hua, hrec⟩, hchain⟩, hscale, hinst⟩ := h
  have hIn := hI n le_rfl
  obtain ⟨-, hlab, -, hrep, w, hw, hrho, hh⟩ := hrun.step n (Nat.lt_succ_self n) ω hω
  have hua' := (hua run n (hrun.restrict (Nat.le_succ n)) hI
    (fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1)).2.2.2 ω hω
  obtain ⟨-, -, -, hχ, -, hclose, -⟩ := hua'
  have hadm := (hrec run n hrun hI ω hω _ rfl).2.2.2.1
  have hnew : ∀ β ∈ (RepairCtx.ofRun p (good p kit run) run ω).newLabels n, n < β.generation := by
    rintro β ⟨γ, -, α, -, rfl⟩
    exact Nat.lt_succ_self n
  rw [hlab] at hadm
  have hch := hchain n (run.state n ω).labels _ hnew hadm
  obtain ⟨-, -, hρn, -, hbn⟩ := hIn.h3 ω hω
  have hcoef := coefficient_arith p.K.cEff_pos p.K.cEff_le n
  -- the installation error
  have hg : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
      ∃ s2 : ℝ, 0 ≤ s2 ∧
        OpNormLe ((RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x) s2 ∧
        |(RepairCtx.ofRun p (good p kit run) run ω).gAll n w x - 1| + s2 ≤
          p.K.cEff * 2 ^ (-((n : ℝ) + 4)) / 2 := by
    by_cases hn8 : n < 8
    · refine Eventually.of_forall fun x _ => ⟨0, le_rfl, ?_, ?_⟩
      · intro ξ
        have : RepairCtx.hAddAll (RepairCtx.ofRun p (good p kit run) run ω) kit n w x = 0 := by
          rw [RepairCtx.hAddAll, admitted_empty _ hn8, finsum_mem_empty]
        rw [this]
        change PDE.vecEuclideanNorm (Matrix.mulVec (0 : PDE.Mat d) ξ) ≤ 0 * PDE.vecEuclideanNorm ξ
        rw [Matrix.zero_mulVec, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_mul]
      · have : RepairCtx.gAll (RepairCtx.ofRun p (good p kit run) run ω) n w x = 1 := by
          rw [RepairCtx.gAll, admitted_empty _ hn8, finprod_mem_empty]
        rw [this, sub_self, abs_zero, zero_add]
        have := p.K.cEff_pos
        positivity
    · have hF := (hinst run n (by omega) hrun hI ω hω _ rfl w hw).2.2.2.2.2.1
      filter_upwards [hF] with x hx hxn
      refine ⟨_, matOpNorm_nonnegative _, vecEuclideanNorm_matVecMul_le _, ?_⟩
      have := hx hxn
      have := hscale n
      have := hcoef.2.2
      linarith only [‹_ ≤ C * _›, this, ‹_ ≤ _ * _›]
  filter_upwards [hbn, hrho, hh, hg, hclose] with x hbx hrx hhx hgx hcx hxn ξ
  have hxn2 : x ∉ removedSet p (n + 1)
      ((run.state n ω).labels ∪ (RepairCtx.ofRun p (good p kit run) run ω).newLabels n) := by
    rwa [hlab] at hxn
  have hxn' : x ∉ removedSet p n (run.state n ω).labels := fun hx => hxn2 (hch.2 (hch.1 hx))
  have hxd : x ∉ dilatedSet p n (run.state n ω).labels 4 := fun hx => hxn2 (hch.2 hx)
  obtain ⟨hr1, hh1⟩ := hcx hxd
  obtain ⟨s2, hs2, hab, hgs⟩ := hgx hxn
  have hpos : 0 < (run.upd n ω).rho x := by
    have := hχ x
    exact (div_pos_iff_of_pos_right (hρn x)).mp this
  have key := h3_op_bound (hn := (run.state n ω).fields.h x) (h' := (run.upd n ω).h x)
    (hnew := (run.state (n + 1) ω).fields.h x)
    (ha := (RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x)
    (rn := (run.state n ω).fields.rho x) (r' := (run.upd n ω).rho x)
    (rnew := (run.state (n + 1) ω).fields.rho x)
    (g := (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x)
    (A0 := p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1)))) (e := p.K.cEff * 2 ^ (-((n : ℝ) + 4)))
    hrx hhx (hbx hxn') hh1 hpos hab hs2 hgs hcoef.2.1 ξ
  rw [← hcoef.1]
  exact key

end IsotropicDrift.Construction

end
