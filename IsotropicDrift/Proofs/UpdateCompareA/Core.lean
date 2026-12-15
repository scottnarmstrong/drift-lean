/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompareA.Terms
import IsotropicDrift.Proofs.UpdateCompareA.TermsCells
import IsotropicDrift.Proofs.UpdateCompareA.Flux
import IsotropicDrift.Proofs.UpdateCompareA.Coefficient
public import IsotropicDrift.Proofs.UpdateCompareA.Budget
public import IsotropicDrift.Proofs.UpdateStage2.Defs
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import IsotropicDrift.Proofs.UpdateCompareA.Fill
import IsotropicDrift.Proofs.UpdateStage2b.Data
import IsotropicDrift.Proofs.UpdateStage2b.Components
import IsotropicDrift.Proofs.UpdateStage2b.Obstacle
import IsotropicDrift.Proofs.UpdateStage3.Compare
import IsotropicDrift.Proofs.UpdateStage3.Decomp
import IsotropicDrift.Proofs.UpdateStage3.Convert
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Proofs.UpdateStage3.Tools
import IsotropicDrift.Proofs.UpdateStage3.CauchySchwarz
import IsotropicDrift.Proofs.UpdateStage3.Pairing
import IsotropicDrift.Proofs.UpdateStage3.NearIdentity
import IsotropicDrift.Proofs.UpdateStage3.Algebra
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.PatchB.Linear

/-!
# `e.upd.compare` at one centre: the energy comparison assembled (Section 11)

`cmpA_core`: for the data `CmpAData`, the functions `Ψ⁰`, `Ψ_#` of Stages 1 and 2 with
`e.upd.expand` and `e.upd.local`, the solution `Ψ` of the test equation and the cell masses,

`|∫_U f·(Ṽ + ∇Ψ) - Σ_{W∈𝒮'} p_W·Y_W| ≤ r^{-0.18τ} l d_ν`.

The proof fills `v = Ψ - Ψ_#` (`cmpA_fill`), bounds the error fields (`CmpAData.rf_bound`,
`T_bound`, `R_bound`, `flux_bound`), and applies `stage3_compare_final`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2b
  IsotropicDrift.UpdateStage3

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

private theorem cmpA_matVecMul_add (A : Mat d) (v w : Vec d) :
    matVecMul A (v + w) = matVecMul A v + matVecMul A w :=
  Matrix.mulVec_add A v w

private theorem cmpA_matVecMul_sub (A : Mat d) (v w : Vec d) :
    matVecMul A (v - w) = matVecMul A v - matVecMul A w :=
  Matrix.mulVec_sub A v w

private theorem cmpA_matVecMul_smul (A : Mat d) (c : ℝ) (v : Vec d) :
    matVecMul A (c • v) = c • matVecMul A v :=
  Matrix.mulVec_smul A c v

private theorem cmpA_matVecMul_sum {ι : Type*} (A : Mat d) (s : Finset ι) (v : ι → Vec d) :
    matVecMul A (∑ k ∈ s, v k) = ∑ k ∈ s, matVecMul A (v k) :=
  map_sum (Matrix.mulVecLin A) v s

/-- The algebra of the integrand (Section 11):
`A(F + Σπ(Du - p) + R) - σF = Σπ(A Du - σp) + (A - σ)(F - Σπp) + A R`. -/
private theorem cmpA_integrand {ι : Type*} (s : Finset ι) (A : Mat d) (σ : ℝ) (F R : Vec d)
    (c : ι → ℝ) (Du p q : ι → Vec d) (hq : ∀ k ∈ s, c k ≠ 0 → matVecMul A (Du k) = q k) :
    matVecMul A (F + ∑ k ∈ s, c k • (Du k - p k) + R) - σ • F =
      ∑ k ∈ s, c k • (q k - σ • p k) +
        (matVecMul A (F - ∑ k ∈ s, c k • p k) - σ • (F - ∑ k ∈ s, c k • p k)) +
        matVecMul A R := by
  have h1 : ∑ k ∈ s, c k • (q k - σ • p k) =
      ∑ k ∈ s, c k • matVecMul A (Du k) - σ • ∑ k ∈ s, c k • p k := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases h0 : c k = 0
    · simp [h0]
    · rw [hq k hk h0, smul_sub, smul_comm (c k) σ]
  have h2 : matVecMul A (∑ k ∈ s, c k • (Du k - p k)) =
      ∑ k ∈ s, c k • matVecMul A (Du k) - matVecMul A (∑ k ∈ s, c k • p k) := by
    rw [cmpA_matVecMul_sum, cmpA_matVecMul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cmpA_matVecMul_smul, cmpA_matVecMul_smul, cmpA_matVecMul_sub, smul_sub]
  rw [h1, cmpA_matVecMul_add, cmpA_matVecMul_add, h2, cmpA_matVecMul_sub, smul_sub]
  abel

variable {p : ConstructionParams d} {κ : KitConstants d} {kit : Kit d} {st : State d}
  {ω : Realization d} {n ν : ℕ} {z z0 : Fin d → ℤ} {Pm : Set (Vec d)} {σ CF Cπ : ℝ}
  {dlam : Label d → Vec d → Vec d} {V F : Vec d → Vec d} {u : (Fin d → ℤ) → Vec d → ℝ}
  {Du q : (Fin d → ℤ) → Vec d → Vec d}

/-- **`e.upd.compare` at one centre.** -/
theorem cmpA_core
    (D : CmpAData p κ kit st ω n ν z z0 Pm σ CF Cπ dlam V F u Du q)
    {Cv Cx Cinc l dnu : ℝ} (hCv : 0 ≤ Cv) (hCx : 0 ≤ Cx)
    (hvol : volume (cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
        (p.rShifted (n + 1)) ∩ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) ≤
      ENNReal.ofReal (Cv * (p.S.capN (n + 8) : ℝ) * p.rShifted (n + 1) *
        substepScale p n (ν + 1) ^ (d - 1)))
    -- the test pair
    {a : Vec d → ℝ}
    (ha0 : ∀ᵐ x ∂volume,
      x ∈ testHoleSet st (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) → a x = 0)
    (hFw : ∀ ψ : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      IntegrableOn (fun x => vecDot (σ • F x) (ψ.toH1Function.grad x))
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) ∧
      ∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
          vecDot (σ • F x) (ψ.toH1Function.grad x) =
        ∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
          a x * ψ.toH1Function.toFun x)
    {Ψ : Vec d → ℝ} {DΨ : Vec d → Vec d}
    (hΨ : IsDirichletSolution (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
      (trialCoeff σ Pm st ω)
      (fun x => matVecMul (trialCoeff σ Pm st ω x)
        (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V x)) a (fun _ => 0)
      (fun _ => 0) Ψ DΨ)
    -- Stages 1 and 2
    (Ψ0 : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))))
    {Ψs : Vec d → ℝ} {DΨs : Vec d → Vec d}
    (hexp : ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      let R := cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y +
        Ψ0.toH1Function.grad y - F y -
        cmpCellSum p st kit.partition n ν z z0 Pm F u Du y
      vecEuclideanNorm R ≤ Cx * CF * (1 + n) * substepScale p n (ν + 1) ^ (1 - (d : ℝ)) ∧
      (y ∉ cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
          (p.rShifted (n + 1)) →
        vecEuclideanNorm R ≤ Cx * CF * p.S.r n ^ (-(0.2 * p.K.tau p.α)) *
          substepScale p n (ν + 1) ^ (1 - (d : ℝ))))
    (hΨs : IsW10pIn 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Ψs DΨs)
    (hsolD : ∀ ψ : H10Function
        (testHoleSet st (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))),
      IntegrableOn (fun y => vecDot (matVecMul (trialCoeff σ Pm st ω y)
        (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y + DΨs y))
          (ψ.toH1Function.grad y))
        (testHoleSet st (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))) ∧
      ∫ y in testHoleSet st (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
        vecDot (matVecMul (trialCoeff σ Pm st ω y)
          (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y + DΨs y))
          (ψ.toH1Function.grad y) = 0)
    (hsolU : ∀ ψ : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      IntegrableOn (fun y => vecDot (matVecMul (trialCoeff σ Pm st ω y)
        (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y + DΨs y))
          (ψ.toH1Function.grad y))
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))))
    (hlocal : vecLpNorm 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
        (vecIndicator (holeUnion p st)ᶜ (fun y => DΨs y - Ψ0.toH1Function.grad y)) ≤
      ENNReal.ofReal ((p.E.cDepth ^ (n + 1)) ^ 2 * p.S.r n ^ (-(0.2 * p.K.tau p.α)) *
        substepScale p n (ν + 1) ^ (1 - (d : ℝ) / 2)))
    -- the residual and the cell masses
    {f : Vec d → Vec d}
    (hf : VecMemLp 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) f)
    (hf0 : ∀ᵐ x ∂volume, x ∈ holeUnion p st → f x = 0)
    (Duj : (Fin d → ℤ) → Fin d → Vec d → Vec d) (Y : (Fin d → ℤ) → Vec d)
    (hDuj : ∀ k ∈ cmpCells p n ν z z0 Pm, ∀ j,
      VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (Duj k j))
    (hlin : ∀ k ∈ cmpCells p n ν z z0 Pm,
      ∀ᵐ x ∂volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
        Du k x = ∑ j, cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k) j • Duj k j x)
    (hY : ∀ k ∈ cmpCells p n ν z z0 Pm, ∀ j, Y k j = ∫ x,
      cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) x *
        vecDot (Duj k j x) (f x))
    -- the numerics
    (hΛ1 : 1 ≤ p.E.cDepth ^ (n + 1)) (hnΛ : 1 + (n : ℝ) ≤ p.E.cDepth ^ (n + 1))
    (hCfΛ : κ.C ^ (n + 1) + 1 ≤ 2 * p.E.cDepth ^ (n + 1))
    (hΛr : p.E.cDepth ^ (n + 1) ≤ p.S.r n ^ (p.K.delta1 p.α / 10))
    (hδ : p.K.delta1 p.α ≤ p.K.tau p.α / 200)
    (hQ : cmpAQ (cmpAC1 d Cπ CF Cv) (cmpAC2 d Cπ CF) (cmpAC3 d CF Cv Cx) (cmpAC4 d Cπ CF) *
      Cinc ≤ p.S.r n ^ (0.01 * p.K.tau p.α))
    -- the covering bound
    (hfN : Real.sqrt (∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
        vecNormSq (f x)) * substepScale p n (ν + 1) ^ (1 - (d : ℝ) / 2) ≤ Cinc * l * dnu)
    (hl : 0 ≤ l) (hdnu : 0 ≤ dnu) :
    |(∫ x in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
        vecDot (f x) (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V x + DΨ x)) -
      ∑ k ∈ cmpAS p n ν z z0 Pm,
        vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) (Y k)| ≤
      p.S.r n ^ (-(0.18 * p.K.tau p.α)) * l * dnu := by
  have hS : 0 < substepScale p n (ν + 1) := D.scale_pos
  have hH : 0 < p.rShifted (n + 1) := D.side_pos
  have hr1 : 1 ≤ p.S.r n := D.geom.one_le_r
  have hr0 : 0 < p.S.r n := zero_lt_one.trans_le hr1
  have hτ := D.geom.tau_pos
  have hCF := D.CF_nonneg
  have hCπ := D.Cπ_nonneg
  -- abbreviations
  let U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1))
  set T := testHoleSet st U with hT
  set K := fillBalls st.labels 3.20 with hK
  set Hs := holeUnion p st with hHs
  set A := trialCoeff σ Pm st ω with hA
  set Vt := cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V with hVt
  set s := cmpAS p n ν z z0 Pm with hs
  set t := p.S.r n ^ (-(0.2 * p.K.tau p.α)) with ht
  set N := substepScale p n (ν + 1) ^ (1 - (d : ℝ) / 2) with hN
  set Λ := p.E.cDepth ^ (n + 1) with hΛ
  have ht0 : 0 ≤ t := Real.rpow_nonneg hr0.le _
  have hN0 : 0 ≤ N := Real.rpow_nonneg hS.le _
  have htN : 0 ≤ t * N := mul_nonneg ht0 hN0
  have hUo : IsOpen U := s2b_isOpen_window _ _
  have hUm : MeasurableSet U := hUo.measurableSet
  have hUb : Bornology.IsBounded U := s2b_isBounded_window _ _
  have hKm : MeasurableSet K := (s2b_isOpen_fill st.labels 3.20).measurableSet
  have hHsm : MeasurableSet Hs := (s2b_isOpen_holeUnion p st).measurableSet
  have hTo : IsOpen T := s2b_isOpen_testHoleSet hUo
  have hTU : T ⊆ U := s2b_testHoleSet_subset st U
  have hHsK : Hs ⊆ K := D.holes_plateau
  have hmono : ∀ {G : Vec d → Vec d} {S0 : Set (Vec d)}, VecMemLp 2 U G → S0 ⊆ U →
      VecMemLp 2 S0 G := fun hG h i => (hG i).mono_measure (Measure.restrict_mono_set _ h)
  -- `L²` memberships
  have hF2 : VecMemLp 2 U F := D.F_memLp
  have hVt2 : VecMemLp 2 U Vt := D.vtilde_memLp
  have hDΨ : VecMemLp 2 U DΨ := hΨ.2.2.2.2.1
  have hDΨs : VecMemLp 2 U DΨs := stage3_vecMemLp_of_isW10pIn hΨs
  have hDΨ0 : VecMemLp 2 U Ψ0.toH1Function.grad := fun i => Ψ0.toH1Function.gradMemL2 i
  set Rf := cmpARf p kit.partition n ν z z0 Pm F with hRf
  set Tf := cmpAT p st kit.partition n ν z z0 Pm F u with hTf
  set Rr : Vec d → Vec d := fun y => Vt y + Ψ0.toH1Function.grad y - F y -
    cmpCellSum p st kit.partition n ν z z0 Pm F u Du y with hRr
  set e : Vec d → Vec d := fun y => DΨs y - Ψ0.toH1Function.grad y with he
  set M : Vec d → Vec d := fun y => ∑ k ∈ s,
    cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) y • Du k y with hM
  set P : Vec d → Vec d := fun y => ∑ k ∈ s,
    cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) y •
      cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k) with hP
  have hRfP : ∀ y, Rf y = F y - P y := by
    intro y
    have h := stage3_slopeSum_eq p kit.partition n ν z z0 Pm F s (fun k => mem_cmpAS) y
    simp only [hRf, cmpARf, h, hP]
  have hcs : ∀ y, cmpCellSum p st kit.partition n ν z z0 Pm F u Du y =
      ∑ k ∈ s, cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) y •
        (Du k y - cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) + Tf y := by
    intro y
    rw [stage3_cmpCellSum_eq p st kit.partition n ν z z0 Pm F u Du s (fun k => mem_cmpAS) y,
      Finset.sum_add_distrib]
    rfl
  have hMP : ∀ y, ∑ k ∈ s, cmpCellWeight kit.partition (p.rShifted (n + 1))
      (cellCenter p n z k) y •
        (Du k y - cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) = M y - P y := by
    intro y
    simp only [hM, hP, smul_sub, Finset.sum_sub_distrib]
  have hM2 : VecMemLp 2 U M := by
    intro i
    have h : ∀ k ∈ s, MemLp (fun y => (cmpCellWeight kit.partition (p.rShifted (n + 1))
        (cellCenter p n z k) y • Du k y) i) 2 (volume.restrict U) := fun k hk =>
      D.weight_memLp (D.cells k (mem_cmpAS.mp hk)).2.1 U i
    refine (memLp_finsetSum _ h).ae_eq (ae_of_all _ fun y => ?_)
    simp only [hM, Finset.sum_apply]
  have hP2 : VecMemLp 2 U P := D.slopeSum_memLp U
  have hRf2 : VecMemLp 2 U Rf := D.rf_memLp
  have hTf2 : VecMemLp 2 U Tf := D.T_memLp U
  have hRr2 : VecMemLp 2 U Rr := by
    intro i
    refine ((((hVt2 i).add (hDΨ0 i)).sub (hF2 i)).sub
      (((hM2 i).sub (hP2 i)).add (hTf2 i))).ae_eq (ae_of_all _ fun y => ?_)
    simp only [hRr, hcs, hMP, Pi.add_apply, Pi.sub_apply]
  have he2 : VecMemLp 2 U e := fun i => (hDΨs i).sub (hDΨ0 i)
  -- `Ṽ + ∇Ψ_# = F + Σπ(Du - p) + (T + R + e)`
  have hsplit : ∀ y, Vt y + DΨs y = F y +
      ∑ k ∈ s, cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) y •
        (Du k y - cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) +
      (Tf y + Rr y + e y) := by
    intro y
    simp only [hRr, he, hcs]
    abel
  -- the coefficient
  obtain ⟨μ, Mb, hμ, hco⟩ := D.coercive hUo hUb
  have hAm : ∀ {G : Vec d → Vec d}, VecMemLp 2 U G →
      VecMemLp 2 U (fun x => matVecMul (A x) (G x)) :=
    fun hG => hco.memVectorL2On_matVecMul hG
  have hZK : ∀ᵐ x ∂volume, x ∈ closure (oldObstacle p st.labels) → x ∈ Hs ∧ x ∈ K :=
    D.geom.obstacle.1
  have hnearK := D.near_off hKm (hZK.mono fun x h hx => (h hx).2)
  have hnearH := D.near_off hHsm (hZK.mono fun x h hx => (h hx).1)
  -- the fill
  obtain ⟨vt, Dvt, hvt, hvtT, hvtoff, hvtK, hvtb, w, hwg, hwc⟩ := cmpA_fill (kit := kit)
    (p := p) (n := n) D.standing D.fill D.adm (z := latticePoint z0)
    (R := 6 * substepScale p n (ν + 1)) (by positivity)
    (fun x hx => by
      refine Metric.isBounded_closedBall.subset (t := Metric.closedBall x
        (24 * p.S.r n ^ (1 - 2 * p.K.tau p.α))) fun y hy => ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans
        (D.geom.diam x hx y hy x (s2b_mem_comp_self hx)))
    (v := fun x => Ψ x - Ψs x) (Dv := fun x => DΨ x - DΨs x) (by
      have h1 : IsW10pIn 2 U Ψ DΨ := by
        simpa only [sub_zero] using hΨ.2.2.2.2.2.2.1
      have h2 := Foundations.PatchB.isW10pIn_comb h1 hΨs (-1)
      refine stage3_isW10pIn_congr h2 (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · ring
      · dsimp only
        rw [neg_one_smul, ← sub_eq_add_neg])
  -- the error fields
  set J : Vec d → Vec d := fun x => matVecMul (A x) (Rf x) - σ • Rf x with hJ
  set T3 : Vec d → Vec d := fun x => matVecMul (A x) (Tf x + Rr x + e x) with hT3
  set Gc : (Fin d → ℤ) → Vec d → Vec d := fun k x =>
    cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) x •
      (q k x - σ • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) with hGc
  set c1 := cmpAC1 d Cπ CF Cv with hc1
  set c2 := cmpAC2 d Cπ CF with hc2
  set c3 := cmpAC3 d CF Cv Cx with hc3
  set c4 := cmpAC4 d Cπ CF with hc4
  have hc10 : 0 ≤ c1 := mul_nonneg hCF (Real.sqrt_nonneg _)
  have hc20 : 0 ≤ c2 := by
    rw [hc2]
    unfold cmpAC2
    positivity
  have hc30 : 0 ≤ c3 := mul_nonneg (mul_nonneg hCx hCF) (Real.sqrt_nonneg _)
  have hc40 : 0 ≤ c4 := by
    rw [hc4]
    unfold cmpAC4
    have := le_max_right (stage3FluxConst d Cπ Cπ) 0
    positivity
  have hrfb : ∀ S0 ⊆ U, MeasurableSet S0 →
      Real.sqrt (∫ x in S0, vecNormSq (Rf x)) ≤ c1 * (t * N) := by
    intro S0 h hm
    rw [← mul_assoc]
    exact D.rf_bound hCv hvol h hm
  have hTb' : ∀ S0 ⊆ U, Real.sqrt (∫ x in S0, vecNormSq (Tf x)) ≤ c2 * (t * N) := by
    intro S0 h
    rw [← mul_assoc]
    exact D.T_bound h
  have hRb : ∀ S0 ⊆ U, MeasurableSet S0 →
      Real.sqrt (∫ x in S0, vecNormSq (Rr x)) ≤ c3 * (1 + n) * (t * N) := by
    intro S0 h hm
    rw [← mul_assoc (c3 * (1 + n))]
    exact D.R_bound hCv hCx hvol hRr2 hexp h hm
  have heb : ∀ S0 ⊆ U, MeasurableSet S0 → Disjoint S0 Hs →
      Real.sqrt (∫ x in S0, vecNormSq (e x)) ≤ Λ ^ 2 * (t * N) := by
    intro S0 h hm hdis
    have hε : 0 ≤ Λ ^ 2 * (t * N) := mul_nonneg (sq_nonneg _) htN
    have h' := stage3_local_l2 (U := U) (E0 := Hs) (S := S0) hm h hdis hHsm he2 hε
      (by rw [← mul_assoc]; exact hlocal)
    refine (Real.sqrt_le_sqrt h').trans_eq ?_
    exact Real.sqrt_sq hε
  have hKU : U \ K ⊆ U := sdiff_subset
  have hSU : U \ Hs ⊆ U := sdiff_subset
  have hKm' : MeasurableSet (U \ K) := hUm.diff hKm
  have hSm' : MeasurableSet (U \ Hs) := hUm.diff hHsm
  have hdisK : Disjoint (U \ K) Hs := disjoint_left.mpr fun x hx h => hx.2 (hHsK h)
  have hdisH : Disjoint (U \ Hs) Hs := disjoint_sdiff_left
  have hJ2 : VecMemLp 2 U J := fun i => (hAm hRf2 i).sub ((hRf2 i).const_mul σ)
  have hsum3 : VecMemLp 2 U (fun x => Tf x + Rr x + e x) :=
    fun i => ((hTf2 i).add (hRr2 i)).add (he2 i)
  have hT32 : VecMemLp 2 U T3 := hAm hsum3
  set ρ1 := c1 * (t * N) with hρ1
  set ρ2 := 2 * (c2 * (t * N) + c3 * (1 + n) * (t * N) + Λ ^ 2 * (t * N)) with hρ2
  have hρ10 : 0 ≤ ρ1 := mul_nonneg hc10 htN
  have hn1 : (0 : ℝ) ≤ 1 + n := add_nonneg zero_le_one (Nat.cast_nonneg _)
  have hsum0 : 0 ≤ c2 * (t * N) + c3 * (1 + n) * (t * N) + Λ ^ 2 * (t * N) :=
    add_nonneg (add_nonneg (mul_nonneg hc20 htN) (mul_nonneg (mul_nonneg hc30 hn1) htN))
      (mul_nonneg (sq_nonneg _) htN)
  have hρ20 : 0 ≤ ρ2 := mul_nonneg (by norm_num) hsum0
  have hJb : ∫ x in U \ K, vecNormSq (J x) ≤ ρ1 ^ 2 :=
    D.sub_sigma_bound hRf2 (hAm hRf2) (hrfb _ hKU hKm')
  have hT3b : ∫ x in U \ K, vecNormSq (T3 x) ≤ ρ2 ^ 2 := by
    refine D.mul_bound hsum3 hT32 ?_
    have hTR : VecMemLp 2 (U \ K) (fun x => Tf x + Rr x) :=
      stage3_vecMemLp_add (hmono hTf2 hKU) (hmono hRr2 hKU)
    refine (stage3_l2_add hTR (hmono he2 hKU)).trans (add_le_add ?_ (heb _ hKU hKm' hdisK))
    exact (stage3_l2_add (hmono hTf2 hKU) (hmono hRr2 hKU)).trans
      (add_le_add (hTb' _ hKU) (hRb _ hKU hKm'))
  -- the flux
  set Cf := κ.C ^ (n + 1) + 1 with hCf
  have hCf0 : 0 ≤ Cf := add_nonneg (pow_nonneg (zero_le_one.trans κ.one_le_C) _) zero_le_one
  set Fc := c4 * (t * N) with hFc
  have hFc0 : 0 ≤ Fc := mul_nonneg hc40 htN
  have hcube2 : ∀ k ∈ s, cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ U :=
    fun k hk => D.cube_subset (mem_cmpAS.mp hk) le_rfl
  have hflux : ∀ vt' : H10Function U,
      (∀ᵐ x ∂volume.restrict U, vt'.toH1Function.grad x = Dvt x) →
      |∑ k ∈ s, ∫ x in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
          vecDot (Gc k x) (vt'.toH1Function.grad x)| ≤
        Fc * Real.sqrt (∫ x in U, vecNormSq (vt'.toH1Function.grad x)) := by
    intro vt' hvt'
    refine D.flux_bound_of_grad w hwc vt' ?_
    filter_upwards [hvt', hwg] with x h1 h2
    rw [h1, h2]
  -- integrability of the masses
  have hYint : ∀ k ∈ s, ∀ j, Integrable (fun x =>
      cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) x *
        vecDot (Duj k j x) (f x)) := fun k hk j =>
    D.mass_integrable (mem_cmpAS.mp hk) (hDuj k (mem_cmpAS.mp hk) j) hf
  -- the budget
  have hT0 : 0 ≤ t * N := htN
  have hbudget : c1 * (t * N) + c2 * (t * N) + c3 * (1 + n) * (t * N) + Λ ^ 2 * (t * N) +
      2 * Cf * (Fc + ρ1 + ρ2) ≤ cmpAQ c1 c2 c3 c4 * Λ ^ 3 * t * N := by
    have h := cmpA_total (n := (n : ℝ)) (Λ := Λ) (Cf := Cf) (T := t * N) hc10 hc20 hc30 hc40
      hΛ1 hnΛ hCfΛ (Nat.cast_nonneg n) hT0
    rw [mul_assoc (cmpAQ c1 c2 c3 c4 * Λ ^ 3)]
    exact h
  have hQ0 : 0 ≤ cmpAQ c1 c2 c3 c4 := by
    unfold cmpAQ
    linarith only [hc10, hc20, hc30, hc40]
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hfinal := stage3_compare_final (d := d) s (U := U) (D := T) (K := K) (Hs := Hs)
    hUo hTo hTU hKm hHsm (A := A) (σ := σ) (a := a) (Vt := Vt) (F := F) (Ψ := Ψ) (Ψs := Ψs)
    (vt := vt) (DΨ := DΨ) (DΨs := DΨs) (Dvt := Dvt) hΨ hΨs hsolD hsolU ha0 hFw hvt
    (by
      refine stage3_isW10pIn_congr hvtT (ae_of_all _ fun x => rfl) (ae_of_all _ fun x => rfl))
    hvtoff hvtK hCf0 hvtb (J := J) (T3 := T3) Gc (fun k => cellCenter p n z k)
    (H := p.rShifted (n + 1)) (ae_of_all _ fun y => by
      have h := cmpA_integrand s (A y) σ (F y) (Tf y + Rr y + e y)
        (fun k => cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k) y)
        (fun k => Du k y) (fun k => cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))
        (fun k => q k y) (fun k hk h0 => by
          have hy : y ∈ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) := by
            by_contra hy
            exact h0 (D.weight_zero _ (by linarith only [hH]) hy)
          exact D.flux_eq k (mem_cmpAS.mp hk) y hy)
      rw [← hsplit y, ← hRfP y] at h
      exact h)
    hcube2
    (fun k hk => by
      have hQk := Foundations.PoincareForms.isOpenBoundedConvexDomain_cube (cellCenter p n z k)
        (2 * p.rShifted (n + 1))
      have hfin : IsFiniteMeasure
          (volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))) :=
        hQk.isFiniteMeasure_volumeOn
      exact D.weight_memLp (fun i => (D.flux_memLp (mem_cmpAS.mp hk) i).sub
        (memLp_const ((σ • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) i))) U)
    (fun k _ x hx => by
      simp only [hGc, D.weight_zero _ (by linarith only [hH] :
        1.4 * p.rShifted (n + 1) ≤ 2 * p.rShifted (n + 1)) hx, zero_smul])
    (hmono hJ2 hKU) (hmono hT32 hKU) (ρ1 := ρ1) (ρ2 := ρ2) (Fc := Fc) hJb hT3b hρ10 hρ20 hflux
    hFc0 (fun i => (hDΨ i).sub (hDΨs i))
    (stage3_integrableOn_vecDot (hAm fun i => (hDΨ i).sub (hDΨs i))
      fun i => (hDΨ i).sub (hDΨs i))
    (hco.coercive.mono fun x hx => by
      have h := hx (DΨ x - DΨs x)
      rw [vecDot_comm]
      exact le_trans (mul_nonneg hμ.le (vecNormSq_nonneg _)) h)
    (hnearK.mono fun x hx => by
      have h := hx.1 (DΨ x - DΨs x)
      rw [vecDot_comm (matVecMul (A x) _)]
      linarith only [h])
    (hnearH.mono fun x hx => by
      have h := hx.1 (DΨ x - DΨs x)
      rw [vecDot_comm (matVecMul (A x) _)]
      linarith only [h])
    (f := f) (M := M) (E1 := Rf) (E2 := Tf) (E3 := Rr) (E4 := e) hf
    (fun i => (hVt2 i).add (hDΨ i)) hM2 (hmono hRf2 hSU) (hmono hTf2 hSU) (hmono hRr2 hSU)
    (hmono he2 hSU)
    (by
      filter_upwards [ae_restrict_of_ae hf0, ae_restrict_mem (hUm.diff hSm')] with x h1 h2
      exact h1 (by
        by_contra h
        exact h2.2 ⟨h2.1, h⟩))
    (ae_of_all _ fun y => by
      have h := hsplit y
      have h' : Vt y + DΨ y = Vt y + DΨs y + (DΨ y - DΨs y) := by abel
      rw [h', h, hMP y, hRfP y]
      abel)
    (ε1 := c1 * (t * N)) (ε2 := c2 * (t * N)) (ε3 := c3 * (1 + n) * (t * N))
    (ε4 := Λ ^ 2 * (t * N)) (hrfb _ hSU hSm') (hTb' _ hSU) (hRb _ hSU hSm')
    (heb _ hSU hSm' hdisH)
    (fun k => cmpCellWeight kit.partition (p.rShifted (n + 1)) (cellCenter p n z k)) Du Duj
    (fun k => cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) Y (fun _ => rfl)
    (fun k hk => hlin k (mem_cmpAS.mp hk))
    (fun k _ x hx => D.weight_zero _ (by linarith only [hH]) hx)
    (fun k hk j => hY k (mem_cmpAS.mp hk) j)
    (fun _ _ => (Foundations.PoincareForms.isOpen_cube _ _).measurableSet) hYint
    (Aconst := cmpAQ c1 c2 c3 c4 * Λ ^ 3) (Cinc := Cinc) (N := N) (l := l) (dnu := dnu)
    (r := p.S.r n) (τ := p.K.tau p.α) hr0 (mul_nonneg hQ0 (pow_nonneg hΛ0 3)) hbudget hfN
    hl hdnu (cmpA_closing hr1 hτ hδ hΛ0 hΛr hQ)
  exact hfinal

end IsotropicDrift.UpdateCompareA
