/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Proofs.InstallProfile.LocalCore
import IsotropicDrift.Proofs.InstallProfile.Norms
import IsotropicDrift.Proofs.InstallProfile.Profile
import IsotropicDrift.Proofs.InstallProfile.Tools
import IsotropicDrift.Proofs.UnitA.Coefficient
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Foundations.RoughDrift.Coefficients
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# The local current bounds at one realization

Assembles `e.rep.local` (Section 13) for one admitted group at one
realization: the unit-trace solution is turned into an `H¹` function on `B_{4ℓ}(z)`, the force
`F = θ_γ e'_t` vanishes on `𝒲_4` by (T3), and the force term is bounded by (T2).
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- **`e.rep.local` for one admitted group** (Section 13). The constants
depend on `d` and the bound `A₀` of the oscillation of the solution on `B_{4ℓ}(z)`; the
constants `κg` are those of `t.gradient`. -/
theorem installProfile_instance (hd : 3 ≤ d) (A₀ : ℝ) (hA₀ : 0 ≤ A₀) :
    ∃ (C : ℝ) (κg : KitConstants d), 1 ≤ C ∧ ∀ (c : RepairCtx d), κg.Standing c.p →
      c.p.K.cEff ≤ 1 / 8 → 2 ≤ c.p.K.cShell → ∀ (n : ℕ), 8 ≤ n →
      IsIncreasingPairBalls c.p n (dilatedBalls c.p n (c.nextLabels n) 4)
        (dilatedBalls c.p n (c.nextLabels n) 5) →
      dilatedSet c.p n (c.nextLabels n) 4 = dilatedSet c.p n (c.st n).labels 4 →
      dilatedSet c.p n (c.nextLabels n) 4 ⊆ dilatedSet c.p n (c.nextLabels n) 5 →
      dilatedSet c.p n (c.nextLabels n) 4 ⊆ oldObstacle c.p (c.st n).labels →
      ∀ γ ∈ c.admitted n, 0 < γ.radius → Continuous (c.theta n γ) →
        (∀ x, |c.theta n γ x| ≤ 1) → γ.ancestry.Finite → (groupCores γ).Finite →
        (groupCores γ).ncard ≤ c.p.capW0 n →
        (2 * c.p.K.cShell) ^ c.p.capW0 n ≤ c.p.S.r n ^ (0.0005 * c.p.K.tau c.p.α) →
        (∀ α ∈ γ.ancestry, 0 < α.radius ∧ cRad d * α.radius ≤
          c.p.S.r n ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r (n + 1) / 400) →
        (∀ α ∈ γ.ancestry, tsupport (c.phi n α) ⊆
          closedEBall α.center (3.96 * (cRad d * α.radius))) →
        (∀ co ∈ groupCores γ, 0 ≤ co.radius) →
      AEStronglyMeasurable c.ω.a volume →
      (∀ᵐ y ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
        vecNormSq ξ ≤ vecDot ξ (matVecMul (c.ω.a y) ξ)) →
      (∀ᵐ y ∂(volume : Measure (Vec d)), OpNormLe (c.ω.a y - 1) (1 / 4)) →
      (∀ K : Set (Vec d), IsCompact K → ∀ i : Fin d,
        MemLp (fun x => c.ω.b (c.p.S.m (n + 1)) x i) (2 * d : ℕ) (volume.restrict K)) →
      (c.upd n).IsRepresentative → (∀ x, 0 < (c.upd n).rho x) →
      (∀ x, ((c.upd n).h x).transpose = -(c.upd n).h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ dilatedSet c.p n (c.st n).labels 4 →
        OpNormLe (c.aNew n x - 1) (2 * c.p.K.cEff)) →
      ∀ w : InstallWitness d, c.IsUnitSolution n γ w.u w.du →
      ∀ (z : Vec d) (ℓ : ℝ), 0 < ℓ →
        (∀ α ∈ γ.ancestry,
          16 * ℓ ≤ vecEuclideanNorm (z - α.center) - 1.05 * α.radius) →
        eBall z (4 * ℓ) ⊆ repairBall γ → eBall z (4 * ℓ) ⊆ coreExterior γ →
        0 ≤ c.profile n γ z →
        (∀ x ∈ eBall z (4 * ℓ), |w.u x - 1| ≤ A₀ * c.profile n γ z) →
        (∀ x ∈ eBall z (4 * ℓ), |w.u x| ≤ (2 * c.p.K.cShell) ^ (groupCores γ).ncard) →
        ∀ ξ : Vec d → ℝ, EucLip ((0.18 * ℓ)⁻¹) ξ → (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) →
          tsupport ξ ⊆ eBall z (4 * ℓ) → (∀ x ∈ eBall z (2 * ℓ), ξ x = 1) →
          (∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ (0.18 * ℓ)⁻¹) →
          (∀ᵐ x ∂(volume : Measure (Vec d)),
            x ∈ dilatedSet c.p n (c.nextLabels n) 4 → classicalGradient ξ x = 0) →
          ENNReal.ofReal ℓ * vecAvgLpNorm 2 (eBall z (2 * ℓ))
              (vecIndicator (dilatedSet c.p n (c.nextLabels n) 4)ᶜ (c.current n γ w)) ≤
            ENNReal.ofReal (C * c.profile n γ z) ∧
          ENNReal.ofReal ℓ * vecAvgLpNorm (2 * d : ℕ) (eBall z ℓ)
              (vecIndicator (dilatedSet c.p n (c.nextLabels n) 5)ᶜ (c.current n γ w)) ≤
            ENNReal.ofReal (C * 2 ^ (κg.C * ((n : ℝ) + 10) ^ 2) * c.profile n γ z) := by
  obtain ⟨C, κg, hC, hcore⟩ := installProfile_local_core hd A₀
    (2 * d * (3 / 2) ^ (d - 2)) hA₀ (by positivity)
  refine ⟨C, κg, hC, ?_⟩
  intro c hstd hcEff hcS n hn hpair hnext4 h45 h4K γ hγ hR hθc hθ1 hfin hcfin hncard hcap hαs
    hsupp hcor ham hacoer haclose hb hrep hρpos hskew hnearI w huSol z ℓ hℓ hdist hUW hext hPz
    hosc habsu ξ hlip hrange hξsU hξ2 hgradb hξW
  let U := eBall z (4 * ℓ)
  have h4 : 0 < 4 * ℓ := by positivity
  have hU : IsOpen U := HarnackCore.isOpen_eBall z h4
  have hUt : volume U ≠ ⊤ := installProfile_volume_eBall_ne_top z h4
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hH1 : 1 ≤ 2 * c.p.K.cShell := by linarith only [hcS]
  have hWb : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := z) (r := 4 * ℓ)).subset fun x hx => ?_
    have h : vecEuclideanNorm (x - z) < 4 * ℓ := hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans h.le
  have haU : AEStronglyMeasurable (c.aNew n) (volume.restrict U) :=
    unit_coeff_aestronglyMeasurable ham hrep
  have haM := unit_coeff_bound (ω := c.ω) (F := c.upd n) hrep (δ := 1 / 4) (by norm_num)
    haclose hWb hU.measurableSet
  have haco := unit_coeff_coercive (ω := c.ω) (F := c.upd n) hrep hρpos hskew hacoer hWb
    hU.measurableSet
  have heF (i : Fin d) : MemLp (fun x => c.eNew n x i) (2 * d : ℕ) (volume.restrict U) :=
    unit_residual_memLp ham hrep (δ := 1 / 4) (by norm_num) (by norm_num) haclose _
      hb hWb hU.measurableSet i
  -- the solution as an `H¹` function on `B_{4ℓ}(z)`
  obtain ⟨⟨v, hvu, hvg⟩, hweq⟩ := huSol
  have hWopen : IsOpen (repairBall γ) :=
    HarnackCore.isOpen_eBall _ (mul_pos two_pos hR)
  have : IsFiniteMeasure (volumeOn (repairBall γ)) :=
    isFiniteMeasure_restrict.mpr
      (installProfile_volume_eBall_ne_top γ.center (mul_pos two_pos hR))
  let W1 : H1Function (repairBall γ) := H1Function.const 1 + v.toH1Function
  let u1 : H1Function U := (W1.toW1pFunction.restrict hU hUW).toH1Function
  have hu1 (x : Vec d) (hx : x ∈ U) : u1 x = w.u x := (hvu x (hUW hx)).symm
  have hu1g (x : Vec d) : u1.grad x = v.grad x := by
    change 0 + v.grad x = v.grad x
    exact zero_add _
  have hdu : ∀ᵐ x ∂volume.restrict U, u1.grad x = w.du x := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hUW) hvg] with x hx
    rw [hu1g, hx]
  let F : Vec d → Vec d := fun x => c.theta n γ x • c.eNew n x
  have huFeq : ∀ᵐ x ∂volume.restrict U, u1 x • F x = w.u x • F x :=
    ae_restrict_of_forall_mem hU.measurableSet fun x hx => by rw [hu1 x hx]
  have hFmem (i : Fin d) : MemLp (fun x => F x i) (2 * d : ℕ) (volume.restrict U) := by
    refine (heF i).of_le_mul (c := 1)
      (hθc.aestronglyMeasurable.restrict.mul (heF i).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    change ‖c.theta n γ x * c.eNew n x i‖ ≤ 1 * ‖c.eNew n x i‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hθ1 x) (norm_nonneg _)
  have huF : VecMemLp (2 * d : ℕ) U (fun x => u1 x • F x) := by
    intro i
    refine (hFmem i).of_le_mul (c := (2 * c.p.K.cShell) ^ (groupCores γ).ncard)
      (u1.memL2.aestronglyMeasurable.mul (hFmem i).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_
    change ‖u1 x * F x i‖ ≤ _
    rw [norm_mul, hu1 x hx]
    exact mul_le_mul_of_nonneg_right (habsu x hx) (norm_nonneg _)
  -- the equation on `B_{4ℓ}(z)`
  have hbc := RoughDrift.isBoundedCoercive_of haU haM.choose_spec haco.choose_spec.2
  have hJL2 : MemVectorL2On U
      (fun x => matVecMul (c.aNew n x).transpose (u1.grad x) + u1 x • F x) := by
    intro i
    refine (RoughDrift.memVectorL2On_matVecMul_transpose hbc u1.gradMemL2 i).add
      ((huF i).mono_exponent ?_)
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hcurr : ∀ᵐ x ∂volume.restrict U,
      matVecMul (c.aNew n x).transpose (u1.grad x) + u1 x • F x = c.current n γ w x := by
    filter_upwards [hdu, huFeq] with x h1 h2
    rw [h1, h2]
    simp only [RepairCtx.current, F, smul_smul]
  have heq : ∀ φ : H10Function U, ∫ x in U,
      vecDot (matVecMul (c.aNew n x).transpose (u1.grad x) + u1 x • F x) (φ.grad x) = 0 := by
    have hJw : MemVectorL2On U (c.current n γ w) := fun i =>
      (hJL2 i).ae_eq (hcurr.mono fun x hx => congrFun hx i)
    intro φ
    refine (integral_congr_ae (hcurr.mono fun x hx => ?_)).trans
      (installProfile_flux_test hUW hJw (fun ψ => (hweq ψ).2) φ)
    change vecDot _ (φ.grad x) = vecDot _ (φ.grad x)
    rw [hx]
  -- `F` vanishes on `𝒲_4`
  have hF0 : ∀ᵐ x ∂volume.restrict U,
      x ∈ ballsSet (dilatedBalls c.p n (c.nextLabels n) 4) → F x = 0 := by
    have hT3 : ∀ᵐ x ∂(volume.restrict (coreExterior γ ∩ oldObstacle c.p (c.st n).labels)),
        F x = 0 := hγ.2.2.2.2.1
    have hmeas : MeasurableSet (ballsSet (dilatedBalls c.p n (c.nextLabels n) 4)) := by
      change MeasurableSet (dilatedSet c.p n (c.nextLabels n) 4)
      rw [dilatedSet_eq_wSet]
      exact (wSet_open n _ _).measurableSet
    have hsub : U ∩ ballsSet (dilatedBalls c.p n (c.nextLabels n) 4) ⊆
        coreExterior γ ∩ oldObstacle c.p (c.st n).labels :=
      fun x hx => ⟨hext hx.1, h4K hx.2⟩
    have h := (ae_restrict_iff' (hU.measurableSet.inter hmeas)).mp
      (ae_mono (Measure.restrict_mono_set volume hsub) hT3)
    refine (ae_restrict_iff' hU.measurableSet).mpr (h.mono fun x hx hxU hxS => ?_)
    exact hx ⟨hxU, hxS⟩
  -- the force term
  have hforce : ENNReal.ofReal ℓ * avgLpNorm (2 * d : ℕ) U
      (fun x => vecEuclideanNorm (u1 x • F x)) ≤
      ENNReal.ofReal (2 * d * (3 / 2) ^ (d - 2) * c.profile n γ z) := by
    have hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (u1 x • F x))
        (volume.restrict U) :=
      (GradMemLpOn.memLp_vecEuclideanNorm
        (show GradMemLpOn U (2 * d : ℕ) (fun x => u1 x • F x) from huF)).aestronglyMeasurable
    have habs1 (x : Vec d) (hx : x ∈ U) :
        |u1 x| ≤ (2 * c.p.K.cShell) ^ (groupCores γ).ncard := by
      rw [hu1 x hx]
      exact habsu x hx
    exact installProfile_force_bound c hd n hcfin hfin hH1 hcor hncard hcap
      hαs hℓ hdist
      hsupp hγ.2.2.2.1 hext (u := fun x => u1 x) habs1 hm
  -- conclusion
  have hnearU : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ ballsSet (dilatedBalls c.p n (c.nextLabels n) 4) →
        OpNormLe (c.aNew n x - 1) (2 * c.p.K.cEff) := by
    filter_upwards [hnearI] with x hx h
    have h' : x ∉ dilatedSet c.p n (c.st n).labels 4 := hnext4 ▸ h
    exact hx h'
  have hmeas (i : Fin 8) : MeasurableSet (ballsSet (dilatedBalls c.p n (c.nextLabels n) i)) := by
    change MeasurableSet (dilatedSet c.p n (c.nextLabels n) i)
    rw [dilatedSet_eq_wSet]
    exact (wSet_open n _ _).measurableSet
  have hmain := hcore c.p hstd hcEff n
    (dilatedBalls c.p n (c.nextLabels n) 4) (dilatedBalls c.p n (c.nextLabels n) 5) hpair h45
    (hmeas 4) (hmeas 5) z ℓ hℓ (c.aNew n) F u1 haU ⟨haM.choose, haM.choose_spec⟩ haco
    hnearU hF0 huF heq ξ hlip hrange hξsU hξ2 hgradb hξW (c.profile n γ z) hPz
    (fun x hx => by rw [hu1 x hx]; exact hosc x hx) hforce
  have hcongr (S : Set (Vec d)) (B : Set (Vec d)) (hB : B ⊆ U) (q : ℝ≥0∞) :
      vecAvgLpNorm q B (vecIndicator S
          (fun x => matVecMul (c.aNew n x).transpose (u1.grad x) + u1 x • F x)) =
        vecAvgLpNorm q B (vecIndicator S (c.current n γ w)) := by
    refine eLpNorm_congr_ae (Measure.ae_smul_measure ?_ _)
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hB) hcurr] with x hx
    simp only [vecIndicator, hx]
  rw [hcongr _ _ (HarnackCore.eBall_mono_radius z (by linarith only [hℓ])),
    hcongr _ _ (HarnackCore.eBall_mono_radius z (by linarith only [hℓ]))] at hmain
  exact hmain

end IsotropicDrift.Construction

end
