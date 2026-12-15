/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Proofs.LocalFactor.Ball
import IsotropicDrift.Proofs.LocalFactor.Stages
import IsotropicDrift.Proofs.LocalFactor.Boundary
import IsotropicDrift.Proofs.LocalFactor.Coefficient
import IsotropicDrift.Foundations.MainDeduction.Stage
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The equation of the limit density on the unit balls (Section 15)

At one realization, if `ρ_n → ρ̄ g` locally uniformly and the residual bounds of
`t.structure`(ii) hold with `B_* = ∅` at all large scales, then `g` is on every `B_{√d}(z)` an
`H¹` weak solution of `∇·(aᵗ∇g + g b) = 0`. The residual bound at the scales `m → ∞`,
`n = n(m)`, gives the decay of the residuals of stage `n(m)` in `L²` near the ball; the limit
passage is `localFactor_equation_of_stages`.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.StructureIV

open Foundations Foundations.RoughDrift IsotropicDrift.LocalFactor

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
  {p : ConstructionParams d} {kit : Kit d} {run : Run d}

/-- The stage index `n(m)` tends to infinity. -/
theorem iv_tendsto_stage (S : ScaleParameters p.K p.α) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun k => S.stage (m k)) atTop atTop := by
  refine tendsto_atTop.mpr fun j => ?_
  obtain ⟨R₀, hR₀⟩ := MainDeduction.stage_bounds S
  have hτ : p.K.tau p.α < 1 := p.K.tau_bounds.1.trans_lt (by norm_num)
  have hc : 0 < 1 - p.K.tau p.α / 4 := by linarith only [hτ]
  have h3 : Tendsto (fun k => (3 : ℝ) ^ (m k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).comp hm
  have hlin : Tendsto (fun k => (1 - p.K.tau p.α / 4) * (m k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop hc
  filter_upwards [h3.eventually_ge_atTop R₀, hlin.eventually_ge_atTop (S.m j : ℝ)]
    with k hk hk'
  exact (hR₀ (m k) hk).2.1 j hk'

/-- **The equation of the limit on one ball** (Section 15). -/
theorem iv_local_solution (hd : 3 ≤ d) (hrun : IsRun p kit P X run)
    (hI : ∀ n, InductionHypothesis p kit P X run n) {R : Realization d}
    (hR : InRealizationSpace p.Lam R) {c : ℝ} (hc : c ≤ 1 / 2)
    (hnear : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (R.a x - 1) ξ) ≤ c * vecEuclideanNorm ξ)
    {b : Vec d → Vec d}
    (hb : ∀ s : Set (Vec d), Bornology.IsBounded s →
      ∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict s))
    {X₀ CB : ℝ}
    (hbounds : ∀ m : ℕ, 1 ≤ m → X₀ ≤ (3 : ℝ) ^ m →
      StructureBounds p.S CB R.a b (p.S.stage m) (run.sigma (p.S.stage m))
        (run.state (p.S.stage m) R).fields.rho (run.state (p.S.stage m) R).fields.drho
        (run.state (p.S.stage m) R).fields.h (run.state (p.S.stage m) R).fields.dh
        (run.state (p.S.stage m) R).labels m ∅)
    {ρbar : ℝ} (hρbar : ρbar ≠ 0) {g : Vec d → ℝ} (hg : Continuous g)
    (hlim : TendstoLocallyUniformly (fun n => (run.state n R).fields.rho)
      (fun x => ρbar * g x) atTop)
    (z : Vec d) :
    ∃ v : H1Function (eBall z (Real.sqrt d)),
      v.toFun = g ∧ IsWeakAdjointSol R.a b (eBall z (Real.sqrt d)) v := by
  have hr := localFactor_radius_pos hd
  have hr2 : (0 : ℝ) < 2 * Real.sqrt d := mul_pos two_pos hr
  have hUb : Bornology.IsBounded (eBall z (2 * Real.sqrt d)) :=
    localFactor_isBounded_eBall z hr2
  -- scales above the minimal scale
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt X₀
  let m : ℕ → ℕ := fun k => m₀ + k + 1
  let N : ℕ → ℕ := fun k => p.S.stage (m k)
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ m₀ + k + 1 by omega) tendsto_id
  have hN : Tendsto N atTop atTop := iv_tendsto_stage p.S hm
  have hX (k : ℕ) : X₀ ≤ (3 : ℝ) ^ (m k) := by
    refine hm₀.le.trans ?_
    have h1 : m₀ ≤ 3 ^ (m k) :=
      (show m₀ ≤ m₀ + k + 1 by omega).trans (Nat.lt_pow_self (by norm_num)).le
    exact_mod_cast h1
  let st : ℕ → State d := fun k => run.state (N k) R
  have hrep (k : ℕ) := (hrun.representative (N k) R).1
  have h3 (k : ℕ) := (hI (N k)).h3 _ hR
  have hs (k : ℕ) : StructureBounds p.S CB R.a b (N k) (run.sigma (N k))
      (st k).fields.rho (st k).fields.drho (st k).fields.h (st k).fields.dh (st k).labels
      (m k) ∅ := hbounds (m k) (show 1 ≤ m₀ + k + 1 by omega) (hX k)
  -- coefficient and drift near the ball
  have hne := ae_restrict_of_ae (s := eBall z (2 * Real.sqrt d)) hnear
  have ham : AEStronglyMeasurable R.a volume := hR.1
  have hbB := hb _ hUb
  -- uniform convergence near the ball
  have huni : TendstoUniformlyOn (fun k => (st k).fields.rho) (fun x => ρbar * g x) atTop
      (eBall z (2 * Real.sqrt d)) := by
    have h : TendstoUniformlyOn (fun n => (run.state n R).fields.rho)
        (fun x => ρbar * g x) atTop (closure (eBall z (2 * Real.sqrt d))) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        hUb.isCompact_closure).mp hlim.tendstoLocallyUniformlyOn
    intro u hu
    exact hN.eventually ((h.mono subset_closure) u hu)
  have hρlim : Continuous (fun x => ρbar * g x) := continuous_const.mul hg
  obtain ⟨M, hM⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hρlim.continuousOn
  have hbdd : ∀ᶠ k in atTop, ∀ x ∈ eBall z (2 * Real.sqrt d),
      0 < (st k).fields.rho x ∧ (st k).fields.rho x ≤ M + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni 1 one_pos] with k hk x hx
    refine ⟨(h3 k).2.2.1 x, ?_⟩
    have h1 := hk x hx
    rw [dist_comm, Real.dist_eq, abs_lt] at h1
    have h2 := (le_abs_self _).trans (hM x (subset_closure hx))
    linarith only [h1.2, h2]
  have hp : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hmeas (k : ℕ) : AEStronglyMeasurable (fun x => vecEuclideanNorm
      (gaugedDrift R.a b (st k).fields.rho (st k).fields.drho (st k).fields.dh x))
      (volume.restrict (eBall z (2 * Real.sqrt d))) := by
    have : IsFiniteMeasure (volumeOn (eBall z (2 * Real.sqrt d))) :=
      isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
    have hac := localFactor_isBoundedCoercive hc ham.restrict hne
    have hflux := memVectorL2On_matVecMul_transpose hac
      (G := (st k).fields.drho) fun i => (((hrep k).2.2.2.2 _ hUb).1 i).mono_exponent hp
    have hG : AEStronglyMeasurable
        (gaugedDrift R.a b (st k).fields.rho (st k).fields.drho (st k).fields.dh)
        (volume.restrict (eBall z (2 * Real.sqrt d))) := by
      refine (aemeasurable_pi_iff.mpr fun j => ?_).aestronglyMeasurable
      have h1 := (hflux j).aestronglyMeasurable.aemeasurable
      have h2 : AEMeasurable (fun x => (st k).fields.rho x * b x j)
          (volume.restrict (eBall z (2 * Real.sqrt d))) :=
        (hrep k).1.measurable.aemeasurable.mul (hbB j).aestronglyMeasurable.aemeasurable
      have h4 : AEMeasurable (fun x => ∑ i, (st k).fields.dh i j x i)
          (volume.restrict (eBall z (2 * Real.sqrt d))) :=
        Finset.aemeasurable_fun_sum _ fun i _ =>
          (((hrep k).2.2.2.2 _ hUb).2 i j i).aestronglyMeasurable.aemeasurable
      exact (h1.add h2).sub h4
    exact continuous_vecEuclideanNorm.comp_aestronglyMeasurable hG
  have herr := localFactor_residual_tendsto hd z p.S CB hc hne m N hm
    (fun k => run.sigma (N k)) (fun k => (st k).fields.rho) (fun k => (st k).fields.drho)
    (fun k => (st k).fields.h) (fun k => (st k).fields.dh) (fun k => (st k).labels) hs
    (fun k => (h3 k).2.2.2.1) (M + 1) hbdd hmeas
  obtain ⟨v, hv, hsol⟩ := localFactor_equation_of_stages hd z hc ham.restrict hne hbB
    (fun k => (st k).fields.rho) (fun k => (st k).fields.drho) (fun k => (st k).fields.h)
    (fun k => (st k).fields.dh) (fun k => (hrep k).1) (fun k => (hrep k).2.2.1)
    (fun k => (hrep k).2.2.2.1) (fun k => (hrep k).2.2.2.2) (fun k => (h3 k).2.2.2.1)
    _ hρlim huni herr
  refine ⟨ρbar⁻¹ • v + (0 : ℝ) • v, ?_, localFactor_adjointSol_lincomb hsol hsol ρbar⁻¹ 0⟩
  funext x
  change ρbar⁻¹ * v x + 0 * v x = g x
  rw [show v x = ρbar * g x from congrFun hv x, zero_mul, add_zero,
    inv_mul_cancel_left₀ hρbar]

end IsotropicDrift.Construction.StructureIV

end
