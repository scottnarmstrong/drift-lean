/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import PDEFoundation.Sobolev.W1p.Local
public import IsotropicDrift.Foundations.Gauge.LocalData
public import Mathlib.Analysis.Matrix.Order
import PDEFoundation.Ambient.CoefficientField
import IsotropicDrift.Foundations.Gauge.Identity
import IsotropicDrift.Foundations.Gauge.Divergence
import IsotropicDrift.Proofs.GraphNodes.e_ind_gauge

/-!
# Graph node `e.ind.gauge`: the identity at stage `n`

Section 3: under (H3) of `𝒮(n)`, for the stage-`n` state, a drift
`b ∈ L^{2d}_loc` and every `u ∈ H¹_loc(ℝ^d)`, in the sense of distributions

`ρ_n (-∇·(a∇u) + b·∇u) = -∇·(a_n ∇u) + d_n·∇u`

tested against `ρ_n φ`, with `a_n = ρ_n a - h_n` and `d_n = aᵗ∇ρ_n + ρ_n b - ∇·h_n`; also
`s_{a_n} = ρ_n s ≥ ρ_n Id`, `d_n = e_n + ρ_n (b - b_{m_n})` and
`∇·(aᵗ∇ρ_n + ρ_n b) = ∇·d_n`.
-/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped ENNReal MatrixOrder

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction IsotropicDrift.Foundations

variable {d : ℕ}

/-- **`e.ind.gauge`** (Section 3) at stage `n`, under (H3) of `𝒮(n)`, for every
realization, every drift `b ∈ L^{2d}_loc`, every `u ∈ H¹_loc(ℝ^d)` and every test function
`φ`: the weak identity (the left side is `∫ a∇u·∇(ρ_n φ) + ρ_n φ b·∇u`), the coefficient and
drift identities, and the divergence identity. -/
theorem graphNodeB_e_ind_gauge (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hS : InductionHypothesis p kit P X run n) (hLam : 1 ≤ p.Lam)
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) {b : Vec d → Vec d}
    (hb : ∀ i, MemLpLocOn univ (ENNReal.ofReal (2 * d)) (fun x => b x i)) :
    let st := run.state n ω
    let ρ := st.fields.rho
    let Dρ := st.fields.drho
    let dn := gaugedDrift ω.a b ρ Dρ st.fields.dh
    (∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsW1pLocWithGrad 2 u Du →
      ∀ φ : WeakTestFunction (univ : Set (Vec d)),
        let P' := fun (x : Vec d) (i : Fin d) => φ.toFun x * Dρ x i + ρ x * φ.partialDeriv i x
        (∫ x, vecDot (matVecMul (ω.a x) (Du x)) (P' x) +
            vecDot (fun j => ρ x * φ.toFun x * b x j) (Du x)) =
          ∫ x, vecDot (matVecMul (st.coeff ω x) (Du x)) (fun i => φ.partialDeriv i x) +
            vecDot (fun j => φ.toFun x * dn x j) (Du x)) ∧
      (∀ᵐ x ∂(volume : Measure (Vec d)),
        symmPart (st.coeff ω x) = ρ x • symmPart (ω.a x) ∧
          ρ x • (1 : Mat d) ≤ symmPart (st.coeff ω x) ∧
          dn x = st.residual ω (p.S.m n) x + ρ x • (b x - ω.b (p.S.m n) x)) ∧
      ∀ φ : WeakTestFunction (univ : Set (Vec d)),
        (∫ x, ∑ j, (matVecMul (ω.a x).transpose (Dρ x) j + ρ x * b x j) * φ.partialDeriv j x) =
          ∫ x, ∑ j, dn x j * φ.partialDeriv j x := by
  intro st ρ Dρ dn
  have h3 := hS.h3 ω hω
  have hρ := h3.1
  have hh := h3.2.1
  have hskew := h3.2.2.2.1
  have hp : ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    push_cast
    ring
  have hAmeas : AEStronglyMeasurable ω.a (volumeOn (univ : Set (Vec d))) := by
    simpa only [volumeOn, Measure.restrict_univ] using hω.1
  have ha : ∀ i j, AEStronglyMeasurable (fun x => ω.a x i j)
      (volumeOn (univ : Set (Vec d))) := fun i j => by
    have hc : Continuous (fun A : Mat d => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hc.comp_aestronglyMeasurable hAmeas
  have hM : ∀ᵐ x ∂volumeOn (univ : Set (Vec d)), ∀ z : Vec d,
      vecEuclideanNorm (matVecMul (ω.a x) z) ≤ p.Lam * vecEuclideanNorm z := by
    rw [volumeOn, Measure.restrict_univ]
    exact hω.2.1.mono fun x hx z => vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix
      ⟨zero_lt_one, hLam, fun ξ => by simpa only [one_mul] using (hx ξ).1,
        fun ξ => (hx ξ).2⟩ z
  have hρloc : W1pLoc univ (ENNReal.ofReal (2 * d)) ρ := hp ▸ hρ.1
  have hDρ : ∀ i, MemLpLocOn univ (ENNReal.ofReal (2 * d)) (fun x => Dρ x i) :=
    fun i K hK _ => hp ▸ hρ.2.2 K hK i
  have hhloc : ∀ i j, W1pLoc univ (ENNReal.ofReal (2 * d)) (fun x => st.fields.h x i j) :=
    fun i j => hp ▸ (hh i j).1
  have hDh : ∀ i j k, MemLpLocOn univ (ENNReal.ofReal (2 * d))
      (fun x => st.fields.dh i j x k) := fun i j k K hK _ => hp ▸ (hh i j).2.2 K hK k
  have hs : ∀ x ∈ (univ : Set (Vec d)), ∀ i j,
      st.fields.h x i j = -st.fields.h x j i := fun x _ i j => by
    have h := congrFun (congrFun (hskew x) j) i
    exact h
  refine ⟨fun u Du hu φ => ?_, ?_, fun φ => ?_⟩
  · intro P'
    have huloc : MemLpLocOn univ 2 u := by
      intro K hK _
      obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
      obtain ⟨v, hv⟩ := hu.1 (Metric.ball 0 (R + 1)) Metric.isOpen_ball
        (Metric.isBounded_ball.isCompact_closure) (subset_univ _)
      have hsub : K ⊆ Metric.ball (0 : Vec d) (R + 1) :=
        hR.trans (Metric.ball_subset_ball (by linarith only))
      exact ((v.memLp.ae_eq hv).mono_measure (Measure.restrict_mono hsub le_rfl))
    have h := Foundations.gauge_weak_identity hd isOpen_univ ha hM hρloc hρ.2.1 hDρ hb hhloc
      (fun i j => (hh i j).2.1) (fun i j => hDh i j i) hs hu.1 hu.2.1
      (fun i K hK _ => hu.2.2 K hK i) φ
    have h' := h.2.2.2.2.2
    rw [Measure.restrict_univ] at h'
    exact h'
  · have h := GraphNodes.graphNode_e_ind_gauge hS hLam hω b
    exact h
  · have h := (Foundations.gauge_drift_divergence hd isOpen_univ ha hM hρloc hDρ hb
      (fun i j => (hh i j).2.1) hDh hs φ).2.2
    rw [Measure.restrict_univ] at h
    exact h

end IsotropicDrift.GraphNodesB

end
