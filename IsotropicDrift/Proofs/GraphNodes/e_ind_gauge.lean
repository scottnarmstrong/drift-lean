/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import Mathlib.Analysis.Matrix.Order
import IsotropicDrift.Foundations.SobolevAdapt.Ellipticity

/-!
# Graph node `e.ind.gauge`

Section 3: with `a_n = ρ_n a - h_n` and `d_n = aᵗ∇ρ_n + ρ_n b - ∇·h_n`, one has
`s_{a_n} = ρ_n s ≥ ρ_n Id`, and `d_n = e_n + ρ_n (b - b_{m_n})`, where the residual `e_n` is
computed with the truncation `b_{m_n}`.

The distributional identity `e.ind.gauge` itself and `∇·(aᵗ∇ρ + ρ b) = ∇·d` are
`Foundations.gauge_weak_identity` and `Foundations.gauge_drift_divergence` (`l.gauge`(i)).
-/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped MatrixOrder

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Construction

variable {d : ℕ}

/-- `s_{ρa - h} = ρ s_a` for a skew-symmetric `h`. -/
theorem graphNode_symmPart_gaugedCoeff {a h : Vec d → Mat d} {ρ : Vec d → ℝ} {x : Vec d}
    (hh : (h x)ᵀ = -h x) :
    symmPart (gaugedCoeff a ρ h x) = ρ x • symmPart (a x) := by
  ext i j
  have hij := congr_fun (congr_fun hh i) j
  change h x j i = -h x i j at hij
  simp only [gaugedCoeff, symmPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hij]
  ring

/-- `s_{a_n} = ρ s ≥ ρ Id` at a point where `s ≥ Id`, `ρ ≥ 0` and `h` is skew-symmetric. -/
theorem graphNode_smul_one_le_symmPart_gaugedCoeff {a h : Vec d → Mat d} {ρ : Vec d → ℝ}
    {x : Vec d} (hh : (h x)ᵀ = -h x) (hρ : 0 ≤ ρ x) (hs : 1 ≤ symmPart (a x)) :
    ρ x • (1 : Mat d) ≤ symmPart (gaugedCoeff a ρ h x) := by
  rw [graphNode_symmPart_gaugedCoeff hh, Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp hs).smul hρ

/-- `d = e + ρ (b - b_m)`: the drift is the residual of the truncation `b_m` plus
`ρ (b - b_m)`. -/
theorem graphNode_gaugedDrift_eq_add (a : Vec d → Mat d) (b bm : Vec d → Vec d)
    (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d) (x : Vec d) :
    gaugedDrift a b ρ Dρ Dh x = gaugedDrift a bm ρ Dρ Dh x + ρ x • (b x - bm x) := by
  funext j
  simp only [gaugedDrift, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- **`e.ind.gauge`** (Section 3) at stage `n`, under (H3) of `𝒮(n)`: almost
everywhere, `s_{a_n} = ρ_n s ≥ ρ_n Id`, and for the full drift `b`,
`d_n = e_n + ρ_n (b - b_{m_n})`. -/
theorem graphNode_e_ind_gauge {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hS : InductionHypothesis p kit P X run n) (hLam : 1 ≤ p.Lam) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (b : Vec d → Vec d) :
    let st := run.state n ω
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      symmPart (st.coeff ω x) = st.fields.rho x • symmPart (ω.a x) ∧
        st.fields.rho x • (1 : Mat d) ≤ symmPart (st.coeff ω x) ∧
        gaugedDrift ω.a b st.fields.rho st.fields.drho st.fields.dh x =
          st.residual ω (p.S.m n) x + st.fields.rho x • (b x - ω.b (p.S.m n) x) := by
  intro st
  have h3 := hS.h3 ω hω
  have hpos := h3.2.2.1
  have hskew := h3.2.2.2.1
  filter_upwards [hω.2.1] with x hx
  have hell : IsEllipticMatrix 1 p.Lam (ω.a x) :=
    ⟨zero_lt_one, hLam, fun ξ => by rw [one_mul]; exact (hx ξ).1, fun ξ => (hx ξ).2⟩
  have hman := (Foundations.SobolevAdapt.isManuscriptEllipticMatrix_iff zero_lt_one hLam).mpr hell
  have hs : 1 ≤ symmPart (ω.a x) := by
    rw [Matrix.le_iff]
    have h := hman.1
    rwa [one_smul] at h
  exact ⟨graphNode_symmPart_gaugedCoeff (hskew x),
    graphNode_smul_one_le_symmPart_gaugedCoeff (hskew x) (hpos x).le hs,
    graphNode_gaugedDrift_eq_add _ _ _ _ _ _ _⟩

end IsotropicDrift.GraphNodes

end
