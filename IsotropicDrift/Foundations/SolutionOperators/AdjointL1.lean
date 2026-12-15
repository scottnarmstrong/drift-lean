/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Foundations.SolutionOperators.SobolevGraph
import IsotropicDrift.Foundations.SolutionOperators.AdjointStability
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Continuity of the local adjoint factor in L¹ diffusion data

The diffusion norm uses the finite array of matrix entries. With fixed
ellipticity and boundedness constants, L¹ convergence gives strong H¹
convergence of the unit-trace solutions by the subsequence criterion.
-/

public section

open PDE MeasureTheory Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.SolutionOperators

open RoughDrift

variable {d : ℕ} {U : Set (Vec d)} {κ M : ℝ}
  {c : CoeffField d} {cs : ℕ → CoeffField d} {e : Vec d → Vec d} {es : ℕ → Vec d → Vec d}

/-- Continuity for the diffusion topology in the local-factor argument of
Section 15, with the stronger H¹ conclusion. -/
theorem tendsto_adjointSol_of_L1 (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hκ : 0 < κ)
    (hc : IsBoundedCoercive c U κ M) (hcs : ∀ n, IsBoundedCoercive (cs n) U κ M)
    (he : MemDriftLpOn U e) (hes : ∀ n, MemDriftLpOn U (es n))
    (hcLim : Tendsto (fun n => eLpNorm (fun (x : Vec d) (i j : Fin d) => cs n x i j - c x i j)
      1 (volumeOn U)) atTop (𝓝 0))
    (heLim : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (es n x - e x))
      (driftExponent d) (volumeOn U)) atTop (𝓝 0))
    {v : H1Function U} {vs : ℕ → H1Function U}
    (htrace : ∃ w : H10Function U, (∀ᵐ x ∂volumeOn U, v.toFun x - 1 = w.toFun x) ∧
      ∀ᵐ x ∂volumeOn U, v.grad x = w.grad x)
    (htraces : ∀ n, ∃ w : H10Function U, (∀ᵐ x ∂volumeOn U, (vs n).toFun x - 1 = w.toFun x) ∧
      ∀ᵐ x ∂volumeOn U, (vs n).grad x = w.grad x)
    (hv : IsWeakAdjointSol c e U v) (hvs : ∀ n, IsWeakAdjointSol (cs n) (es n) U (vs n)) :
    Tendsto (fun n => sobolevClass (vs n)) atTop (𝓝 (sobolevClass v)) := by
  let a : ℕ → Vec d → Fin d → Fin d → ℝ := fun n x i j => cs n x i j
  let b : Vec d → Fin d → Fin d → ℝ := fun x i j => c x i j
  have hm : TendstoInMeasure (volumeOn U) a atTop b :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero hcLim
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hlim⟩ := (hm.comp hns).exists_seq_tendsto_ae
  let k := ns ∘ ms
  have hk := hns.comp hms.tendsto_atTop
  have hcoeff (i j : Fin d) : ∀ᵐ x ∂volumeOn U,
      Tendsto (fun n => cs (k n) x i j) atTop (𝓝 (c x i j)) := by
    filter_upwards [hlim] with x hx
    exact (((continuous_apply j).comp (continuous_apply i)).tendsto (b x)).comp hx
  exact ⟨ms, tendsto_adjointSol hd hU hUb hκ hc (fun n => hcs (k n))
    he (fun n => hes (k n)) hcoeff (heLim.comp hk) htrace (fun n => htraces (k n))
    hv (fun n => hvs (k n))⟩

end IsotropicDrift.Foundations.SolutionOperators
