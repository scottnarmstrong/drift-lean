/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift
import IsotropicDrift.Foundations.Gauge.IdentityH10
import IsotropicDrift.Foundations.Gauge.SkewH10
import IsotropicDrift.Foundations.Gauge.LocalData
import IsotropicDrift.Foundations.Gauge.Integrability
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
import PDEFoundation.Ambient.CoefficientField
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-! Applying the stage gauge identity to the original weak solution
(Section 3, Section 5). -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.MainDeduction

open PDE Foundations

private theorem dot_mul {d : ℕ} (v z : Vec d) (t : ℝ) :
    vecDot (fun j => t * v j) z = vecDot v z * t := by
  simp only [vecDot, mul_assoc, Finset.mul_sum, mul_comm _ t]

/-- A weak solution for the original fields satisfies the gauged equation with
source ρ f. The stage coefficient is ρ a − h, and the stage drift is dₙ
(Section 3 and Section 5). -/
theorem weakSolution_gauge {d : ℕ} (hd : 3 ≤ d) {U : Set (Vec d)}
    (hU : IsOpen U) (hc : IsCompact (closure U)) (hvol : volume U ≠ ⊤)
    {a h : Vec d → Mat d} {b : Vec d → Vec d} {ρ f : Vec d → ℝ}
    {Dρ : Vec d → Vec d} {Dh : Fin d → Fin d → Vec d → Vec d}
    {Lam : ℝ} (hLam : 1 ≤ Lam) (hma : AEStronglyMeasurable a (volume.restrict U))
    (ha : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
        Lam⁻¹ * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x)⁻¹ ξ))
    (hb : ∀ i, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U))
    (hρ : IsW1pLocWithGrad (2 * d : ℕ) ρ Dρ)
    (hh : ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => h x i j) (Dh i j))
    (hskew : ∀ x, (h x).transpose = -h x)
    {u : H1Function U} (hu : IsWeakSolution U a b f u) :
    IsWeakSolution U (gaugedCoeff a ρ h) (gaugedDrift a b ρ Dρ Dh) (fun x => ρ x * f x) u := by
  have hdim : 2 ≤ d := by omega
  have hp : (ENNReal.ofReal (2 * (d : ℝ))) = (2 * d : ℕ) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ENNReal.ofReal_natCast]
  have hp' : (d : ℝ) < 2 * (d : ℝ) := by
    have h : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    linarith only [h]
  have hρ' : IsW1pLocWithGrad (ENNReal.ofReal (2 * (d : ℝ))) ρ Dρ := hp ▸ hρ
  obtain ⟨r, hr, hDr⟩ := exists_w1pFunction_on_compact_subdomain hU hc (subset_univ _)
    hρ'.1 hρ'.2.1 (fun i K hK _ => hρ'.2.2 K hK i)
  have hμ : volume.restrict U ≤ volume.restrict (closure U) :=
    Measure.restrict_mono_set _ subset_closure
  have hrB : MemLpOn U ∞ r.toFun := by
    rw [hr]
    exact (memLpLocOn_top_of_w1pLoc hdim isOpen_univ hp' hρ'.1 _ hc (subset_univ _)).mono_measure hμ
  have hA (i j : Fin d) : AEStronglyMeasurable (fun x => a x i j) (volumeOn U) := by
    have h : Continuous (fun A : Mat d => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact h.comp_aestronglyMeasurable hma
  have hM : ∀ᵐ x ∂volumeOn U, ∀ z, vecEuclideanNorm (matVecMul (a x) z) ≤
      Lam * vecEuclideanNorm z := by
    filter_upwards [ha] with x hx z
    exact vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix
      ⟨zero_lt_one, hLam, fun ξ => by simpa only [one_mul] using (hx ξ).1, fun ξ => (hx ξ).2⟩ z
  have hhB (i j : Fin d) : MemLpOn U ∞ (fun x => h x i j) := by
    have hw := (hh i j).1
    rw [← hp] at hw
    exact (memLpLocOn_top_of_w1pLoc hdim isOpen_univ hp' hw _ hc (subset_univ _)).mono_measure hμ
  have hhW (i j : Fin d) : HasWeakGradientOn U (fun x => h x i j) (Dh i j) :=
    (hh i j).2.1.restrict hU (subset_univ _)
  have hhD (i j : Fin d) : MemLpOn U (ENNReal.ofReal (2 * (d : ℝ))) (fun x => Dh i j x i) := by
    rw [hp]
    exact ((hh i j).2.2 _ hc i).mono_measure hμ
  have hs (x : Vec d) (_ : x ∈ U) (i j : Fin d) : h x i j = -h x j i := by
    have he := congrArg (fun A : Mat d => A j i) (hskew x)
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using he
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hvol.lt_top⟩
  intro φ
  obtain ⟨ht, -, hA', hB', hC', hE', hEq⟩ :=
    gauge_weak_identity_h10 hd hU hvol hA hM r hrB (by rw [hp]; exact hb) hhB hhW hhD hs u φ
  let : ENNReal.HolderTriple (ENNReal.ofReal (2 * (d : ℝ))) (gaugeTestExponent d) 2 :=
    SobolevAdapt.holderTriple_two_mul_dim d hd
  let t : H1Function U :=
    SobolevAdapt.mulH1 hU hvol (gauge_two_le_exp hd) r hrB φ.toH1Function
      ((SobolevAdapt.memLp_sobolevConjugate_two_of_h10 hd φ).mono_exponent (gaugeTestExponent_le hd))
  let ψ := PDE.Ch4Infra.ofMemH10 hU t ht
  have htfun (x : Vec d) : ψ.toFun x = r.toFun x * φ.toFun x := rfl
  have htgrad (x : Vec d) :
      ψ.grad x = fun i => φ.toFun x * r.grad x i + r.toFun x * φ.grad x i := by
    funext i
    exact add_comm _ _
  have hsource (x : Vec d) : f x * ψ.toFun x = (r.toFun x * f x) * φ.toFun x := by
    rw [htfun]
    ring
  have hleft (x : Vec d) : vecDot (b x) (u.grad x) * ψ.toFun x =
      vecDot (fun j => r.toFun x * φ.toFun x * b x j) (u.grad x) := by
    rw [htfun, dot_mul]
  have hright (x : Vec d) :
      vecDot (fun j => φ.toFun x * gaugedDrift a b r.toFun r.grad Dh x j) (u.grad x) =
        vecDot (gaugedDrift a b r.toFun r.grad Dh x) (u.grad x) * φ.toFun x := dot_mul _ _ _
  have hsol := hu ψ
  simp only [htgrad, hsource, hleft] at hsol
  rw [integral_add hA' hB', integral_add hC' hE', hsol.2.2.2] at hEq
  rw [hr] at hC' hE' hEq hsol hright
  rw [hDr] at hE' hEq hright
  simp only [hright] at hE' hEq
  exact ⟨hC', hE', hsol.2.2.1, hEq.symm⟩

end IsotropicDrift.MainDeduction

end
